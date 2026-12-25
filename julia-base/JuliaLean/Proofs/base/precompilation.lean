import JuliaLean.base.precompilation
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.int

namespace JuliaLean.Proofs.base.precompilation

open JuliaLean JuliaLean.base.precompilation JuliaLean.Registry

/-- Every compilation job has exactly one of the six compilation states. -/
def JobStatusPartition : Prop :=
  ∀ (Buf : Type) (j : PrecompileJob Buf),
    ([is_pending j, is_started j, is_recompiled j, is_soft_error j,
      is_failed j, is_dep_failed j].filter (· == true)).length = 1

def PositivePidOnly : Prop :=
  ∀ (Buf : Type) (j : PrecompileJob Buf), has_pid j = true ↔ 0 < j.pid.val

def HistoricalPidObservation : Prop :=
  ∀ (Buf : Type) (j : PrecompileJob Buf), had_pid j = true ↔ j.had_pid = true

def LockHolderObservation : Prop :=
  ∀ (Buf : Type) (j : PrecompileJob Buf),
    is_locked j = true ↔ ∃ head tail, j.lock_holder = head :: tail

def WaitingObservation : Prop :=
  ∀ (Buf : Type) (j : PrecompileJob Buf), is_waiting j = true ↔ j.waiting_for_bg = true

/-- Terminal counters and process information are independent of compilation status updates. -/
def RuntimeFieldsPreserved {Buf : Type} (before after : PrecompileJob Buf) : Prop :=
  after.started_at = before.started_at ∧ after.output = before.output ∧
  after.pid = before.pid ∧ after.had_pid = before.had_pid ∧
  after.lock_holder = before.lock_holder ∧ after.waiting_for_bg = before.waiting_for_bg ∧
  after.verbose_timing = before.verbose_timing ∧ after.peak_rss_bytes = before.peak_rss_bytes

def RecompiledUpdate : Prop :=
  ∀ (Buf : Type) (j : PrecompileJob Buf),
    let (returned, after) := mark_recompiled_result j
    returned = .JOB_RECOMPILED ∧ is_recompiled after = true ∧
    after.error_msg = j.error_msg ∧ RuntimeFieldsPreserved j after

def SoftErrorUpdate : Prop :=
  ∀ (Buf : Type) (j : PrecompileJob Buf),
    let (returned, after) := mark_soft_error_result j
    returned = .JOB_SOFT_ERROR ∧ is_soft_error after = true ∧
    after.error_msg = j.error_msg ∧ RuntimeFieldsPreserved j after

def FailedUpdate : Prop :=
  ∀ (Buf : Type) (j : PrecompileJob Buf) (message : Bytes),
    let (returned, after) := mark_failed_result j message
    returned = message ∧ is_failed after = true ∧
    after.error_msg = message ∧ RuntimeFieldsPreserved j after

def DependencyFailedUpdate : Prop :=
  ∀ (Buf : Type) (j : PrecompileJob Buf) (root : Bytes),
    let (returned, after) := mark_dep_failed_result j root
    returned = root ∧ is_dep_failed after = true ∧
    after.error_msg = root ∧ RuntimeFieldsPreserved j after

def PidUpdate : Prop :=
  ∀ (Buf : Type) (j : PrecompileJob Buf) (pid : JInt .i32),
    let (returned, after) := set_pid_result j pid
    returned = true ∧ after.pid.val = pid.val ∧ had_pid after = true ∧
    after.status = j.status ∧ after.started_at = j.started_at ∧
    after.error_msg = j.error_msg ∧ after.output = j.output ∧
    after.lock_holder = j.lock_holder ∧ after.waiting_for_bg = j.waiting_for_bg ∧
    after.verbose_timing = j.verbose_timing ∧ after.peak_rss_bytes = j.peak_rss_bytes

def ClearedPidRetainsHistory : Prop :=
  ∀ (Buf : Type) (j : PrecompileJob Buf),
    let (returned, after) := clear_pid_result j
    returned.val = 0 ∧ has_pid after = false ∧ after.had_pid = j.had_pid ∧
    after.status = j.status ∧ after.started_at = j.started_at ∧
    after.error_msg = j.error_msg ∧ after.output = j.output ∧
    after.lock_holder = j.lock_holder ∧ after.waiting_for_bg = j.waiting_for_bg ∧
    after.verbose_timing = j.verbose_timing ∧ after.peak_rss_bytes = j.peak_rss_bytes

/-- The timing header names the total, inclusion, dependency, compilation, method-count,
image-generation, cache-size and peak-memory columns. -/
def TimingHeaderColumns : Prop :=
  format_verbose_timing_header =
    lit "   total │ include   (deps)   (comp) │ methods  img-gen     cache  ~pk-rss"

/-- Formatting does not hide a rounding error or replace it with a padding error. -/
def TimingRoundingFailure : Prop :=
  ∀ (T Rounded Padded Result Error : Type)
    (roundDigits : T → JInt64 → Except Error Rounded)
    (lpad : Rounded → JInt64 → Except Error Padded)
    (string : Padded → Bytes → Except Error Result) (t : T) (error : Error),
    roundDigits t (ji 1) = .error error →
    timing_string_selected roundDigits lpad string t = .error error

/-- Padding failure is propagated after successful rounding, before final string assembly. -/
def TimingPaddingFailure : Prop :=
  ∀ (T Rounded Padded Result Error : Type)
    (roundDigits : T → JInt64 → Except Error Rounded)
    (lpad : Rounded → JInt64 → Except Error Padded)
    (string : Padded → Bytes → Except Error Result) (t : T) (rounded : Rounded) (error : Error),
    roundDigits t (ji 1) = .ok rounded →
    lpad rounded (ji 6) = .error error →
    timing_string_selected roundDigits lpad string t = .error error

def appendMessage {Result : Type} (returned : Result) (_io : Unit) (message : Bytes) :
    StateM Bytes Result := do
  modify (· ++ message)
  pure returned

/-- Error display writes the message verbatim and retains the selected printer's return value. -/
def ErrorMessageOutput : Prop :=
  ∀ (Result : Type) (returned : Result) (err : PkgPrecompileError) (before : Bytes),
    (showerror_PkgPrecompileError (appendMessage returned) () err).run before =
      (returned, before ++ err.msg)

/-- Supplying a backtrace never adds stack frames to this error's displayed message. -/
def ErrorBacktraceHidden : Prop :=
  ∀ (BT Result : Type) (bt : BT) (returned : Result) (err : PkgPrecompileError) (before : Bytes),
    (showerror_PkgPrecompileError_bt (appendMessage returned) () err bt).run before =
      (returned, before ++ err.msg)

/-- Interactive error display includes its type label before the original message. -/
def ErrorShowLabel : Prop :=
  ∀ (Result : Type) (returned : Result) (err : PkgPrecompileError) (before : Bytes),
    (show_PkgPrecompileError_selected
      (fun io label message => appendMessage returned io (label ++ message)) () err).run before =
      (returned, before ++ lit "PkgPrecompileError: " ++ err.msg)

theorem jobStatusPartition_proven : JobStatusPartition := by
  intro Buf j
  cases h : j.status <;>
    simp [is_pending, is_started, is_recompiled, is_soft_error, is_failed, is_dep_failed, h]

theorem positivePidOnly_proven : PositivePidOnly := by
  intro Buf j
  simp [has_pid]

theorem historicalPidObservation_proven : HistoricalPidObservation := by
  intro Buf j
  rfl

theorem lockHolderObservation_proven : LockHolderObservation := by
  intro Buf j
  cases h : j.lock_holder <;> simp [is_locked, h]

theorem waitingObservation_proven : WaitingObservation := by
  intro Buf j
  rfl

theorem recompiledUpdate_proven : RecompiledUpdate := by
  intro Buf j
  simp [mark_recompiled_result, is_recompiled, RuntimeFieldsPreserved]

theorem softErrorUpdate_proven : SoftErrorUpdate := by
  intro Buf j
  simp [mark_soft_error_result, is_soft_error, RuntimeFieldsPreserved]

theorem failedUpdate_proven : FailedUpdate := by
  intro Buf j message
  simp [mark_failed_result, is_failed, RuntimeFieldsPreserved]

theorem dependencyFailedUpdate_proven : DependencyFailedUpdate := by
  intro Buf j root
  simp [mark_dep_failed_result, is_dep_failed, RuntimeFieldsPreserved]

theorem pidUpdate_proven : PidUpdate := by
  intro Buf j pid
  simp [set_pid_result, had_pid]

theorem clearedPidRetainsHistory_proven : ClearedPidRetainsHistory := by
  intro Buf j
  have zero : (JInt.wrap .i32 0).val = 0 := by
    change wrapInt .i32 0 = 0
    exact wrapInt_of_inRange .i32 0 (by
      change -2147483648 ≤ (0 : Int) ∧ (0 : Int) ≤ 2147483647
      omega)
  simp [clear_pid_result, has_pid, zero]

theorem timingHeaderColumns_proven : TimingHeaderColumns := rfl

theorem timingRoundingFailure_proven : TimingRoundingFailure := by
  intro T Rounded Padded Result Error roundDigits lpad string t error failure
  simp [timing_string_selected, failure, bind, Except.bind]

theorem timingPaddingFailure_proven : TimingPaddingFailure := by
  intro T Rounded Padded Result Error roundDigits lpad string t rounded error success failure
  simp [timing_string_selected, success, failure, bind, Except.bind]

theorem errorMessageOutput_proven : ErrorMessageOutput := by
  intro Result returned err before
  rfl

theorem errorBacktraceHidden_proven : ErrorBacktraceHidden := by
  intro BT Result bt returned err before
  rfl

theorem errorShowLabel_proven : ErrorShowLabel := by
  intro Result returned err before
  exact congrArg (fun bytes => (returned, bytes)) (List.append_assoc _ _ _).symm


def entries : List Entry := [
  { id := "precompilation-job-status-partition", juliaFile := "base/precompilation.jl"
    juliaFns := ["is_pending", "is_started", "is_recompiled", "is_soft_error", "is_failed", "is_dep_failed"]
    statement := "Every job is in exactly one of the six compilation states."
    source := "base/precompilation.jl:186-191 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``JobStatusPartition, thm := some ``jobStatusPartition_proven },
  { id := "precompilation-positive-pid-only", juliaFile := "base/precompilation.jl"
    juliaFns := ["has_pid"]
    statement := "A job has a running process exactly when its signed process id is positive."
    source := "base/precompilation.jl:192 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``PositivePidOnly, thm := some ``positivePidOnly_proven },
  { id := "precompilation-historical-pid-observation", juliaFile := "base/precompilation.jl"
    juliaFns := ["had_pid"]
    statement := "The process-history query reports the sticky had_pid flag independently of the current process id."
    source := "base/precompilation.jl:193 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``HistoricalPidObservation, thm := some ``historicalPidObservation_proven },
  { id := "precompilation-lock-holder-observation", juliaFile := "base/precompilation.jl"
    juliaFns := ["is_locked"]
    statement := "A job is reported locked exactly when its lock-holder name is nonempty."
    source := "base/precompilation.jl:194 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``LockHolderObservation, thm := some ``lockHolderObservation_proven },
  { id := "precompilation-waiting-observation", juliaFile := "base/precompilation.jl"
    juliaFns := ["is_waiting"]
    statement := "The waiting query reports the background-precompilation waiting flag."
    source := "base/precompilation.jl:195 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``WaitingObservation, thm := some ``waitingObservation_proven },
  { id := "precompilation-recompiled-update", juliaFile := "base/precompilation.jl"
    juliaFns := ["mark_recompiled!"]
    statement := "Marking a job recompiled returns JOB_RECOMPILED, updates its status, and preserves its error message and runtime fields."
    source := "base/precompilation.jl:198 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``RecompiledUpdate, thm := some ``recompiledUpdate_proven },
  { id := "precompilation-soft-error-update", juliaFile := "base/precompilation.jl"
    juliaFns := ["mark_soft_error!"]
    statement := "Marking a soft error returns JOB_SOFT_ERROR, updates the status, and preserves its message and runtime fields."
    source := "base/precompilation.jl:199 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``SoftErrorUpdate, thm := some ``softErrorUpdate_proven },
  { id := "precompilation-failed-update", juliaFile := "base/precompilation.jl"
    juliaFns := ["mark_failed!"]
    statement := "Marking failure returns and stores the supplied message, sets failure status, and preserves runtime fields."
    source := "base/precompilation.jl:200 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``FailedUpdate, thm := some ``failedUpdate_proven },
  { id := "precompilation-dependency-failed-update", juliaFile := "base/precompilation.jl"
    juliaFns := ["mark_dep_failed!"]
    statement := "Marking dependency failure returns and stores the root package name, sets dependency-failure status, and preserves runtime fields."
    source := "base/precompilation.jl:202 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``DependencyFailedUpdate, thm := some ``dependencyFailedUpdate_proven },
  { id := "precompilation-pid-update", juliaFile := "base/precompilation.jl"
    juliaFns := ["set_pid!"]
    statement := "Setting a process id returns true, stores that signed id, sets the sticky process-history flag, and preserves unrelated fields."
    source := "base/precompilation.jl:203 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``PidUpdate, thm := some ``pidUpdate_proven },
  { id := "precompilation-cleared-pid-retains-history", juliaFile := "base/precompilation.jl"
    juliaFns := ["clear_pid!"]
    statement := "Clearing a process id returns Int32 zero, removes the running-process indication, and preserves the sticky history flag and unrelated fields."
    source := "base/precompilation.jl:204 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ClearedPidRetainsHistory, thm := some ``clearedPidRetainsHistory_proven },
  { id := "precompilation-timing-header-columns", juliaFile := "base/precompilation.jl"
    juliaFns := ["format_verbose_timing_header"]
    statement := "The verbose timing header labels each displayed timing, method-count, cache-size and peak-memory column."
    source := "base/precompilation.jl:442 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``TimingHeaderColumns, thm := some ``timingHeaderColumns_proven },
  { id := "precompilation-timing-rounding-failure", juliaFile := "base/precompilation.jl"
    juliaFns := ["timing_string"]
    statement := "Timing formatting propagates the selected rounding operation's error before padding or string assembly, for every input type."
    source := "base/precompilation.jl:382 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``TimingRoundingFailure, thm := some ``timingRoundingFailure_proven },
  { id := "precompilation-timing-padding-failure", juliaFile := "base/precompilation.jl"
    juliaFns := ["timing_string"]
    statement := "After rounding succeeds, timing formatting propagates padding failure before final string assembly."
    source := "base/precompilation.jl:382 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``TimingPaddingFailure, thm := some ``timingPaddingFailure_proven },
  { id := "precompilation-error-message-output", juliaFile := "base/precompilation.jl"
    juliaFns := ["Base.showerror(::IO, ::PkgPrecompileError)"]
    statement := "Error display writes the original message verbatim and preserves the selected printer's return value."
    source := "base/precompilation.jl:359 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ErrorMessageOutput, thm := some ``errorMessageOutput_proven },
  { id := "precompilation-error-backtrace-hidden", juliaFile := "base/precompilation.jl"
    juliaFns := ["Base.showerror(::IO, ::PkgPrecompileError, bt; kw...)"]
    statement := "Error display with a backtrace writes only the original message, without stack frames."
    source := "base/precompilation.jl:360 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ErrorBacktraceHidden, thm := some ``errorBacktraceHidden_proven },
  { id := "precompilation-error-show-label", juliaFile := "base/precompilation.jl"
    juliaFns := ["Base.show(::IO, ::PkgPrecompileError)"]
    statement := "Interactive error display writes the PkgPrecompileError type label before the original message and preserves the printer's return value."
    source := "base/precompilation.jl:363 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ErrorShowLabel, thm := some ``errorShowLabel_proven }
]

end JuliaLean.Proofs.base.precompilation

namespace JuliaLean.Proofs.base.precompilation

open JuliaLean JuliaLean.base.precompilation JuliaLean.Registry

/-- Fresh jobs are pending without a process, and each state query reads its
corresponding native status or record field. -/
def JobQueriesBodies : Prop :=
  ∀ (Buf : Type) (buf : Buf),
    (PrecompileJob.new buf).status = .JOB_PENDING ∧
    (PrecompileJob.new buf).pid.val = 0 ∧
    ∀ job : PrecompileJob Buf,
      (is_pending job = true ↔ job.status = .JOB_PENDING) ∧
      (is_started job = true ↔ job.status = .JOB_STARTED) ∧
      (is_recompiled job = true ↔ job.status = .JOB_RECOMPILED) ∧
      (is_soft_error job = true ↔ job.status = .JOB_SOFT_ERROR) ∧
      (is_failed job = true ↔ job.status = .JOB_FAILED) ∧
      (is_dep_failed job = true ↔ job.status = .JOB_DEP_FAILED) ∧
      (has_pid job = true ↔ 0 < job.pid.val) ∧
      had_pid job = job.had_pid ∧
      (is_locked job = true ↔ job.lock_holder ≠ []) ∧
      is_waiting job = job.waiting_for_bg

theorem jobQueriesBodies_proven : JobQueriesBodies := by
  intro Buf buf
  refine ⟨rfl, rfl, ?_⟩
  intro job
  cases status : job.status <;>
    simp [is_pending, is_started, is_recompiled, is_soft_error, is_failed,
      is_dep_failed, has_pid, had_pid, is_locked, is_waiting, status]

/-- A truncation boundary with the ordinary IOBuffer zero-length contract is
sufficient for clear_failure to clear the output as well as status and message.
The other job mutators preserve the requested native values exactly. -/
def JobUpdatesBodies : Prop :=
  (∀ (Buf : Type) (job : PrecompileJob Buf) time,
    (mark_started job time).status = .JOB_STARTED ∧
    (mark_started job time).started_at = time) ∧
  (∀ (Buf : Type) (job : PrecompileJob Buf),
    (mark_recompiled job).status = .JOB_RECOMPILED) ∧
  (∀ (Buf : Type) (job : PrecompileJob Buf),
    (mark_soft_error job).status = .JOB_SOFT_ERROR) ∧
  (∀ (Buf : Type) (job : PrecompileJob Buf) message,
    (mark_failed job message).status = .JOB_FAILED ∧
    (mark_failed job message).error_msg = message) ∧
  (∀ (Buf : Type) (job : PrecompileJob Buf) root,
    (mark_dep_failed job root).status = .JOB_DEP_FAILED ∧
    (mark_dep_failed job root).error_msg = root) ∧
  (∀ (Buf : Type) (job : PrecompileJob Buf) pid,
    (set_pid job pid).pid = pid ∧ (set_pid job pid).had_pid = true) ∧
  (∀ (Buf : Type) (job : PrecompileJob Buf), (clear_pid job).pid.val = 0) ∧
  (∀ (Buf : Type) (truncate0 : Buf → Except PError Buf) (bytes : Buf → Nat),
    (∀ buffer, ∃ empty, truncate0 buffer = .ok empty ∧ bytes empty = 0) →
    ∀ job : PrecompileJob Buf, ∃ cleared,
      clear_failure truncate0 job = .ok cleared ∧
      cleared.status = .JOB_PENDING ∧ cleared.error_msg = [] ∧ bytes cleared.output = 0)

theorem jobUpdatesBodies_proven : JobUpdatesBodies := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Buf job time; exact ⟨rfl, rfl⟩
  · intro Buf job; rfl
  · intro Buf job; rfl
  · intro Buf job message; exact ⟨rfl, rfl⟩
  · intro Buf job root; exact ⟨rfl, rfl⟩
  · intro Buf job pid; exact ⟨rfl, rfl⟩
  · intro Buf job; rfl
  · intro Buf truncate0 bytes contract job
    obtain ⟨empty, run, size⟩ := contract job.output
    refine ⟨{ job with status := .JOB_PENDING, error_msg := [], output := empty }, ?_, rfl, rfl, size⟩
    simp [clear_failure, run, bind, Except.bind, pure, Except.pure]

namespace NativeBindings
open JuliaLean JuliaLean.base.precompilation JuliaLean.Registry

/-- Starting a job stores and returns the supplied time, independently of its prior state. -/
def StartedUpdate : Prop :=
  ∀ (Buf : Type) (job : PrecompileJob Buf) (timestamp : F64),
    let (returned, after) := mark_started_result job timestamp
    returned = timestamp ∧ after.status = .JOB_STARTED ∧ after.started_at = timestamp ∧
    after.error_msg = job.error_msg ∧ after.output = job.output ∧ after.pid = job.pid ∧
    after.had_pid = job.had_pid ∧ after.lock_holder = job.lock_holder ∧
    after.waiting_for_bg = job.waiting_for_bg ∧ after.verbose_timing = job.verbose_timing ∧
    after.peak_rss_bytes = job.peak_rss_bytes

theorem startedUpdate_proven : StartedUpdate := by
  intro Buf job timestamp
  simp [mark_started_result]

/-- Omitting the timestamp observes the system clock before starting the job. -/
def StartedDefaultTime : Prop :=
  ∀ (W IO Ptr CStr WStr WChar RefU64 Buf : Type)
    (runtime : JuliaLean.base.libc.LibcOps W IO Ptr CStr WStr WChar RefU64)
    (job : PrecompileJob Buf) (before : W),
    match runtime.clockNow () before with
    | none => mark_started_default runtime job before = none
    | some (.error error) => mark_started_default runtime job before = some (.error error)
    | some (.ok (timestamp, after)) =>
      ∃ started, mark_started_default runtime job before = some (.ok ((timestamp, started), after)) ∧
        started.status = .JOB_STARTED ∧ started.started_at = timestamp

theorem startedDefaultTime_proven : StartedDefaultTime := by
  intro W IO Ptr CStr WStr WChar RefU64 Buf runtime job before
  unfold mark_started_default JuliaLean.base.libc.time
  cases observed : runtime.clockNow () before with
  | none => simp [bind, observed]
  | some outcome =>
    cases outcome with
    | error error => simp [bind, observed]
    | ok pair =>
      rcases pair with ⟨timestamp, after⟩
      refine ⟨(mark_started_result job timestamp).2, ?_, rfl, rfl⟩
      simp [bind, pure, observed, mark_started_result]

/-- Loading requests must re-read cache files; other requests share the session's verification set. -/
def VerificationSetSelection : Prop :=
  ∀ (T : Rt) (session : PrecompileSession T),
    unverified_set_value session true = none ∧
    unverified_set_value session false = some session.unverified

theorem verificationSetSelection_proven : VerificationSetSelection := by
  intro T session
  exact ⟨rfl, rfl⟩

/-- A context already typed for IO retains its object identity. -/
def ExactContextIdentity : Prop :=
  ∀ (Context : Type) (io : Context), unstable_iocontext_exact io = io

theorem exactContextIdentity_proven : ExactContextIdentity := by
  intro Context io
  rfl

/-- Starting progress preserves the selected stream printer's result as it hides the cursor. -/
def ProgressStartResult : Prop :=
  ∀ (Io Result : Type) (print : Io → Bytes → Except PError Result)
    (io : Io) (progress : MiniProgressBar),
    start_progress print io progress = print io (lit "\x1b[?25l")

theorem progressStartResult_proven : ProgressStartResult := by
  intro Io Result print io progress
  rfl

/-- Ending progress passes cursor restoration and line clearing as separate print arguments. -/
def ProgressEndResult : Prop :=
  ∀ (Io Result : Type) (returned : Result) (io : Io) (progress : MiniProgressBar)
    (before : List Bytes),
    (end_progress_selected
      (m := StateM (List Bytes))
      (fun _ cursor clear => do modify (· ++ [cursor, clear]); pure returned)
      io progress).run before =
      (returned, before ++ [lit "\x1b[?25h", lit "\x1b[2K"])

theorem progressEndResult_proven : ProgressEndResult := by
  intro Io Result returned io progress before
  rfl

/-- The final printer's error is not replaced after the styled header succeeds. -/
def StyledMessageFailure : Prop :=
  ∀ (Io Header Message Color Styled Result : Type)
    (styled : Io → Header → Color → Except PError Styled)
    (println : Io → Bytes → Message → Except PError Result)
    (io : Io) (header : Header) (message : Message) (color : Color)
    (value : Styled) (error : PError),
    styled io header color = .ok value → println io (lit " ") message = .error error →
    printpkgstyle_selected (fun _ action => action) styled println io header message color = .error error

theorem styledMessageFailure_proven : StyledMessageFailure := by
  intro Io Header Message Color Styled Result styled println io header message color value error printed failed
  simp [printpkgstyle_selected, printed, failed, discard, bind, Except.bind,
    Functor.mapConst, Functor.map, Except.map]

/-- Every AbstractString representation retains the total before a caught first-file query error. -/
def CacheBytesQueryFailure : Prop :=
  ∀ (Path : Type) (file : Path → Except PError Bool)
    (size : Path → Except PError JInt64) (path : Path) (companion : Option Path) (error : PError),
    file path = .error error →
    _precompile_cache_bytes_selected (Error := PError) file size path companion = .ok (ji 0)

theorem cacheBytesQueryFailure_proven : CacheBytesQueryFailure := by
  intro Path file size path companion error failure
  simp [_precompile_cache_bytes_selected, failure, ji, pure, bind,
    tryCatch, tryCatchThe, Except.bind, Except.pure, Except.tryCatch, MonadExceptOf.tryCatch]

/-- A background-state lock protects its body, releases on success and error,
and leaves the body uncalled if acquisition fails. -/
def BackgroundLockCleanup : Prop :=
  ∀ (T : Rt) (E W Task Queue Spin Entry Slot Source Token LockState Value A : Type)
    (runtime : JuliaLean.base.lock.Runtime E W T.Lock Task Queue Spin Entry Slot Source Token LockState Value)
    (bg : BackgroundPrecompileState T) (body : JuliaLean.base.locks_mt.M E W A) (before : W),
    (∀ error after, lock_BG_native runtime bg before = some (.error (error, after)) →
      lock_BG_native_body runtime body bg before = some (.error (error, after))) ∧
    (∀ locked value after final,
      lock_BG_native runtime bg before = some (.ok ((), locked)) →
      body locked = some (.ok (value, after)) →
      unlock_BG_native runtime bg after = some (.ok ((), final)) →
      lock_BG_native_body runtime body bg before = some (.ok (value, final))) ∧
    (∀ locked error after final,
      lock_BG_native runtime bg before = some (.ok ((), locked)) →
      body locked = some (.error (error, after)) →
      unlock_BG_native runtime bg after = some (.ok ((), final)) →
      lock_BG_native_body runtime body bg before = some (.error (error, final)))

private theorem nativeLockBindRun {E W B : Type}
    (action : JuliaLean.base.locks_mt.M E W Unit)
    (next : JuliaLean.base.locks_mt.M E W B) (world : W) :
    ((do action; next) : JuliaLean.base.locks_mt.M E W B) world =
      match action world with
      | none => none
      | some (.error error) => some (.error error)
      | some (.ok (_, after)) => next after := by
  simp only [Bind.bind]
  cases action world with
  | none => rfl
  | some outcome =>
    cases outcome with
    | error error => rfl
    | ok pair => rcases pair with ⟨unit, after⟩; rfl

theorem backgroundLockCleanup_proven : BackgroundLockCleanup := by
  intro T E W Task Queue Spin Entry Slot Source Token LockState Value A runtime bg body before
  constructor
  · intro error after failure
    dsimp only [lock_BG_native] at failure
    unfold lock_BG_native_body JuliaLean.base.lock.lockReentrantBody
    rw [nativeLockBindRun, failure]
  · constructor
    · intro locked value after final acquired returned released
      dsimp only [lock_BG_native] at acquired
      dsimp only [unlock_BG_native] at released
      unfold lock_BG_native_body JuliaLean.base.lock.lockReentrantBody
      rw [nativeLockBindRun, acquired]
      simp [JuliaLean.base.locks_mt.finallyDo, returned, released, bind, pure,
        tryCatch, tryCatchThe, MonadExceptOf.tryCatch]
    · intro locked error after final acquired returned released
      dsimp only [lock_BG_native] at acquired
      dsimp only [unlock_BG_native] at released
      unfold lock_BG_native_body JuliaLean.base.lock.lockReentrantBody
      rw [nativeLockBindRun, acquired]
      simp [JuliaLean.base.locks_mt.finallyDo, returned, released, bind, pure,
        tryCatch, tryCatchThe, MonadExceptOf.tryCatch, throw, throwThe, MonadExceptOf.throw]

/-- A source path equal to the standard-library path is recognized. -/
def StdlibSourcePrefix : Prop :=
  ∀ (spec : JuliaLean.base.loading.PkgLoadSpec),
    spec.path.length < 2^63 →
    is_stdlib_source_native spec ⟨spec.path⟩ = .ok true

/-- Rewrapping a context retains its stream and every formatting property. -/
def ContextFieldsPreserved : Prop :=
  ∀ (Io V : Type) (io : JuliaLean.base.show.IOContext Io V),
    (unstable_iocontext_context io).io = io.io ∧
    (unstable_iocontext_context io).dict = io.dict

theorem contextFieldsPreserved_proven : ContextFieldsPreserved := by
  intro Io V io
  exact ⟨rfl, rfl⟩

/-- Wrapping a plain stream retains the stream and the properties supplied by its IO methods. -/
def PlainContextProperties : Prop :=
  ∀ (Io V Ty : Type)
    (p : JuliaLean.base.show.IOPrims (Except JuliaLean.base.show.ShowError) Io V)
    (a : JuliaLean.base.show.AnyOps V Ty) (io : Io)
    (properties : JuliaLean.base.dict.ImmutableDict JuliaLean.base.show.Sym V),
    JuliaLean.base.show.ioproperties p a (.plain io) = .ok properties →
    ∃ wrapped, unstable_iocontext_io p a (.plain io) = .ok wrapped ∧
      wrapped.io = io ∧ wrapped.dict = properties

theorem plainContextProperties_proven : PlainContextProperties := by
  intro Io V Ty p a io properties observed
  refine ⟨⟨io, properties⟩, ?_, rfl, rfl⟩
  simp [unstable_iocontext_io, JuliaLean.base.show.IOContextT_IO,
    JuliaLean.base.show.convert_IOContextT_IO, observed,
    JuliaLean.base.show.IOContext.new, bind, Except.bind, pure, Except.pure]

/-- A failed movement-string construction prevents any terminal output. -/
def ProgressBottomFormattingFailure : Prop :=
  ∀ (E V Ty Io Result : Type)
    (displaySize : JuliaLean.JInt64 × JuliaLean.JInt64)
    (a : JuliaLean.base.show.AnyOps V Ty)
    (print : Io → Bytes → Bytes → Bytes → Bytes → Except (JuliaLean.base.strings.io.Error E) Result)
    (io : Io) (error : JuliaLean.base.strings.io.Error E),
    ansi_moveup_native displaySize a (JuliaLean.JInt.lit .i64 1) = .error error →
    print_progress_bottom_native displaySize a print io = .error error

theorem progressBottomFormattingFailure_proven : ProgressBottomFormattingFailure := by
  intro E V Ty Io Result displaySize a print io error failure
  simp [print_progress_bottom_native, failure, bind, Except.bind]

/-- The bottom helper preserves all four print arguments and the selected printer's result. -/
def ProgressBottomArguments : Prop :=
  ∀ (E V Ty Io Result : Type)
    (displaySize : JuliaLean.JInt64 × JuliaLean.JInt64)
    (a : JuliaLean.base.show.AnyOps V Ty)
    (print : Io → Bytes → Bytes → Bytes → Bytes → Except (JuliaLean.base.strings.io.Error E) Result)
    (io : Io) (moved : JuliaLean.base.strings.io.JuliaString),
    ansi_moveup_native (E := E) displaySize a (JuliaLean.JInt.lit .i64 1) = .ok moved →
    print_progress_bottom_native displaySize a print io =
      print io (lit "\x1b[S") moved.bytes (lit "\x1b[2K") (lit "\x1b[1G")

theorem progressBottomArguments_proven : ProgressBottomArguments := by
  intro E V Ty Io Result displaySize a print io moved formatted
  simp [print_progress_bottom_native, formatted, ansi_clearline, ansi_movecol1,
    bind, Except.bind, pure, Except.pure]

/-- A failed styled header stops before the trailing message printer is called. -/
def StyledHeaderFailure : Prop :=
  ∀ (Io Header Message Color Styled Result : Type)
    (styled : Io → Header → Color → Except PError Styled)
    (println : Io → Bytes → Message → Except PError Result)
    (io : Io) (header : Header) (message : Message) (color : Color) (error : PError),
    styled io header color = .error error →
    printpkgstyle_selected (fun _ action => action) styled println io header message color = .error error

theorem styledHeaderFailure_proven : StyledHeaderFailure := by
  intro Io Header Message Color Styled Result styled println io header message color error failure
  simp [printpkgstyle_selected, failure, discard, bind, Except.bind,
    Functor.mapConst, Functor.map, Except.map]

/-- Clearing a failure resets the job before a read-only output buffer rejects truncation. -/
def ClearFailureReadonlyMutation : Prop :=
  ∀ (StringRef Ref Other : Type)
    (calls : JuliaLean.base.iobuffer.ObjectRuntime
      (JuliaLean.base.io.M (JobBufferHeap Ref Other)) Ref JuliaLean.base.iobuffer.ByteMemory)
    (allocateString : JInt .u64 → JuliaLean.base.io.M (JobBufferHeap Ref Other) StringRef)
    (stringToMemory : StringRef → JuliaLean.base.io.M (JobBufferHeap Ref Other)
      JuliaLean.base.iobuffer.ByteMemory)
    (bytes : JuliaLean.base.pointer.ByteHeap) (job : PrecompileJob Ref) (other : Other)
    (fields : JuliaLean.base.iobuffer.Fields JuliaLean.base.iobuffer.ByteMemory),
    calls.sameRef job.output job.output = true → fields.writable = false →
    clear_failure_native calls allocateString stringToMemory
      { bytes := bytes, buffers := [(job.output, fields)], other := (job, other) } =
      some (.error (.jl (.argumentError "truncate failed, IOBuffer is not writeable"),
        { bytes := bytes, buffers := [(job.output, fields)],
          other := ({ job with status := .JOB_PENDING, error_msg := [] }, other) }))

theorem clearFailureReadonlyMutation_proven : ClearFailureReadonlyMutation := by
  intro StringRef Ref Other calls allocateString stringToMemory bytes job other fields same readonly
  simp [clear_failure_native, JuliaLean.base.io.getWorld,
    JuliaLean.base.io.setWorld, JuliaLean.base.iobuffer.source_truncate,
    JuliaLean.base.iobuffer.bindHeapAccess, JuliaLean.base.iobuffer.findBufferFields,
    JuliaLean.base.iobuffer.genericIOError, bind, pure, throw, throwThe,
    MonadExceptOf.throw, same, readonly]

/-- A nonseekable output rejects truncation after the job's failure fields are already reset. -/
def ClearFailureNonseekableMutation : Prop :=
  ∀ (StringRef Ref Other : Type)
    (calls : JuliaLean.base.iobuffer.ObjectRuntime
      (JuliaLean.base.io.M (JobBufferHeap Ref Other)) Ref JuliaLean.base.iobuffer.ByteMemory)
    (allocateString : JInt .u64 → JuliaLean.base.io.M (JobBufferHeap Ref Other) StringRef)
    (stringToMemory : StringRef → JuliaLean.base.io.M (JobBufferHeap Ref Other)
      JuliaLean.base.iobuffer.ByteMemory)
    (bytes : JuliaLean.base.pointer.ByteHeap) (job : PrecompileJob Ref) (other : Other)
    (fields : JuliaLean.base.iobuffer.Fields JuliaLean.base.iobuffer.ByteMemory),
    calls.sameRef job.output job.output = true → fields.writable = true → fields.seekable = false →
    clear_failure_native calls allocateString stringToMemory
      { bytes := bytes, buffers := [(job.output, fields)], other := (job, other) } =
      some (.error (.jl (.argumentError "truncate failed, IOBuffer is not seekable"),
        { bytes := bytes, buffers := [(job.output, fields)],
          other := ({ job with status := .JOB_PENDING, error_msg := [] }, other) }))

theorem clearFailureNonseekableMutation_proven : ClearFailureNonseekableMutation := by
  intro StringRef Ref Other calls allocateString stringToMemory bytes job other fields same writable nonseekable
  simp [clear_failure_native, JuliaLean.base.io.getWorld,
    JuliaLean.base.io.setWorld, JuliaLean.base.iobuffer.source_truncate,
    JuliaLean.base.iobuffer.bindHeapAccess, JuliaLean.base.iobuffer.findBufferFields,
    JuliaLean.base.iobuffer.genericIOError, same, writable, nonseekable,
    bind, pure, throw, throwThe, MonadExceptOf.throw]

/-- Output remains enabled only while another foreground monitor is counted.
The comparison and conditional state change occur after acquisition of the same
stored lock; an acquisition error leaves the body unexecuted. -/
def MonitorOutputSelection : Prop :=
  ∀ (T : Rt) (E Other Task Queue Spin Entry Slot Source Token LockState Value : Type)
    (runtime : JuliaLean.base.lock.Runtime E (BackgroundPrecompileState T × Other)
      T.Lock Task Queue Spin Entry Slot Source Token LockState Value)
    (counted : Bool) (before : BackgroundPrecompileState T × Other),
    (∀ error failed,
      JuliaLean.base.lock.lock runtime before.1.lock .default before =
        some (.error (error, failed)) →
      stop_monitoring_native runtime counted before = some (.error (error, failed))) ∧
    (∀ locked final,
      JuliaLean.base.lock.lock runtime before.1.lock .default before =
        some (.ok ((), locked)) →
      let others := decide (locked.1.foreground_monitors.val > (if counted then 1 else 0))
      let updated := if others then locked else
        ({ locked.1 with monitoring := false }, locked.2)
      JuliaLean.base.lock.unlock runtime before.1.lock updated =
        some (.ok ((), final)) →
      stop_monitoring_native runtime counted before = some (.ok (others, final)))

theorem monitorOutputSelection_proven : MonitorOutputSelection := by
  intro T E Other Task Queue Spin Entry Slot Source Token LockState Value runtime counted before
  constructor
  · intro error failed acquisition
    unfold stop_monitoring_native stop_monitoring_selected JuliaLean.base.lock.lockReentrantBody
    dsimp only
    rw [nativeLockBindRun, acquisition]
  · intro locked final acquisition
    dsimp only
    intro released
    unfold stop_monitoring_native stop_monitoring_selected JuliaLean.base.lock.lockReentrantBody
    dsimp only
    rw [nativeLockBindRun, acquisition]
    by_cases others : locked.1.foreground_monitors.val > (if counted then 1 else 0)
    · have reverse : ¬ locked.1.foreground_monitors.val ≤ (if counted then 1 else 0) := by omega
      simp [others] at released ⊢
      simp [JuliaLean.base.locks_mt.finallyDo, bind, pure,
        tryCatch, tryCatchThe, MonadExceptOf.tryCatch, others, reverse, released]
    · have reverse : locked.1.foreground_monitors.val ≤ (if counted then 1 else 0) := by omega
      simp [others] at released ⊢
      simp [JuliaLean.base.locks_mt.finallyDo, bind, pure,
        tryCatch, tryCatchThe, MonadExceptOf.tryCatch, others, reverse, released]

open JuliaLean JuliaLean.base.precompilation
open JuliaLean.base.strings.string
open JuliaLean.base.pointer JuliaLean.base.cmem

private theorem pcTailIndexValue (n : Int)
    (lo : -(2 ^ 63 : Int) ≤ n) (hi : n < 2 ^ 63) :
    (JuliaLean.Strings.ix n).val = n := by
  change wrapInt .i64 n = n
  apply wrapInt_of_inRange .i64 n
  change -(2 ^ 63 : Int) ≤ n ∧ n ≤ 2 ^ 63 - 1
  omega

private theorem pcTailAddOneValue (i : Index) (room : i.val + 1 < 2 ^ 63) :
    (i + JuliaLean.Strings.ix 1).val = i.val + 1 := by
  have range := i.property
  change -(2 ^ 63 : Int) ≤ i.val ∧ i.val ≤ 2 ^ 63 - 1 at range
  change wrapInt .i64 (i.val + (JuliaLean.Strings.ix 1).val) = i.val + 1
  rw [show (JuliaLean.Strings.ix 1).val = 1 by rfl]
  apply wrapInt_of_inRange .i64
  change -(2 ^ 63 : Int) ≤ i.val + 1 ∧ i.val + 1 ≤ 2 ^ 63 - 1
  omega

private theorem pcTailSubValue (i : Index) (k : Int)
    (nonnegative : 0 ≤ i.val) (small : 0 ≤ k ∧ k ≤ 3) :
    (i - JuliaLean.Strings.ix k).val = i.val - k := by
  have range := i.property
  change -(2 ^ 63 : Int) ≤ i.val ∧ i.val ≤ 2 ^ 63 - 1 at range
  change wrapInt .i64 (i.val - (JuliaLean.Strings.ix k).val) = i.val - k
  rw [pcTailIndexValue k (by omega) (by omega)]
  apply wrapInt_of_inRange .i64
  change -(2 ^ 63 : Int) ≤ i.val - k ∧ i.val - k ≤ 2 ^ 63 - 1
  omega

private theorem pcTailMemcmpEqual (heap : ByteHeap) (left right count : Nat)
    (equal : ∀ offset, offset < count →
      heap.readByte (left + offset) = heap.readByte (right + offset)) :
    (StandardC.cMemcmp heap left right count).val = 0 := by
  induction count generalizing left right with
  | zero => rfl
  | succ count ih =>
      have head := equal 0 (by omega)
      simp only [Nat.add_zero] at head
      simp only [StandardC.cMemcmp, head, ite_true]
      apply ih
      intro offset bound
      have next := equal (offset + 1) (by omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 offset] using next

private theorem pcTailIdenticalByte (bytes : List UInt8) (offset : Nat)
    (fits : bytes.length < 2 ^ 63) (bound : offset < bytes.length) :
    (if addressMod offset < bytes.length + 1 then bytes.getD (addressMod offset) 0
      else bytes.getD (addressMod offset - (bytes.length + 1)) 0) =
    (if addressMod (bytes.length + 1 + offset) < bytes.length + 1 then
       bytes.getD (addressMod (bytes.length + 1 + offset)) 0
     else bytes.getD (addressMod (bytes.length + 1 + offset) - (bytes.length + 1)) 0) := by
  have left : addressMod offset = offset := Nat.mod_eq_of_lt (by omega)
  have right : addressMod (bytes.length + 1 + offset) = bytes.length + 1 + offset :=
    Nat.mod_eq_of_lt (by omega)
  rw [left, right, if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

private theorem pcTailNatIndex (n : Nat) (fits : n < 2 ^ 63) :
    (JuliaLean.Strings.ix (n : Int)).val = (n : Int) :=
  pcTailIndexValue _ (by omega) (by omega)

private theorem pcTailMemcmpAtLength (path : JuliaLean.base.path.Path) (count : Index)
    (fits : path.bytes.length < 2 ^ 63) (countValue : count.val.toNat = path.bytes.length) :
    JuliaLean.base.path.PathBinding.memcmpBytes path path count = 0 := by
  let bytes := path.bytes
  let right := bytes.length + 1
  let byteAt := fun addr : Nat => JInt.wrap .u8 (Int.ofNat
    (if addr < right then bytes.getD addr 0 else bytes.getD (addr - right) 0).toNat)
  let heap : ByteHeap := ⟨byteAt, fun addr =>
    decide (addr < bytes.length ∨ right ≤ addr ∧ addr < right + bytes.length)⟩
  have sameBytes (offset : Nat) (bound : offset < bytes.length) :
      heap.readByte (0 + offset) = heap.readByte (right + offset) := by
    rw [Nat.zero_add]
    exact congrArg (fun b : UInt8 => JInt.wrap .u8 (Int.ofNat b.toNat))
      (pcTailIdenticalByte bytes offset fits bound)
  change (StandardC.cMemcmp heap 0 right count.val.toNat).val = 0
  exact (congrArg (fun k => (StandardC.cMemcmp heap 0 right k).val) countValue).trans
    (pcTailMemcmpEqual heap 0 right bytes.length sameBytes)

private theorem pcTailMemcmpSelf (path : JuliaLean.base.path.Path)
    (fits : path.bytes.length < 2 ^ 63) :
    JuliaLean.base.path.PathBinding.memcmpBytes path path
      (stringViewNcodeunits (JuliaLean.base.path.PathBinding.byteView path)) = 0 := by
  let count := stringViewNcodeunits (JuliaLean.base.path.PathBinding.byteView path)
  have lengthValue : count.val = Int.ofNat path.bytes.length := pcTailNatIndex path.bytes.length fits
  have countValue : count.val.toNat = path.bytes.length :=
    (congrArg Int.toNat lengthValue).trans (Int.toNat_natCast _)
  exact pcTailMemcmpAtLength path count fits countValue

private theorem pcTailByteBounds (byte low high : UInt8)
    (inside : stringBetweenByte byte low high = true) :
    low.toNat ≤ byte.toNat ∧ byte.toNat ≤ high.toNat := by
  simp only [stringBetweenByte, between, Bool.and_eq_true, decide_eq_true_eq] at inside
  exact ⟨UInt8.le_iff_toNat_le.mp inside.1, UInt8.le_iff_toNat_le.mp inside.2⟩
private theorem pcTailPreviousRoom (a b k : Int) (room : a + 1 < 2 ^ 63)
    (previous : b = a - k) (hk : 0 ≤ k) : b + 1 < 2 ^ 63 := by
  omega

private theorem pcTailPositive (x : Int) (nonnegative : 0 ≤ x) (nonzero : x ≠ 0) :
    1 ≤ x := by omega


private theorem pcTailNextindLastOfReads {S : Type} (view : S)
    (ncodeunits : S → Index)
    (read : Bool → S → Index → JuliaLean.Strings.SJl UInt8) (byteAt : Index → UInt8)
    (nonnegative : 0 ≤ (ncodeunits view).val)
    (successorRoom : (ncodeunits view).val + 1 < 2 ^ 63)
    (readAt : ∀ index : Index, 1 ≤ index.val → index.val ≤ (ncodeunits view).val →
      read false view index = .ok (byteAt index)) :
    nextindStr ncodeunits stringBetweenIndex stringBetweenByte read view (ncodeunits view) =
      .ok (ncodeunits view + JuliaLean.Strings.ix 1) := by
  let i := ncodeunits view
  let p1 := i - JuliaLean.Strings.ix 1
  let p2 := i - JuliaLean.Strings.ix 2
  let p3 := i - JuliaLean.Strings.ix 3
  let after := i + JuliaLean.Strings.ix 1
  have afterValue : after.val = i.val + 1 := pcTailAddOneValue i successorRoom
  have p1Value : p1.val = i.val - 1 := pcTailSubValue i 1 nonnegative (by decide)
  have p2Value : p2.val = i.val - 2 := pcTailSubValue i 2 nonnegative (by decide)
  have p3Value : p3.val = i.val - 3 := pcTailSubValue i 3 nonnegative (by decide)
  have p1Next : p1 + JuliaLean.Strings.ix 1 = i := by
    apply Subtype.ext
    rw [pcTailAddOneValue p1 (pcTailPreviousRoom _ _ 1 successorRoom p1Value (by decide)), p1Value]
    omega
  have p2Next : p2 + JuliaLean.Strings.ix 1 = p1 := by
    apply Subtype.ext
    rw [pcTailAddOneValue p2 (pcTailPreviousRoom _ _ 2 successorRoom p2Value (by decide)), p2Value, p1Value]
    omega
  have p3Next : p3 + JuliaLean.Strings.ix 1 = p2 := by
    apply Subtype.ext
    rw [pcTailAddOneValue p3 (pcTailPreviousRoom _ _ 3 successorRoom p3Value (by decide)), p3Value, p2Value]
    omega
  have afterGt : after.val > i.val := by omega
  have p1NotGt : ¬ p1.val > i.val := by omega
  have p2NotGt : ¬ p2.val > i.val := by omega
  have p3NotGe : ¬ p3.val ≥ i.val := by omega
  have p2NotGe : ¬ p2.val ≥ i.val := by omega
  have p1NotGe : ¬ p1.val ≥ i.val := by omega
  have upperStep : (ncodeunits view).val < (i + JuliaLean.Strings.ix 1).val :=
    afterGt
  have limit1 : ¬ (ncodeunits view).val < p1.val := p1NotGt
  have limit2 : ¬ (ncodeunits view).val < p2.val := p2NotGt
  have limit0 : ¬ (ncodeunits view).val < i.val := Int.lt_irrefl _
  by_cases zero : i.val = 0
  · have equation : i + JuliaLean.Strings.ix 1 = JuliaLean.Strings.ix 1 := by
      apply Subtype.ext
      rw [pcTailAddOneValue i successorRoom, zero]
      rfl
    change nextindStr ncodeunits stringBetweenIndex stringBetweenByte
      read view i = .ok (i + JuliaLean.Strings.ix 1)
    simp only [nextindStr, zero, beq_self_eq_true, ite_true, Pure.pure, Except.pure,
      equation]
  have positive : 1 ≤ i.val := pcTailPositive i.val nonnegative zero
  have zeroTest : (i.val == 0) = false := beq_eq_false_iff_ne.mpr zero
  have afterTest : (i.val == (ncodeunits view + JuliaLean.Strings.ix 1).val) = false := by
    apply beq_eq_false_iff_ne.mpr
    change i.val ≠ after.val
    omega
  have inside : stringBetweenIndex i (JuliaLean.Strings.ix 1) (ncodeunits view) = true := by
    change stringBetweenIndex i (JuliaLean.Strings.ix 1) i = true
    simp only [stringBetweenIndex, between, Bool.and_eq_true, decide_eq_true_eq,
      show (JuliaLean.Strings.ix 1).val = 1 by rfl]
    exact ⟨positive, Int.le_refl _⟩
  let b0 := byteAt i
  let b1 := byteAt p1
  let b2 := byteAt p2
  let b3 := byteAt p3
  have read0 : read false view i = .ok b0 :=
    readAt i positive (Int.le_refl _)
  have sameCase
      (same : thisindString ncodeunits stringBetweenIndex stringBetweenByte
        read view i = .ok i) :
      nextindStr ncodeunits stringBetweenIndex stringBetweenByte
        read view i = .ok after := by
    cases classTest : stringBetweenByte b0 0x80 0xf7 <;>
      by_cases continuation : b0 < 0xc0 <;>
      simp [nextindStr, zeroTest, inside, read0, classTest, continuation, same,
        upperStep, after, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have oneCase
      (previous : thisindString ncodeunits stringBetweenIndex stringBetweenByte
        read view i = .ok p1)
      (previousPositive : 0 < p1.val)
      (lead : stringBetweenByte b1 0xc0 0xf7 = true)
      (cont0 : b0 &&& 0xc0 = 0x80) :
      nextindStr ncodeunits stringBetweenIndex stringBetweenByte
        read view i = .ok after := by
    have bounds := pcTailByteBounds b1 0xc0 0xf7 lead
    change 192 ≤ b1.toNat ∧ b1.toNat ≤ 247 at bounds
    have low : ¬ b1 < 0x80 := by change ¬ b1.toNat < 128; omega
    have high : ¬ 0xf8 ≤ b1 := by change ¬ 248 ≤ b1.toNat; omega
    have validLead : b1 ≥ 0xc0 := by change 192 ≤ b1.toNat; omega
    have read1 : read false view p1 = .ok b1 :=
      readAt p1 (by omega) (by omega)
    cases classTest : stringBetweenByte b0 0x80 0xf7 <;>
      by_cases continuation : b0 < 0xc0 <;>
      simp [nextindStr, zeroTest, inside, read0, classTest, continuation,
        previous, p1NotGe, read1, low, high, validLead, p1Next, cont0,
        upperStep, limit0, after, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have twoCase
      (previous : thisindString ncodeunits stringBetweenIndex stringBetweenByte
        read view i = .ok p2)
      (previousPositive : 0 < p2.val)
      (lead : stringBetweenByte b2 0xe0 0xf7 = true)
      (cont0 : b0 &&& 0xc0 = 0x80) (cont1 : b1 &&& 0xc0 = 0x80) :
      nextindStr ncodeunits stringBetweenIndex stringBetweenByte
        read view i = .ok after := by
    have bounds := pcTailByteBounds b2 0xe0 0xf7 lead
    change 224 ≤ b2.toNat ∧ b2.toNat ≤ 247 at bounds
    have low : ¬ b2 < 0x80 := by change ¬ b2.toNat < 128; omega
    have high : ¬ 0xf8 ≤ b2 := by change ¬ 248 ≤ b2.toNat; omega
    have validLead : b2 ≥ 0xc0 := by change 192 ≤ b2.toNat; omega
    have notShort : ¬ b2 < 0xe0 := by change ¬ b2.toNat < 224; omega
    have read1 : read false view p1 = .ok b1 :=
      readAt p1 (by omega) (by omega)
    have read2 : read false view p2 = .ok b2 :=
      readAt p2 (by omega) (by omega)
    cases classTest : stringBetweenByte b0 0x80 0xf7 <;>
      by_cases continuation : b0 < 0xc0 <;>
      simp [nextindStr, zeroTest, inside, read0, classTest, continuation,
        previous, p2NotGe, read2, low, high, validLead, p2Next, p1Next,
        limit1, read1, cont1, cont0, notShort,
        upperStep, limit0, after, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have threeCase
      (previous : thisindString ncodeunits stringBetweenIndex stringBetweenByte
        read view i = .ok p3)
      (previousPositive : 0 < p3.val)
      (lead : stringBetweenByte b3 0xf0 0xf7 = true)
      (cont0 : b0 &&& 0xc0 = 0x80) (cont1 : b1 &&& 0xc0 = 0x80)
      (cont2 : b2 &&& 0xc0 = 0x80) :
      nextindStr ncodeunits stringBetweenIndex stringBetweenByte
        read view i = .ok after := by
    have bounds := pcTailByteBounds b3 0xf0 0xf7 lead
    change 240 ≤ b3.toNat ∧ b3.toNat ≤ 247 at bounds
    have low : ¬ b3 < 0x80 := by change ¬ b3.toNat < 128; omega
    have high : ¬ 0xf8 ≤ b3 := by change ¬ 248 ≤ b3.toNat; omega
    have validLead : b3 ≥ 0xc0 := by change 192 ≤ b3.toNat; omega
    have notShort : ¬ b3 < 0xe0 := by change ¬ b3.toNat < 224; omega
    have notMedium : ¬ b3 < 0xf0 := by change ¬ b3.toNat < 240; omega
    have read1 : read false view p1 = .ok b1 :=
      readAt p1 (by omega) (by omega)
    have read2 : read false view p2 = .ok b2 :=
      readAt p2 (by omega) (by omega)
    have read3 : read false view p3 = .ok b3 :=
      readAt p3 (by omega) (by omega)
    cases classTest : stringBetweenByte b0 0x80 0xf7 <;>
      by_cases continuation : b0 < 0xc0 <;>
      simp [nextindStr, zeroTest, inside, read0, classTest, continuation,
        previous, p3NotGe, read3, low, high, validLead, p3Next, p2Next, p1Next,
        limit2, limit1, read2, read1, cont2, cont1, cont0, notShort, notMedium,
        upperStep, limit0, after, Bind.bind, Except.bind, Pure.pure, Except.pure]
  change nextindStr ncodeunits stringBetweenIndex stringBetweenByte
    read view i = .ok after
  cases step0 : ((b0 &&& 0xc0 == 0x80) && decide ((i - JuliaLean.Strings.ix 1).val > 0)) with
  | false =>
      apply sameCase
      simp only [thisindString, thisindStr, zeroTest, afterTest, inside, read0, step0,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
  | true =>
      have pair0 := Bool.and_eq_true_iff.mp step0
      have cont0 : b0 &&& 0xc0 = 0x80 := beq_iff_eq.mp pair0.1
      have positive1 : 0 < p1.val := by
        simpa only [decide_eq_true_eq] using pair0.2
      have read1 : read false view (i - JuliaLean.Strings.ix 1) = .ok b1 :=
        readAt p1 (by omega) (by omega)
      cases lead1 : stringBetweenByte b1 0xc0 0xf7 with
      | true =>
          apply oneCase _ positive1 lead1 cont0
          simp only [thisindString, thisindStr, zeroTest, afterTest, inside, read0, step0,
            read1, lead1, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
            Bind.bind, Except.bind, Pure.pure, Except.pure]
          rfl
      | false =>
          cases step1 : ((b1 &&& 0xc0 == 0x80) && decide ((i - JuliaLean.Strings.ix 2).val > 0)) with
          | false =>
              apply sameCase
              simp only [thisindString, thisindStr, zeroTest, afterTest, inside, read0, step0,
                read1, lead1, step1, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                Bind.bind, Except.bind, Pure.pure, Except.pure]
          | true =>
              have pair1 := Bool.and_eq_true_iff.mp step1
              have cont1 : b1 &&& 0xc0 = 0x80 := beq_iff_eq.mp pair1.1
              have positive2 : 0 < p2.val := by
                simpa only [decide_eq_true_eq] using pair1.2
              have read2 : read false view (i - JuliaLean.Strings.ix 2) = .ok b2 :=
                readAt p2 (by omega) (by omega)
              cases lead2 : stringBetweenByte b2 0xe0 0xf7 with
              | true =>
                  apply twoCase _ positive2 lead2 cont0 cont1
                  simp only [thisindString, thisindStr, zeroTest, afterTest, inside, read0, step0,
                    read1, lead1, step1, read2, lead2,
                    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                    Bind.bind, Except.bind, Pure.pure, Except.pure]
                  rfl
              | false =>
                  cases step2 : ((b2 &&& 0xc0 == 0x80) &&
                      decide ((i - JuliaLean.Strings.ix 3).val > 0)) with
                  | false =>
                      apply sameCase
                      simp only [thisindString, thisindStr, zeroTest, afterTest, inside, read0, step0,
                        read1, lead1, step1, read2, lead2, step2,
                        Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                        Bind.bind, Except.bind, Pure.pure, Except.pure]
                  | true =>
                      have pair2 := Bool.and_eq_true_iff.mp step2
                      have cont2 : b2 &&& 0xc0 = 0x80 := beq_iff_eq.mp pair2.1
                      have positive3 : 0 < p3.val := by
                        simpa only [decide_eq_true_eq] using pair2.2
                      have read3 : read false view (i - JuliaLean.Strings.ix 3) = .ok b3 :=
                        readAt p3 (by omega) (by omega)
                      cases lead3 : stringBetweenByte b3 0xf0 0xf7 with
                      | true =>
                          apply threeCase _ positive3 lead3 cont0 cont1 cont2
                          simp only [thisindString, thisindStr, zeroTest, afterTest, inside, read0, step0,
                            read1, lead1, step1, read2, lead2, step2, read3, lead3,
                            Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                            Bind.bind, Except.bind, Pure.pure, Except.pure]
                          rfl
                      | false =>
                          apply sameCase
                          simp only [thisindString, thisindStr, zeroTest, afterTest, inside, read0, step0,
                            read1, lead1, step1, read2, lead2, step2, read3, lead3,
                            Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                            Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem pcTailNextindLast (view : StringView (List UInt8))
    (room : view.data.length + 1 < 2 ^ 63) :
    nextindStr stringViewNcodeunits stringBetweenIndex stringBetweenByte
      stringViewCodeunitAt view (stringViewNcodeunits view) =
        .ok (stringViewNcodeunits view + JuliaLean.Strings.ix 1) := by
  have value : (stringViewNcodeunits view).val = (view.data.length : Int) :=
    pcTailNatIndex view.data.length (Nat.lt_trans (Nat.lt_succ_self _) room)
  apply pcTailNextindLastOfReads view stringViewNcodeunits stringViewCodeunitAt (stringViewByteAt view)
  · rw [value]
    exact Int.natCast_nonneg _
  · rw [value]
    omega
  · intro index lower upper
    rw [value] at upper
    change index.val ≤ Int.ofNat view.data.length at upper
    simp only [stringViewCodeunitAt, lower, upper, decide_true, Bool.and_self, ite_true]

private theorem pcTailPrefixSelf {S E : Type}
    (ops : JuliaLean.base.strings.util.DenseStringOps S E) (s : S)
    (compared : ops.memcmp s s (ops.sizeof s) = .ok 0)
    (advanced : ops.nextind s (ops.ncodeunits s) =
      .ok (ops.ncodeunits s + JuliaLean.base.strings.basic.int 1)) :
    JuliaLean.base.strings.util.startswithDense ops s s = .ok true := by
  simp [JuliaLean.base.strings.util.startswithDense, compared, advanced,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem pcTailDenseNextind (path : JuliaLean.base.path.Path) (i : Index) :
    JuliaLean.base.path.PathBinding.denseOps.nextind path i =
      (nextindStr stringViewNcodeunits stringBetweenIndex stringBetweenByte
        stringViewCodeunitAt (JuliaLean.base.path.PathBinding.byteView path) i).mapError
        JuliaLean.base.path.PathError.string := rfl

private theorem pcTailDenseCount (path : JuliaLean.base.path.Path) :
    JuliaLean.base.path.PathBinding.denseOps.ncodeunits path =
      stringViewNcodeunits (JuliaLean.base.path.PathBinding.byteView path) := rfl

private theorem pcTailStdlibSelf
    (spec : JuliaLean.base.loading.PkgLoadSpec)
    (room : spec.path.length + 1 < 2 ^ 63) :
    is_stdlib_source_native spec ⟨spec.path⟩ = .ok true := by
  let path : JuliaLean.base.path.Path := ⟨spec.path⟩
  let ops := JuliaLean.base.path.PathBinding.denseOps
  have fits : path.bytes.length < 2 ^ 63 := Nat.lt_trans (Nat.lt_succ_self _) room
  have compared : ops.memcmp path path (ops.sizeof path) = .ok 0 :=
    congrArg Except.ok (pcTailMemcmpSelf path fits)
  have advanced : ops.nextind path (ops.ncodeunits path) =
      .ok (ops.ncodeunits path + JuliaLean.base.strings.basic.int 1) := by
    dsimp only [ops]
    rw [pcTailDenseCount, pcTailDenseNextind,
      pcTailNextindLast (JuliaLean.base.path.PathBinding.byteView path) room] <;> rfl
  exact pcTailPrefixSelf ops path compared advanced

private theorem pcTailNextindBadLead {S : Type} (view : S) (ncodeunits : S → Index)
    (read : Bool → S → Index → JuliaLean.Strings.SJl UInt8)
    (zeroTest : ((ncodeunits view).val == 0) = false)
    (inside : stringBetweenIndex (ncodeunits view) (JuliaLean.Strings.ix 1)
      (ncodeunits view) = true)
    (readLast : read false view (ncodeunits view) = .ok 0xc0)
    (afterNotGt : ¬ (ncodeunits view).val < (ncodeunits view + JuliaLean.Strings.ix 1).val)
    (readAfter : read false view (ncodeunits view + JuliaLean.Strings.ix 1) =
      .error (.jl .boundsError)) :
    nextindStr ncodeunits stringBetweenIndex stringBetweenByte read view (ncodeunits view) =
      .error (.jl .boundsError) := by
  have leadClass : stringBetweenByte (0xc0 : UInt8) 0x80 0xf7 = true := by decide
  have notContinuation : ¬ (0xc0 : UInt8) < 0xc0 := by decide
  simp only [nextindStr, zeroTest, inside, readLast, leadClass, notContinuation,
    afterNotGt, readAfter, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem pcTailWrapSuccessor (i : Index) (maximum : i.val = (2 ^ 63 : Int) - 1) :
    (i + JuliaLean.Strings.ix 1).val = -(2 ^ 63 : Int) := by
  change wrapInt .i64 (i.val + 1) = -(2 ^ 63 : Int)
  rw [maximum]
  decide +kernel

/-- The byte-list model can wrap the one-past-end index. No native Julia
allocation of this size is assumed. -/
theorem StdlibSourcePrefix_nextindModelGap
    (view : StringView (List UInt8))
    (lengthBoundary : view.data.length = 2 ^ 63 - 1)
    (lastByte : stringViewByteAt view (stringViewNcodeunits view) = 0xc0) :
    nextindStr stringViewNcodeunits stringBetweenIndex stringBetweenByte
      stringViewCodeunitAt view (stringViewNcodeunits view) =
        .error (.jl .boundsError) := by
  let i := stringViewNcodeunits view
  let after := i + JuliaLean.Strings.ix 1
  have lengthFits : view.data.length < 2 ^ 63 := by omega
  have value : i.val = (view.data.length : Int) := pcTailNatIndex view.data.length lengthFits
  have maximum : i.val = (2 ^ 63 : Int) - 1 := by omega
  have positive : 1 ≤ i.val := by omega
  have upper : i.val ≤ (view.data.length : Int) := by omega
  have zeroTest : (i.val == 0) = false :=
    beq_eq_false_iff_ne.mpr (by omega)
  have inside : stringBetweenIndex i (JuliaLean.Strings.ix 1) (stringViewNcodeunits view) = true := by
    change stringBetweenIndex i (JuliaLean.Strings.ix 1) i = true
    simp only [stringBetweenIndex, between, Bool.and_eq_true, decide_eq_true_eq,
      show (JuliaLean.Strings.ix 1).val = 1 by rfl]
    exact ⟨positive, Int.le_refl _⟩
  have byte : stringViewByteAt view i = (0xc0 : UInt8) := lastByte
  have readLast : stringViewCodeunitAt false view i = .ok (0xc0 : UInt8) := by
    simp [stringViewCodeunitAt, positive, upper, byte]
  have afterValue : after.val = -(2 ^ 63 : Int) := pcTailWrapSuccessor i maximum
  have afterNotGt : ¬ (stringViewNcodeunits view).val < (i + JuliaLean.Strings.ix 1).val :=
    show ¬ after.val > i.val by omega
  have afterBelow : ¬ 1 ≤ (i + JuliaLean.Strings.ix 1).val := show ¬ 1 ≤ after.val by omega
  have readAfter : stringViewCodeunitAt false view (i + JuliaLean.Strings.ix 1) =
      .error (.jl .boundsError) := by
    simp only [stringViewCodeunitAt, afterBelow, decide_false, Bool.false_and,
      Bool.false_eq_true, ite_false]
  exact pcTailNextindBadLead view stringViewNcodeunits stringViewCodeunitAt
    zeroTest inside readLast afterNotGt readAfter

private theorem pcTailPrefixFailure {S E : Type}
    (ops : JuliaLean.base.strings.util.DenseStringOps S E) (s : S) (error : E)
    (compared : ops.memcmp s s (ops.sizeof s) = .ok 0)
    (failed : ops.nextind s (ops.ncodeunits s) = .error error) :
    JuliaLean.base.strings.util.startswithDense ops s s = .error error := by
  simp [JuliaLean.base.strings.util.startswithDense, compared, failed,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The boundary overflow propagates through the installed self-prefix binding. -/
theorem StdlibSourcePrefix_modelError (spec : JuliaLean.base.loading.PkgLoadSpec)
    (length : spec.path.length = 2 ^ 63 - 1)
    (lastByte : let view := JuliaLean.base.path.PathBinding.byteView ⟨spec.path⟩
      stringViewByteAt view (stringViewNcodeunits view) = 0xc0) :
    is_stdlib_source_native spec ⟨spec.path⟩ =
      .error (.string (.jl .boundsError)) := by
  let path : JuliaLean.base.path.Path := ⟨spec.path⟩
  let ops := JuliaLean.base.path.PathBinding.denseOps
  have fits : path.bytes.length < 2 ^ 63 := by change spec.path.length < _; omega
  have compared : ops.memcmp path path (ops.sizeof path) = .ok 0 :=
    congrArg Except.ok (pcTailMemcmpSelf path fits)
  have failed : ops.nextind path (ops.ncodeunits path) = .error (.string (.jl .boundsError)) := by
    dsimp only [ops]
    rw [pcTailDenseCount, pcTailDenseNextind,
      StdlibSourcePrefix_nextindModelGap (JuliaLean.base.path.PathBinding.byteView path)
        length lastByte] <;> rfl
  exact pcTailPrefixFailure ops path _ compared failed

private theorem pcTailPrefixBoundaryWitness (n : Nat) (hn : n = 2 ^ 63 - 1) :
    ∃ spec : JuliaLean.base.loading.PkgLoadSpec, spec.path.length < 2 ^ 63 ∧
      is_stdlib_source_native spec ⟨spec.path⟩ = .error (.string (.jl .boundsError)) := by
  let bytes := List.replicate n (0xc0 : UInt8)
  let spec : JuliaLean.base.loading.PkgLoadSpec := ⟨bytes, (ji 0, ji 0)⟩
  have hlen : bytes.length = n := List.length_replicate
  have hfits : bytes.length < 2 ^ 63 := by omega
  refine ⟨spec, hfits, StdlibSourcePrefix_modelError spec (hlen.trans hn) ?_⟩
  let view := JuliaLean.base.path.PathBinding.byteView ⟨spec.path⟩
  have hindex : (stringViewNcodeunits view).val = Int.ofNat bytes.length :=
    pcTailNatIndex bytes.length hfits
  change stringViewByteAt view (stringViewNcodeunits view) = 0xc0
  unfold stringViewByteAt byteListGet
  rw [hindex]
  change (List.replicate n (0xc0 : UInt8)).getD (bytes.length - 1) 0 = 0xc0
  rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_replicate,
    ite_eq_left (show n - 1 < n by omega)]
  rfl

/-- The proposition is false in the byte-list model. The symbolic
witness makes no claim about allocation of a native Julia string. -/
theorem StdlibSourcePrefix_modelRefuted : ¬ StdlibSourcePrefix := by
  intro contract
  obtain ⟨spec, fits, failed⟩ := pcTailPrefixBoundaryWitness (2 ^ 63 - 1) rfl
  have success := contract spec fits
  rw [failed] at success
  cases success

/-- The prefix statement with the path length restricted to reasonable
integers. Every code unit is UInt8 and therefore already within the same bound. -/
def StdlibSourcePrefixReasonable : Prop :=
  ∀ (spec : JuliaLean.base.loading.PkgLoadSpec),
    (spec.path.length : Int).natAbs ≤ 2 ^ 31 →
    spec.path.length < 2 ^ 63 →
    is_stdlib_source_native spec ⟨spec.path⟩ = .ok true

theorem StdlibSourcePrefixReasonable_weaken :
    StdlibSourcePrefix → StdlibSourcePrefixReasonable := by
  intro contract spec _ fits
  apply contract spec fits

theorem StdlibSourcePrefixReasonable_proven : StdlibSourcePrefixReasonable := by
  intro spec reasonable _
  apply pcTailStdlibSelf
  change spec.path.length ≤ 2 ^ 31 at reasonable
  omega

/-- Sufficient-domain companion: require representability of the one-past-end
index as well as the byte count. All byte sequences are still allowed. -/
def StdlibSourcePrefixCorrected : Prop :=
  ∀ (spec : JuliaLean.base.loading.PkgLoadSpec),
    spec.path.length + 1 < 2 ^ 63 →
    is_stdlib_source_native spec ⟨spec.path⟩ = .ok true

theorem StdlibSourcePrefixCorrected_proven : StdlibSourcePrefixCorrected := by
  intro spec room
  exact pcTailStdlibSelf spec room

def entries : List Entry := [
  { id := "precompilation-monitor-output-selection", juliaFile := "base/precompilation.jl"
    juliaFns := ["stop_monitoring_unless_waited_on"]
    statement := "Stopping a monitor disables output exactly when no other foreground monitor is counted; comparison and mutation occur under the stored lock, and acquisition errors propagate before the body."
    source := "base/precompilation.jl:1852-1858 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``MonitorOutputSelection, thm := some ``monitorOutputSelection_proven },
  { id := "precompilation-clear-failure-readonly-mutation", juliaFile := "base/precompilation.jl"
    juliaFns := ["clear_failure!"]
    statement := "Clearing failure resets the job status and error message before a read-only output buffer rejects truncation, preserving those mutations on error."
    source := "base/precompilation.jl:206-210 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ClearFailureReadonlyMutation, thm := some ``clearFailureReadonlyMutation_proven },
  { id := "precompilation-clear-failure-nonseekable-mutation", juliaFile := "base/precompilation.jl"
    juliaFns := ["clear_failure!"]
    statement := "Clearing failure resets the job status and error message before a nonseekable output buffer rejects truncation, preserving those mutations on error."
    source := "base/precompilation.jl:206-210 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ClearFailureNonseekableMutation, thm := some ``clearFailureNonseekableMutation_proven },

  { id := "precompilation-context-fields-preserved", juliaFile := "base/precompilation.jl"
    juliaFns := ["unstable_iocontext"]
    statement := "Rewrapping an IOContext retains the wrapped stream and all formatting properties."
    source := "base/precompilation.jl:372 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ContextFieldsPreserved, thm := some ``contextFieldsPreserved_proven },
  { id := "precompilation-plain-context-properties", juliaFile := "base/precompilation.jl"
    juliaFns := ["unstable_iocontext"]
    statement := "Wrapping a plain stream retains that stream and the properties supplied by its IO methods."
    source := "base/precompilation.jl:373 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``PlainContextProperties, thm := some ``plainContextProperties_proven },
  { id := "precompilation-progress-bottom-formatting-failure", juliaFile := "base/precompilation.jl"
    juliaFns := ["ansi_moveup", "print_progress_bottom"]
    statement := "A movement-string construction error propagates before the terminal bottom helper prints anything."
    source := "base/precompilation.jl:354,540 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ProgressBottomFormattingFailure, thm := some ``progressBottomFormattingFailure_proven },
  { id := "precompilation-progress-bottom-arguments", juliaFile := "base/precompilation.jl"
    juliaFns := ["print_progress_bottom"]
    statement := "The terminal bottom helper preserves four separate print arguments and the selected printer's result."
    source := "base/precompilation.jl:540 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ProgressBottomArguments, thm := some ``progressBottomArguments_proven },
  { id := "precompilation-styled-header-failure", juliaFile := "base/precompilation.jl"
    juliaFns := ["printpkgstyle"]
    statement := "A failed styled header propagates before the trailing message printer is called."
    source := "base/precompilation.jl:375-380 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``StyledHeaderFailure, thm := some ``styledHeaderFailure_proven },

  { id := "precompilation-stdlib-source-prefix", juliaFile := "base/precompilation.jl"
    juliaFns := ["is_stdlib_source"]
    statement := "A source path equal to the standard-library path is recognized."
    source := "base/precompilation.jl:2658 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .todo, prop := ``StdlibSourcePrefix
    rprop := some ``StdlibSourcePrefixReasonable,
    rweaken := some ``StdlibSourcePrefixReasonable_weaken,
    rstatus := .proven, rthm := some ``StdlibSourcePrefixReasonable_proven,
    notes := "The maximum path length does not guarantee a representable one-past-end index; the reasonable-input tier does." },
  { id := "precompilation-started-update", juliaFile := "base/precompilation.jl"
    juliaFns := ["mark_started!"]
    statement := "Starting a job stores and returns its supplied timestamp and preserves unrelated fields."
    source := "base/precompilation.jl @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``StartedUpdate, thm := some ``startedUpdate_proven },
  { id := "precompilation-started-default-time", juliaFile := "base/precompilation.jl"
    juliaFns := ["mark_started!"]
    statement := "The default timestamp observes the installed clock before starting the job."
    source := "base/precompilation.jl @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``StartedDefaultTime, thm := some ``startedDefaultTime_proven },
  { id := "precompilation-verification-set-selection", juliaFile := "base/precompilation.jl"
    juliaFns := ["unverified_set"]
    statement := "Loading requests bypass the session verification set; other requests share it."
    source := "base/precompilation.jl @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``VerificationSetSelection, thm := some ``verificationSetSelection_proven },
  { id := "precompilation-exact-context-identity", juliaFile := "base/precompilation.jl"
    juliaFns := ["unstable_iocontext"]
    statement := "An IOContext already typed for IO retains its identity."
    source := "base/precompilation.jl @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ExactContextIdentity, thm := some ``exactContextIdentity_proven },
  { id := "precompilation-progress-start-result", juliaFile := "base/precompilation.jl"
    juliaFns := ["start_progress"]
    statement := "Progress start hides the cursor and preserves the selected stream result."
    source := "base/precompilation.jl @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ProgressStartResult, thm := some ``progressStartResult_proven },
  { id := "precompilation-progress-end-result", juliaFile := "base/precompilation.jl"
    juliaFns := ["end_progress"]
    statement := "Progress end restores the cursor and clears the line in print argument order."
    source := "base/precompilation.jl @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``ProgressEndResult, thm := some ``progressEndResult_proven },
  { id := "precompilation-styled-message-failure", juliaFile := "base/precompilation.jl"
    juliaFns := ["printpkgstyle"]
    statement := "The final printer failure propagates after the styled header succeeds."
    source := "base/precompilation.jl @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``StyledMessageFailure, thm := some ``styledMessageFailure_proven },
  { id := "precompilation-cache-bytes-query-failure", juliaFile := "base/precompilation.jl"
    juliaFns := ["_precompile_cache_bytes"]
    statement := "A failed first file query leaves the accumulated cache size at zero for every path representation."
    source := "base/precompilation.jl @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``CacheBytesQueryFailure, thm := some ``cacheBytesQueryFailure_proven },
  { id := "precompilation-background-lock-cleanup", juliaFile := "base/precompilation.jl"
    juliaFns := ["Base.lock", "Base.unlock"]
    statement := "Background locking acquires before the body and releases the stored lock after success or failure."
    source := "base/precompilation.jl @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven, prop := ``BackgroundLockCleanup, thm := some ``backgroundLockCleanup_proven }
]

end NativeBindings


def entriesRetired : List Entry := NativeBindings.entries ++ [
  { id := "runtimecov-precomp-job-state", juliaFile := "base/precompilation.jl",
    juliaFns := ["PrecompileJob", "is_pending", "is_started", "is_recompiled", "is_soft_error",
      "is_failed", "is_dep_failed", "has_pid", "had_pid", "is_locked", "is_waiting"],
    statement := "A new precompile job is pending with no process, and each query reads exactly its corresponding status or state field.",
    source := "base/precompilation.jl:183-196 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JobQueriesBodies, thm := some ``jobQueriesBodies_proven },
  { id := "runtimecov-precomp-job-updates", juliaFile := "base/precompilation.jl",
    juliaFns := ["mark_started!", "mark_recompiled!", "mark_soft_error!", "mark_failed!",
      "mark_dep_failed!", "set_pid!", "clear_pid!", "clear_failure!"],
    statement := "Each job-state mutator changes the named fields, and clearing a failure restores pending status and empties the stored error and output.",
    source := "base/precompilation.jl:197-211 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JobUpdatesBodies, thm := some ``jobUpdatesBodies_proven,
    notes := "The source-native buffer carrier is arbitrary. Clearing composes the explicit IOBuffer truncate-to-zero contract; no private job or buffer carrier is retained." }
]

end JuliaLean.Proofs.base.precompilation

namespace JuliaLean.Proofs.base.precompilation

open JuliaLean JuliaLean.base.precompilation JuliaLean.Registry

/-- Each optional cache contributes its native Int size when present. A failed
filesystem query stops the scan and preserves the previously accumulated size. -/
def CacheBytesBody : Prop :=
  ∀ (file : Bytes → Except PError Bool) (size : Bytes → Except PError (JInt .i64)) (jl : Bytes),
    (∀ error companion, file jl = .error error →
      _precompile_cache_bytes file size jl companion = .ok (JInt.wrap .i64 0)) ∧
    (∀ error companion, file jl = .ok true → size jl = .error error →
      _precompile_cache_bytes file size jl companion = .ok (JInt.wrap .i64 0)) ∧
    (∀ n, file jl = .ok true → size jl = .ok n →
      _precompile_cache_bytes file size jl none = .ok n) ∧
    (file jl = .ok false →
      _precompile_cache_bytes file size jl none = .ok (JInt.wrap .i64 0)) ∧
    (∀ so n m, file jl = .ok true → size jl = .ok n →
      file so = .ok true → size so = .ok m →
      _precompile_cache_bytes file size jl (some so) = .ok (JInt.wrap .i64 (n.val + m.val))) ∧
    (∀ so m, file jl = .ok false → file so = .ok true → size so = .ok m →
      _precompile_cache_bytes file size jl (some so) = .ok m) ∧
    (∀ so n, file jl = .ok true → size jl = .ok n → file so = .ok false →
      _precompile_cache_bytes file size jl (some so) = .ok n) ∧
    (∀ so, file jl = .ok false → file so = .ok false →
      _precompile_cache_bytes file size jl (some so) = .ok (JInt.wrap .i64 0)) ∧
    (∀ so n error, file jl = .ok true → size jl = .ok n →
      (file so = .error error ∨ file so = .ok true ∧ size so = .error error) →
      _precompile_cache_bytes file size jl (some so) = .ok n) ∧
    (∀ so error, file jl = .ok false →
      (file so = .error error ∨ file so = .ok true ∧ size so = .error error) →
      _precompile_cache_bytes file size jl (some so) = .ok (JInt.wrap .i64 0))

attribute [local simp] Except.bind Except.pure Except.tryCatch MonadExceptOf.tryCatch

private theorem nativeAddWrapped (left right : JInt .i64) :
    JuliaLean.base.int.add left right = JInt.wrap .i64 (left.val + right.val) := by
  apply Subtype.ext
  exact JuliaLean.Proofs.base.int.add_int_val left right

theorem cacheBytesBody_proven : CacheBytesBody := by
  have wrapIdentity (n : JInt .i64) :
      JInt.wrap .i64 ((JInt.wrap .i64 0).val + n.val) = n := by
    apply Subtype.ext
    change wrapInt .i64 (0 + n.val) = n.val
    simpa only [Int.zero_add] using wrapInt_of_inRange .i64 n.val n.property
  intro file size jl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro error companion failure
    simp [ _precompile_cache_bytes, _precompile_cache_bytes_selected, nativeAddWrapped, failure, pure, bind, tryCatch, tryCatchThe]
  · intro error companion present failure
    simp [ _precompile_cache_bytes, _precompile_cache_bytes_selected, nativeAddWrapped, present, failure, pure, bind, tryCatch, tryCatchThe]
  · intro n present sized
    simp [ _precompile_cache_bytes, _precompile_cache_bytes_selected, nativeAddWrapped, present, sized, pure, bind, tryCatch, tryCatchThe, wrapIdentity]
  · intro absent
    simp [ _precompile_cache_bytes, _precompile_cache_bytes_selected, nativeAddWrapped, absent, pure, bind, tryCatch, tryCatchThe]
  · intro so n m present sized presentSo sizedSo
    simp [ _precompile_cache_bytes, _precompile_cache_bytes_selected, nativeAddWrapped, present, sized, presentSo, sizedSo,
      pure, bind, tryCatch, tryCatchThe, wrapIdentity]
  · intro so m absent presentSo sizedSo
    simp [ _precompile_cache_bytes, _precompile_cache_bytes_selected, nativeAddWrapped, absent, presentSo, sizedSo,
      pure, bind, tryCatch, tryCatchThe, wrapIdentity]
  · intro so n present sized absentSo
    simp [ _precompile_cache_bytes, _precompile_cache_bytes_selected, nativeAddWrapped, present, sized, absentSo,
      pure, bind, tryCatch, tryCatchThe, wrapIdentity]
  · intro so absent absentSo
    simp [ _precompile_cache_bytes, _precompile_cache_bytes_selected, nativeAddWrapped, absent, absentSo, pure, bind, tryCatch, tryCatchThe]
  · intro so n error present sized failure
    have total := wrapIdentity n
    rcases failure with query | ⟨query, sizedSo⟩ <;>
      simp_all [ _precompile_cache_bytes, _precompile_cache_bytes_selected, nativeAddWrapped, pure, bind, tryCatch, tryCatchThe, wrapIdentity]
  · intro so error absent failure
    rcases failure with query | ⟨query, sizedSo⟩ <;>
      simp_all [ _precompile_cache_bytes, _precompile_cache_bytes_selected, nativeAddWrapped, pure, bind, tryCatch, tryCatchThe]

/-- The progress boundary helpers emit the specified terminal-control bytes. -/
def ProgressBoundaryBodies : Prop :=
  ∀ (Io : Type) (io : Io) (progress : MiniProgressBar) (initial : Bytes),
    (start_progress (m := StateM Bytes) (fun _ bytes => modify (· ++ bytes)) io progress).run initial =
      ((), initial ++ lit "\x1b[?25l") ∧
    (end_progress (m := StateM Bytes) (fun _ bytes => modify (· ++ bytes)) io progress).run initial =
      ((), initial ++ lit "\x1b[?25h\x1b[2K") ∧
    (print_progress_bottom (m := StateM Bytes) (fun _ bytes => modify (· ++ bytes)) io).run initial =
      ((), initial ++ lit "\x1b[S\x1b[1A\x1b[2K\x1b[1G")

private theorem byteListLoop (bytes : ByteArray) (index : Nat) (acc : List UInt8) :
    ByteArray.toList.loop bytes index acc = acc.reverse ++ bytes.data.toList.drop index := by
  fun_induction ByteArray.toList.loop bytes index acc with
  | case1 i r inside ih =>
    rw [ih, List.reverse_cons, List.append_assoc]
    have listInside : i < bytes.data.toList.length := by simpa using inside
    rw [List.drop_eq_getElem_cons listInside]
    simp only [List.singleton_append]
    congr 2
    simp [ByteArray.get!, inside]
  | case2 i r outside =>
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt outside), List.append_nil]

private theorem byteListData (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  unfold ByteArray.toList
  rw [byteListLoop]
  rfl

private theorem litAppend (left right : String) : lit left ++ lit right = lit (left ++ right) := by
  simp only [lit, String.toUTF8_eq_toByteArray, String.toByteArray_append,
    byteListData, ByteArray.toList_data_append]

theorem progressBoundaryBodies_proven : ProgressBoundaryBodies := by
  intro Io io progress initial
  refine ⟨rfl, ?_, ?_⟩
  · change ((), initial ++ (ansi_enablecursor ++ ansi_clearline)) = _
    have bytes : ansi_enablecursor ++ ansi_clearline = lit "\x1b[?25h\x1b[2K" := by
      unfold ansi_enablecursor ansi_clearline
      rw [litAppend]
      congr 1
    rw [bytes]
  have one : (JInt.wrap .i64 1).val = 1 := by
    change wrapInt .i64 1 = 1
    exact wrapInt_of_inRange .i64 1 (by
      change -9223372036854775808 ≤ (1 : Int) ∧ (1 : Int) ≤ 9223372036854775807
      omega)
  unfold print_progress_bottom ansi_moveup
  simp only [one]
  change ((), initial ++ (lit "\x1b[S" ++
    (lit "\x1b[" ++ lit (toString (1 : Int)) ++ lit "A") ++
      ansi_clearline ++ ansi_movecol1)) = _
  simp only [ansi_clearline, ansi_movecol1, litAppend]
  congr 2


def entriesMore : List Entry := [
  { id := "runtimecov-precomp-cache-bytes", juliaFile := "base/precompilation.jl",
    juliaFns := ["_precompile_cache_bytes"],
    statement := "Cache byte counting adds existing cache-file sizes with native Int arithmetic and preserves totals accumulated before a caught filesystem error.",
    source := "base/precompilation.jl:444-457 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``CacheBytesBody, thm := some ``cacheBytesBody_proven,
    notes := "The legacy Nat accumulator is replaced by the installed source method and native wrapping Int arithmetic. Both isfile and filesize exceptions are covered." },
  { id := "runtimecov-precomp-progress-boundaries", juliaFile := "base/precompilation.jl",
    juliaFns := ["start_progress", "end_progress", "print_progress_bottom"],
    statement := "Progress start, end and bottom helpers emit their fixed ANSI control sequences.",
    source := "base/precompilation.jl:486,538-540 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``ProgressBoundaryBodies, thm := some ``progressBoundaryBodies_proven }
]

end JuliaLean.Proofs.base.precompilation
