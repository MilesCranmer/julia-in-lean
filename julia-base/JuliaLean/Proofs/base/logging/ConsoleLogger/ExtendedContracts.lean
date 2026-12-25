import JuliaLean.base.logging.ConsoleLogger
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Logging.ConsoleExtendedContracts

open JuliaLean JuliaLean.Reasonable JuliaLean.Registry
open JuliaLean.base.logging.ConsoleLogger
open JuliaLean.base.logging.logging (debugLevel infoLevel warnLevel errorLevel)
open JuliaLean.base.show (JIO IOPrims AnyOps ShowError)

private abbrev LoggerLevel := JuliaLean.base.logging.logging.LogLevel

private inductive Event where
  | newLock | newDict | lock | unlock | lookup (id : Nat) (fallback : I)
  | update (id : Nat) (remaining : I)
  | string | plain (s : String) | scrub | exception (e : String) (backtrace : Bool)
  | metadataCall | written (stream : Nat) (bytes : List UInt8)

private abbrev M := EStateM ShowError (List Event)
private def note (event : Event) : M Unit := modify (· ++ [event])
private def locks : LockOps M Unit := ⟨note .newLock, fun _ => note .lock, fun _ => note .unlock⟩
private def limits (remaining : Option I) : LimitOps M Unit Nat where
  newDict := note .newDict
  get := fun _ id fallback => do note (.lookup id fallback); pure (remaining.getD fallback)
  getInsert := fun _ id fallback => do note (.lookup id fallback); pure (remaining.getD fallback)
  set := fun _ id value => note (.update id value)

private abbrev Logger := ConsoleLogger Nat Unit Unit String
private def mkLogger (stream : Nat) (formatter : String) (level : LoggerLevel) (limited : Bool) (width : I) : Logger :=
  ⟨stream, (), level, formatter, limited, width, ()⟩

def NewStream : Prop := ∀ stream formatter level limited width,
  (newLogger locks (limits none) stream "default" formatter level limited width).run [] =
    .ok (mkLogger stream formatter level limited width) [.newLock, .newDict]
def NewStreamR : Prop := ∀ stream formatter level limited width, ReasonableJInt width →
  (newLogger locks (limits none) stream "default" formatter level limited width).run [] =
    .ok (mkLogger stream formatter level limited width) [.newLock, .newDict]
theorem newStream_proven : NewStream := fun _ _ _ _ _ => rfl
theorem newStream_weaken (h : NewStream) : NewStreamR := fun s m l b w _ => h s m l b w
theorem newStream_reasonable : NewStreamR := newStream_weaken newStream_proven

def NewDefault : Prop := ∀ closed level,
  (newLoggerDefault locks (limits none) closed "default" "default" level).run [] =
    .ok (mkLogger closed "default" level true (i 0)) [.newLock, .newDict]
def NewDefaultR : Prop := ∀ closed (level : LoggerLevel), ReasonableJInt level.level →
  (newLoggerDefault locks (limits none) closed "default" "default" level).run [] =
    .ok (mkLogger closed "default" level true (i 0)) [.newLock, .newDict]
theorem newDefault_proven : NewDefault := fun _ _ => rfl
theorem newDefault_weaken (h : NewDefault) : NewDefaultR := fun s l _ => h s l
theorem newDefault_reasonable : NewDefaultR := newDefault_weaken newDefault_proven

def ShouldLog : Prop := ∀ (logger : Logger) (id : Nat) (limit : I),
  (shouldlog locks (limits none) logger errorLevel () () id).run [] =
    .ok true [.lock, .lookup id (i 1), .unlock] ∧
  (shouldlog locks (limits (some limit)) logger debugLevel () () id).run [] =
    .ok (decide (0 < limit.val)) [.lock, .lookup id (i 1), .unlock]
def ShouldLogR : Prop := ∀ (logger : Logger) (id : Nat) (limit : I), ReasonableJInt limit →
  (shouldlog locks (limits none) logger errorLevel () () id).run [] =
    .ok true [.lock, .lookup id (i 1), .unlock] ∧
  (shouldlog locks (limits (some limit)) logger debugLevel () () id).run [] =
    .ok (decide (0 < limit.val)) [.lock, .lookup id (i 1), .unlock]
theorem shouldLog_proven : ShouldLog := fun _ _ _ => ⟨rfl, rfl⟩
theorem shouldLog_weaken (h : ShouldLog) : ShouldLogR := fun l n i _ => h l n i
theorem shouldLog_reasonable : ShouldLogR := shouldLog_weaken shouldLog_proven

def MinLevel : Prop := ∀ stream formatter level limited width,
  minEnabledLevel (mkLogger stream formatter level limited width) = level
def MinLevelR : Prop := ∀ stream formatter (level : LoggerLevel) limited width, ReasonableJInt level.level →
  minEnabledLevel (mkLogger stream formatter level limited width) = level
theorem minLevel_proven : MinLevel := fun _ _ _ _ _ => rfl
theorem minLevel_weaken (h : MinLevel) : MinLevelR := fun s m l b w _ => h s m l b w
theorem minLevel_reasonable : MinLevelR := minLevel_weaken minLevel_proven

private abbrev Stream := JIO Nat Unit
private def stream : Stream := .plain 0
private abbrev small (s : String) : Prop := ReasonableInt (s.utf8ByteSize : Int)

def ShowPlain : Prop := ∀ msg err,
  (showvalue (m := M) (fun _ s => do note (.plain s); throwThe ShowError err) stream msg).run [] =
    .error err [.plain msg]
def ShowPlainR : Prop := ∀ msg err, small msg →
  (showvalue (m := M) (fun _ s => do note (.plain s); throwThe ShowError err) stream msg).run [] =
    .error err [.plain msg]
theorem showPlain_proven : ShowPlain := fun _ _ => rfl
theorem showPlain_weaken (h : ShowPlain) : ShowPlainR := fun s e _ => h s e
theorem showPlain_reasonable : ShowPlainR := showPlain_weaken showPlain_proven

def ShowBacktrace : Prop := ∀ ex (original scrubbed : Option Nat),
  (showvalueExceptionBacktrace (m := M) (fun _ => do note .scrub; pure scrubbed)
    (fun (_ : Stream) e _ enabled => note (.exception e enabled)) stream (ex, original)).run [] =
      .ok () [.scrub, .exception ex scrubbed.isSome]
def ShowBacktraceR : Prop := ∀ ex (original scrubbed : Option Nat), small ex →
  (showvalueExceptionBacktrace (m := M) (fun _ => do note .scrub; pure scrubbed)
    (fun (_ : Stream) e _ enabled => note (.exception e enabled)) stream (ex, original)).run [] =
      .ok () [.scrub, .exception ex scrubbed.isSome]
theorem showBacktrace_proven : ShowBacktrace := fun _ _ _ => rfl
theorem showBacktrace_weaken (h : ShowBacktrace) : ShowBacktraceR := fun e a b _ => h e a b
theorem showBacktrace_reasonable : ShowBacktraceR := showBacktrace_weaken showBacktrace_proven

def ShowException : Prop := ∀ ex err,
  (showvalueException (m := M) (fun _ e => do note (.exception e false); throwThe ShowError err)
    stream ex).run [] = .error err [.exception ex false]
def ShowExceptionR : Prop := ∀ ex err, small ex →
  (showvalueException (m := M) (fun _ e => do note (.exception e false); throwThe ShowError err)
    stream ex).run [] = .error err [.exception ex false]
theorem showException_proven : ShowException := fun _ _ => rfl
theorem showException_weaken (h : ShowException) : ShowExceptionR := fun e r _ => h e r
theorem showException_reasonable : ShowExceptionR := showException_weaken showException_proven

private def format : FormatOps M String String String where
  debugColor := pure (.symbol "debug")
  infoColor := pure (.symbol "info")
  warnColor := pure (.symbol "warn")
  errorColor := pure (.symbol "error")
  levelString := fun _ => pure "Info"
  moduleString := fun s => do note .metadataCall; pure s
  fileString := fun s => do note .metadataCall; pure s
  contractuser := fun s => pure s
  lineString := pure
  intString := fun n => pure (toString n.val)

private def level (n : Int) : LoggerLevel := ⟨JInt.wrap .i32 n⟩
def ColorThresholds : Prop :=
  (defaultLogcolor format (level (-1))).run [] = .ok (.symbol "debug") [] ∧
  (defaultLogcolor format infoLevel).run [] = .ok (.symbol "info") [] ∧
  (defaultLogcolor format (level 999)).run [] = .ok (.symbol "info") [] ∧
  (defaultLogcolor format warnLevel).run [] = .ok (.symbol "warn") [] ∧
  (defaultLogcolor format (level 1999)).run [] = .ok (.symbol "warn") [] ∧
  (defaultLogcolor format errorLevel).run [] = .ok (.symbol "error") []
abbrev ColorThresholdsR : Prop := ColorThresholds
theorem colorThresholds_proven : ColorThresholds := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem colorThresholds_weaken (h : ColorThresholds) : ColorThresholdsR := h
theorem colorThresholds_reasonable : ColorThresholdsR := colorThresholds_weaken colorThresholds_proven

private def metadata (m f : String) : Prop :=
  (defaultMetafmt format infoLevel (some m) () () (some f) (some (.other "unused"))).run [] =
    .ok (.symbol "info", "Info:", "") []

private def warningRange : Prop :=
  (defaultMetafmt format warnLevel (some "Main") () () (some "file.jl") (some (.range (i 4) (i 9)))).run [] =
    .ok (.symbol "warn", "Warning:", "@ Main file.jl:4-9") [.metadataCall, .metadataCall]

def Metadata : Prop := warningRange ∧ ∀ m f, metadata m f
def MetadataR : Prop := warningRange ∧ ∀ m f, small m → small f → metadata m f
theorem metadata_proven : Metadata := ⟨rfl, fun _ _ => rfl⟩
theorem metadata_weaken (h : Metadata) : MetadataR := ⟨h.1, fun m f _ _ => h.2 m f⟩
theorem metadata_reasonable : MetadataR := metadata_weaken metadata_proven

/-- SGR escapes suppress intermediate characters; a trailing incomplete escape is ignored. -/
def EscapeLength : Prop :=
  termlength id ['a', '\x1b', '[', '3', '1', 'm', 'β', '\x1b', '[', '0', 'm', 'c', '\x1b', '['] = i 3 ∧
  termlength id ['\x1b', 'm', 'm'] = i 1
abbrev EscapeLengthR : Prop := EscapeLength
theorem escapeLength_proven : EscapeLength := ⟨rfl, rfl⟩
theorem escapeLength_weaken (h : EscapeLength) : EscapeLengthR := h
theorem escapeLength_reasonable : EscapeLengthR := escapeLength_weaken escapeLength_proven

private def textOps : TextOps M String Unit String where
  string := fun msg => do note .string; pure msg
  isannotated := fun _ => false
  annotations := fun _ => []
  plain := pure
  annotated := fun s _ => pure s
  fromString := id
  chomp := id
  splitLines := (·.splitOn "\n")
  chars := String.toList

private def output : OutputOps M Nat Unit String (Option I) where
  newBuffer := pure 2
  closedStream := 0
  stderr := pure 1
  isopen := fun s => pure (s != 0)
  displaysize_ := fun _ => pure (i 24, i 80)
  takeString := fun _ => pure ""
  takeBytes := fun _ => pure []
  printText := fun _ _ => pure ()
  printstyled := fun _ _ _ _ => pure ()
  textwidth := fun s => pure (i s.length)
  ofDims := fun _ => ()
  nothingValue := none
  builtinInteger := Option.map Except.ok
  showvalue := fun _ _ => pure ()

private def io : IOPrims M Nat Unit where
  write := fun s b => note (.written s b)
  lock := fun _ => pure ()
  unlock := fun _ => pure ()
  get := fun _ _ => none
  displaysize := output.displaysize_

private def anyOps : AnyOps Unit Unit := ⟨fun _ => (), fun _ => none, id, fun _ => none,
  fun _ => none, fun _ _ => true⟩

private def handle (formatError : ShowError) (remaining : I) (msg : String) (id : Nat) : M Unit :=
  let formatter : MetaFormatter M Unit Unit Nat Unit Unit :=
    fun _ _ _ _ _ _ => do note .metadataCall; throwThe ShowError formatError
  handleMessage io anyOps locks (limits (some remaining)) textOps output
    ⟨0, (), infoLevel, formatter, true, i 0, ()⟩ infoLevel msg none () id none none [("maxlog", some (i 3))]

private def handleLimit (msg : String) (id : Nat) (err : ShowError) : Prop :=
  (handle err (i 0) msg id).run [] = .ok () [.lock, .lookup id (i 3), .unlock] ∧
  (handle err (i 1) msg id).run [] =
    .error err [.lock, .lookup id (i 3), .update id (i 0), .unlock, .string, .metadataCall]

def HandleLimit : Prop := ∀ msg id err, handleLimit msg id err
def HandleLimitR : Prop := ∀ msg id err, small msg → handleLimit msg id err
theorem handleLimit_proven : HandleLimit := fun _ _ _ => ⟨rfl, rfl⟩
theorem handleLimit_weaken (h : HandleLimit) : HandleLimitR := fun m n e _ => h m n e
theorem handleLimit_reasonable : HandleLimitR := handleLimit_weaken handleLimit_proven

private def proven (id fn lines statement : String) (p t r w rt : Lean.Name) : Entry :=
  { id := "consolelogger-extended-" ++ id, juliaFile := "base/logging/ConsoleLogger.jl", juliaFns := [fn],
    statement, source := "base/logging/ConsoleLogger.jl:" ++ lines, status := .proven, prop := p,
    thm := some t, rprop := some r, rweaken := some w, rstatus := .proven, rthm := some rt }

def entries : List Entry := [
  proven "stream" "ConsoleLogger(::IO, ...)" "37-42" "The explicit stream and options survive lock and dictionary allocation, in that order."
    ``NewStream ``newStream_proven ``NewStreamR ``newStream_weaken ``newStream_reasonable,
  proven "default" "ConsoleLogger(min_level)" "43-48" "The streamless constructor stores the closed stream with default limiting and justification."
    ``NewDefault ``newDefault_proven ``NewDefaultR ``newDefault_weaken ``newDefault_reasonable,
  proven "shouldlog" "shouldlog(::ConsoleLogger, ...)" "51-52" "A missing limit admits the event; a stored limit is compared with zero under the lock."
    ``ShouldLog ``shouldLog_proven ``ShouldLogR ``shouldLog_weaken ``shouldLog_reasonable,
  proven "min-level" "min_enabled_level(::ConsoleLogger)" "54" "The configured minimum is retrieved regardless of stream and formatting options."
    ``MinLevel ``minLevel_proven ``MinLevelR ``minLevel_weaken ``minLevel_reasonable,
  proven "show-plain" "showvalue(io, msg)" "57" "The plain MIME display receives the message and propagates its exception after any output."
    ``ShowPlain ``showPlain_proven ``ShowPlainR ``showPlain_weaken ``showPlain_reasonable,
  proven "show-backtrace" "showvalue(io, ::Tuple{Exception,Any})" "58-62" "Scrubbing precedes exception display and the scrubbed backtrace controls the display flag."
    ``ShowBacktrace ``showBacktrace_proven ``ShowBacktraceR ``showBacktrace_weaken ``showBacktrace_reasonable,
  proven "show-exception" "showvalue(io, ::Exception)" "63" "Direct exception display propagates a renderer failure after its partial effects."
    ``ShowException ``showException_proven ``ShowExceptionR ``showException_weaken ``showException_reasonable,
  proven "color" "default_logcolor(::LogLevel)" "65-70" "A level on a color threshold selects the new color, and the level below selects the previous one."
    ``ColorThresholds ``colorThresholds_proven ``ColorThresholdsR ``colorThresholds_weaken ``colorThresholds_reasonable,
  proven "metadata" "default_metafmt(::LogLevel, ...)" "72-88" "Info bypasses the location renderers; Warn names itself Warning and prints both range endpoints."
    ``Metadata ``metadata_proven ``MetadataR ``metadata_weaken ``metadata_reasonable,
  proven "termlength" "termlength(str)" "92-109" "ANSI color codes and an incomplete trailing escape are skipped, while ordinary characters count once."
    ``EscapeLength ``escapeLength_proven ``EscapeLengthR ``escapeLength_weaken ``escapeLength_reasonable,
  proven "maxlog" "handle_message(::ConsoleLogger, ...)" "111-199" "An exhausted limit skips formatting; a final remaining event consumes the limit before a formatter failure."
    ``HandleLimit ``handleLimit_proven ``HandleLimitR ``handleLimit_weaken ``handleLimit_reasonable]

end JuliaLean.Logging.ConsoleExtendedContracts
