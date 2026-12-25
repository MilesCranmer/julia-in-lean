import JuliaLean.Proofs.base.loading.Observation
import JuliaLean.Proofs.base.int

namespace JuliaLean.Proofs.base.loading.Models2Group4

open JuliaLean JuliaLean.base.loading JuliaLean.base.loading.Models2Group4

/-- Result kinds separate unfixed Julia values, both ABI observations,
the native Ref{String} foreign result, and the arbitrary constructor result.
These are protected observation metadata, not runtime Julia dispatch tags.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
inductive ImageParseKind where
  | value
  | pointer
  | int32
  | nativeString
  | result

/-- The already installed runtime assertion carrier keeps both valid
native values and every wrong-type result observable.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def ImageParseResponse (V R : Type) : ImageParseKind → Type
  | .value => V
  | .pointer =>
      JuliaLean.base.abstractarray.Models1Group1.TypeAssertion ImageBytePointer V
  | .int32 =>
      JuliaLean.base.abstractarray.Models1Group1.TypeAssertion (JInt .i32) V
  | .nativeString => JuliaLean.Strings.JStr
  | .result => R

/-- Requests retain exact source arguments and group both GC owners
with each operation performed in the foreign-call preservation region. The
native read type and conversion target are fixed by the constructor name.
No request stands for the parse body or an entire conversion helper.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
inductive ImageParseRequest (IO V : Type) : ImageParseKind → Type where
  | readInt32 (io : IO) : ImageParseRequest IO V .value
  | multiply (factor : JInt .i64) (nwords : V) : ImageParseRequest IO V .value
  | readCount (io : IO) (count : V) : ImageParseRequest IO V .value
  | constructString (value : V) : ImageParseRequest IO V .value
  | cconvertPointer (value : V) : ImageParseRequest IO V .value
  | cconvertInt32 (value : V) : ImageParseRequest IO V .value
  | unsafeConvertPointer (owners : ImageCallOwners V) (owner : V) :
      ImageParseRequest IO V .pointer
  | unsafeConvertInt32 (owners : ImageCallOwners V) (owner : V) :
      ImageParseRequest IO V .int32
  | featureBitsToString (owners : ImageCallOwners V) (pointer : ImageBytePointer)
      (nwords : JInt .i32) : ImageParseRequest IO V .nativeString
  | constructImageTarget (name flags base extFeatures : V)
      (featuresEnabled featuresDisabled : JuliaLean.Strings.JStr) :
      ImageParseRequest IO V .result

/-- Every completed selected or foreign call records its typed result
or exact exception and its before/after worlds. The protected log is outside
the world supplied to arbitrary dispatch implementations.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
structure ImageParseEvent (E W IO V R : Type) where
  kind : ImageParseKind
  request : ImageParseRequest IO V kind
  before : W
  outcome : Except (ImageParseException E) (ImageParseResponse V R kind)
  after : W

/-- Instrument each leaf independently, preserving native typed C
arguments, the two owner values, every custom result and every exception.
No assertion or source control flow is hidden in the instrumentation.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def traceParseImage {E W IO V R : Type}
    (ops : ParseImageTargetOps
      (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R) :
    ParseImageTargetOps
      (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E)
        (W × List (ImageParseEvent E W IO V R))) IO V R where
  readInt32 := fun io =>
    recordPackageStep
      (fun before outcome after => ⟨.value, .readInt32 io, before, outcome, after⟩)
      (ops.readInt32 io)
  multiply := fun factor nwords =>
    recordPackageStep
      (fun before outcome after => ⟨.value, .multiply factor nwords, before, outcome, after⟩)
      (ops.multiply factor nwords)
  readCount := fun io count =>
    recordPackageStep
      (fun before outcome after => ⟨.value, .readCount io count, before, outcome, after⟩)
      (ops.readCount io count)
  constructString := fun value =>
    recordPackageStep
      (fun before outcome after => ⟨.value, .constructString value, before, outcome, after⟩)
      (ops.constructString value)
  cconvertPointer := fun value =>
    recordPackageStep
      (fun before outcome after => ⟨.value, .cconvertPointer value, before, outcome, after⟩)
      (ops.cconvertPointer value)
  cconvertInt32 := fun value =>
    recordPackageStep
      (fun before outcome after => ⟨.value, .cconvertInt32 value, before, outcome, after⟩)
      (ops.cconvertInt32 value)
  unsafeConvertPointer := fun owners owner =>
    recordPackageStep
      (fun before outcome after =>
        ⟨.pointer, .unsafeConvertPointer owners owner, before, outcome, after⟩)
      (ops.unsafeConvertPointer owners owner)
  unsafeConvertInt32 := fun owners owner =>
    recordPackageStep
      (fun before outcome after =>
        ⟨.int32, .unsafeConvertInt32 owners owner, before, outcome, after⟩)
      (ops.unsafeConvertInt32 owners owner)
  featureBitsToString := fun owners pointer nwords =>
    recordPackageStep
      (fun before outcome after =>
        ⟨.nativeString, .featureBitsToString owners pointer nwords, before, outcome, after⟩)
      (ops.featureBitsToString owners pointer nwords)
  constructImageTarget := fun name flags base extFeatures featuresEnabled featuresDisabled =>
    recordPackageStep
      (fun before outcome after =>
        ⟨.result, .constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled,
          before, outcome, after⟩)
      (ops.constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled)

/-- Read a successful unfixed value from a protected earlier event.
There is no default value for an absent, failing or differently typed event.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def imageParseValueAt {E W IO V R : Type}
    (events : List (ImageParseEvent E W IO V R)) (index : Nat) : Option V :=
  match events[index]? with
  | some ⟨.value, _, _, .ok value, _⟩ => some value
  | _ => none

/-- Read an accepted native pointer from a protected earlier unsafe
conversion. A rejected ABI tag is never coerced to an address.
Julia source: base/loading.jl:2166-2167. -/
-- Source: base/loading.jl:2166-2167 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
-- /Source
def imageParsePointerAt {E W IO V R : Type}
    (events : List (ImageParseEvent E W IO V R)) (index : Nat) : Option ImageBytePointer :=
  match events[index]? with
  | some ⟨.pointer, _, _, .ok (.accepted value), _⟩ => some value
  | _ => none

/-- Read an accepted native Int32 from a protected earlier unsafe
conversion, without conversion or a fabricated fallback.
Julia source: base/loading.jl:2166-2167. -/
-- Source: base/loading.jl:2166-2167 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
-- /Source
def imageParseInt32At {E W IO V R : Type}
    (events : List (ImageParseEvent E W IO V R)) (index : Nat) : Option (JInt .i32) :=
  match events[index]? with
  | some ⟨.int32, _, _, .ok (.accepted value), _⟩ => some value
  | _ => none

/-- Read the native String returned by one completed C call. Its
identity in the installed JStr representation is forwarded to the constructor.
Julia source: base/loading.jl:2166-2169. -/
-- Source: base/loading.jl:2166-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def imageParseStringAt {E W IO V R : Type}
    (events : List (ImageParseEvent E W IO V R)) (index : Nat) :
    Option JuliaLean.Strings.JStr :=
  match events[index]? with
  | some ⟨.nativeString, _, _, .ok value, _⟩ => some value
  | _ => none

/-- Independent causal argument constraints for the 24 observable
calls. Slot numbers count only selected calls and the actual C primitive,
not pure ABI assertions. Every reference is strictly to an earlier slot.
This is a predicate on recorded requests, not an executable expected-result
model: the factor is specified by its mathematical value 8, and all other
arguments must be the exact recorded earlier values. In particular the two
multiplications and both independent nwords conversions are required.
The two owner values must accompany both unsafe conversions and the C call.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def ImageParseRequestAllowed {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R)) (slot : Nat)
    {kind : ImageParseKind} (request : ImageParseRequest IO V kind) : Prop :=
  match request with
  | .readInt32 actualIO =>
      actualIO = io ∧ (slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 7 ∨ slot = 10)
  | .multiply factor nwords =>
      (slot = 3 ∨ slot = 5) ∧ factor.val = 8 ∧ imageParseValueAt events 2 = some nwords
  | .readCount actualIO count =>
      actualIO = io ∧
      ((slot = 4 ∧ imageParseValueAt events 3 = some count) ∨
       (slot = 6 ∧ imageParseValueAt events 5 = some count) ∨
       (slot = 8 ∧ imageParseValueAt events 7 = some count) ∨
       (slot = 11 ∧ imageParseValueAt events 10 = some count))
  | .constructString value =>
      (slot = 9 ∧ imageParseValueAt events 8 = some value) ∨
      (slot = 12 ∧ imageParseValueAt events 11 = some value)
  | .cconvertPointer value =>
      (slot = 13 ∧ imageParseValueAt events 4 = some value) ∨
      (slot = 18 ∧ imageParseValueAt events 6 = some value)
  | .cconvertInt32 value =>
      (slot = 14 ∨ slot = 19) ∧ imageParseValueAt events 2 = some value
  | .unsafeConvertPointer owners owner =>
      owner = owners.pointerOwner ∧
      ((slot = 15 ∧ imageParseValueAt events 13 = some owners.pointerOwner ∧
          imageParseValueAt events 14 = some owners.countOwner) ∨
       (slot = 20 ∧ imageParseValueAt events 18 = some owners.pointerOwner ∧
          imageParseValueAt events 19 = some owners.countOwner))
  | .unsafeConvertInt32 owners owner =>
      owner = owners.countOwner ∧
      ((slot = 16 ∧ imageParseValueAt events 13 = some owners.pointerOwner ∧
          imageParseValueAt events 14 = some owners.countOwner) ∨
       (slot = 21 ∧ imageParseValueAt events 18 = some owners.pointerOwner ∧
          imageParseValueAt events 19 = some owners.countOwner))
  | .featureBitsToString owners pointer nwords =>
      (slot = 17 ∧ imageParseValueAt events 13 = some owners.pointerOwner ∧
        imageParseValueAt events 14 = some owners.countOwner ∧
        imageParsePointerAt events 15 = some pointer ∧ imageParseInt32At events 16 = some nwords) ∨
      (slot = 22 ∧ imageParseValueAt events 18 = some owners.pointerOwner ∧
        imageParseValueAt events 19 = some owners.countOwner ∧
        imageParsePointerAt events 20 = some pointer ∧ imageParseInt32At events 21 = some nwords)
  | .constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      slot = 23 ∧ imageParseValueAt events 9 = some name ∧
      imageParseValueAt events 0 = some flags ∧ imageParseValueAt events 1 = some base ∧
      imageParseValueAt events 12 = some extFeatures ∧
      imageParseStringAt events 17 = some featuresEnabled ∧
      imageParseStringAt events 22 = some featuresDisabled

/-- A completed operation permits a later call only after success and,
for an unsafe conversion, an accepted native ABI result. A wrong-type return
therefore stops the trace before the next unsafe conversion or C call.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def ImageParseContinues {E W IO V R : Type} (event : ImageParseEvent E W IO V R) : Prop :=
  match event with
  | ⟨.value, _, _, .ok _, _⟩ => True
  | ⟨.pointer, _, _, .ok (.accepted _), _⟩ => True
  | ⟨.int32, _, _, .ok (.accepted _), _⟩ => True
  | ⟨.nativeString, _, _, .ok _, _⟩ => True
  | ⟨.result, _, _, .ok _, _⟩ => True
  | _ => False

/-- Continuous worlds make mutations before both selected-call errors
and generated ABI TypeErrors observable. Empty prefixes preserve their
initial world. This relation contains no Julia operation.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
inductive ImageParseWorldChain {E W IO V R : Type} :
    W → W → List (ImageParseEvent E W IO V R) → Prop where
  | empty (world : W) :
      ImageParseWorldChain (E := E) (IO := IO) (V := V) (R := R) world world []
  | step (event : ImageParseEvent E W IO V R) (finalWorld : W)
      (events : List (ImageParseEvent E W IO V R))
      (following : ImageParseWorldChain event.after finalWorld events) :
      ImageParseWorldChain event.before finalWorld (event :: events)

/-- Every observed call must satisfy the source's independent causal
slot constraints. In particular no extra call can appear after slot 23.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def ImageParseCallOrder {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R)) : Prop :=
  ∀ slot event, events[slot]? = some event →
    ImageParseRequestAllowed io events slot event.request

/-- The only terminal outcomes are an unchanged selected-call error,
a generated TypeError immediately after a rejected ABI result, or the
unchanged arbitrary final constructor value. All other successful calls
require continuation. The final world is checked separately by WorldChain.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def ImageParseLastResult {E W IO V R : Type}
    (last : ImageParseEvent E W IO V R) (result : Except (ImageParseException E) R) : Prop :=
  let success : (kind : ImageParseKind) → ImageParseResponse V R kind → Prop :=
    fun kind => match kind with
    | .pointer => fun value => match value with
      | .rejected _ => result = .error .typeError
      | .accepted _ => False
    | .int32 => fun value => match value with
      | .rejected _ => result = .error .typeError
      | .accepted _ => False
    | .result => fun value => result = .ok value
    | .value => fun _ => False
    | .nativeString => fun _ => False
  match last.outcome with
  | .error error => result = .error error
  | .ok value => success last.kind value

/-- A terminal execution has a nonempty source-ordered trace, a
successful accepted prefix, and one legal terminal observation. This
independent relation detects early returns, delayed type assertions, calls
after failure, incorrect argument forwarding, owner loss and changed worlds.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def ImageParseTerminal {E W IO V R : Type} (io : IO)
    (world : W) (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R)) : Prop :=
  events.length ≤ 24 ∧ ImageParseCallOrder io events ∧
  ImageParseWorldChain world finalWorld events ∧
  ∃ («prefix» : List (ImageParseEvent E W IO V R)) (last : ImageParseEvent E W IO V R),
    events = «prefix» ++ [last] ∧
    (∀ event, event ∈ «prefix» → ImageParseContinues event) ∧
    ImageParseLastResult last result

/-- Interpret a single independently recorded request to formulate
reachability. No whole source method or conversion helper is interpreted here.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def imageParseRequestAction {E W IO V R : Type}
    (ops : ParseImageTargetOps
      (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    {kind : ImageParseKind} (request : ImageParseRequest IO V kind) :
    ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W
      (ImageParseResponse V R kind) :=
  match request with
  | .readInt32 io => ops.readInt32 io
  | .multiply factor nwords => ops.multiply factor nwords
  | .readCount io count => ops.readCount io count
  | .constructString value => ops.constructString value
  | .cconvertPointer value => ops.cconvertPointer value
  | .cconvertInt32 value => ops.cconvertInt32 value
  | .unsafeConvertPointer owners owner => ops.unsafeConvertPointer owners owner
  | .unsafeConvertInt32 owners owner => ops.unsafeConvertInt32 owners owner
  | .featureBitsToString owners pointer nwords => ops.featureBitsToString owners pointer nwords
  | .constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      ops.constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled

/-- A reachability witness contains actual successful observations of
arbitrary selected callees, not assumed correctness laws. Every earlier ABI
assertion must have accepted. This prevents a divergent later call from being
claimed reachable after a selected failure or wrong-type unsafe return.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def ImageParseReachedPrefix {E W IO V R : Type}
    (ops : ParseImageTargetOps
      (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world middle : W) (events : List (ImageParseEvent E W IO V R)) : Prop :=
  events.length < 24 ∧ ImageParseCallOrder io events ∧
  ImageParseWorldChain world middle events ∧
  ∀ event, event ∈ events →
    ImageParseContinues event ∧
    observe (imageParseRequestAction ops event.request) event.before =
      some (event.outcome, event.after)

/-- Nontermination has a reached-callee origin after a successful
prefix. The existential witness describes actual observations, includes the
foreign-call owner scope, and imposes no correctness premise on any callee.
Julia source: base/loading.jl:2156-2169. -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def ImageParseDivergence {E W IO V R : Type}
    (ops : ParseImageTargetOps
      (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W) : Prop :=
  ∃ («prefix» : List (ImageParseEvent E W IO V R)) (middle : W)
      (kind : ImageParseKind) (request : ImageParseRequest IO V kind),
    ImageParseReachedPrefix ops io world middle «prefix» ∧
    ImageParseRequestAllowed io «prefix» «prefix».length request ∧
    observe (imageParseRequestAction ops request) middle = none

/-- Full-domain causal protocol for parse_image_target. The quantified
IO/read/arithmetic/String/conversion/constructor dispatch is unrestricted.
The protected log checks all 24 reached operation slots, both multiplications
with native 8 and original nwords, both String calls, all cconvert/unsafe
conversion ordering, the exact owner pairs and typed C arguments, and final
six-argument forwarding. The native assertions stop on their first wrong
result with TypeError and the already-mutated world. Other failures and the
arbitrary constructor result pass through unchanged. Divergence is equivalent
to a reached divergent selected or foreign operation.

This registration covers imageFeatureBitsToString, assertImageABI and the
exception adapter through every reached conversion branch, without a callee
correctness law or a fixed native read-result restriction.
Julia source: base/loading.jl:2156-2169.
Julia documentation: doc/src/manual/calling-c-and-fortran-code.md:246-276,710-727;
doc/src/devdocs/ast.md:497-506,530-564; doc/src/manual/functions.md (return values). -/
-- Source: base/loading.jl:2156-2169 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function parse_image_target(io::IO)
--     flags = read(io, Int32)
--     base = read(io, Int32)
--     nwords = read(io, Int32)  # number of uint64_t feature words
--     feature_en_raw = read(io, 8*nwords)
--     feature_dis_raw = read(io, 8*nwords)
--     name_len = read(io, Int32)
--     name = String(read(io, name_len))
--     ext_features_len = read(io, Int32)
--     ext_features = String(read(io, ext_features_len))
--     features_en = @ccall jl_feature_bits_to_string(feature_en_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     features_dis = @ccall jl_feature_bits_to_string(feature_dis_raw::Ptr{UInt8}, nwords::Int32)::Ref{String}
--     ImageTarget(name, flags, base, ext_features, features_en, features_dis)
-- end
-- /Source
def ParseImageTargetCorrect : Prop :=
  ∀ (E W IO V R : Type)
      (ops : ParseImageTargetOps
        (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
      (io : IO) (world : W),
    (observe (parseImageTarget (E := E) ops io) world =
      (observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, [])).map
        (fun observation => (observation.1, observation.2.1))) ∧
    (∀ result finalWorld events,
      observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
        some (result, (finalWorld, events)) →
      ImageParseTerminal io world result finalWorld events) ∧
    (observe (parseImageTarget (E := E) ops io) world = none ↔
      ImageParseDivergence ops io world)

def ParseImageTargetCorrectReasonable : Prop := ParseImageTargetCorrect

theorem ParseImageTargetCorrectReasonable_weaken : ParseImageTargetCorrect → ParseImageTargetCorrectReasonable := by
  intro h
  apply h

private theorem observe_bind {E W α β : Type}
    (act : ObservationM E W α)
    (f : α → ObservationM E W β) (w : W) :
    observe (act >>= f) w =
      match observe act w with
      | none => none
      | some (.error e, w') => some (.error e, w')
      | some (.ok a, w') => observe (f a) w' := by
  unfold observe
  simp only [ExceptT.run, StateT.run, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, Option.bind]
  cases act w with
  | none => rfl
  | some p => rcases p with ⟨r, w'⟩; cases r <;> rfl

private theorem observe_recordPackageStep {E W α Event : Type}
    (ev : W → Except (JuliaLean.base.loading.Models2Group4.DispatchError E) α → W → Event)
    (act : ObservationM E W α) (w : W) (evs : List Event) :
    observe (recordPackageStep ev act) (w, evs) =
      match observe act w with
      | none => none
      | some (res, w') => some (res, (w', evs ++ [ev w res w'])) := by
  unfold recordPackageStep
  simp only [observe, ExceptT.run, ExceptT.mk, StateT.run, StateT.mk,
    Bind.bind, Option.bind, Pure.pure]
  cases act w <;> rfl

private theorem observe_pure {E W α : Type} (a : α) (w : W) :
    observe (pure a : ObservationM E W α) w = some (.ok a, w) := rfl

private theorem observe_throw {E W α : Type} (e : JuliaLean.base.loading.Models2Group4.DispatchError E) (w : W) :
    observe (throw e : ObservationM E W α) w = some (.error e, w) := rfl

private theorem imageChainStep {E W IO V R : Type} {before after : W}
    {event : ImageParseEvent E W IO V R} {rest : List (ImageParseEvent E W IO V R)}
    (h : before = event.before)
    (following : ImageParseWorldChain event.after after rest) :
    ImageParseWorldChain before after (event :: rest) := by
  rw [h]
  exact .step event after rest following

local macro "build_image_chain" : tactic =>
  `(tactic| repeat (first | exact ImageParseWorldChain.empty _ |
    apply imageChainStep <;> try rfl))

private theorem protocols_lit_eight : (JInt.lit .i64 8).val = 8 := by
  change wrapInt .i64 8 = 8
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ (8 : Int) ∧ (8 : Int) ≤ 9223372036854775807
  omega

private theorem protocols_parse_assert_accepted {E W Native Other : Type} (value : Native) :
    assertImageABI (E := E)
      (m := ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W)
      (Native := Native) (Other := Other) (.accepted value) = pure value := rfl

private theorem protocols_parse_assert_rejected {E W Native Other : Type} (value : Other) :
    assertImageABI (E := E)
      (m := ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W)
      (Native := Native) (Other := Other) (.rejected value) = throw (.typeError : ImageParseException E) := rfl

private theorem protocols_parse_chain_cons {E W IO V R : Type} {before after : W}
    {event : ImageParseEvent E W IO V R} {rest : List (ImageParseEvent E W IO V R)}
    (h : ImageParseWorldChain before after (event :: rest)) :
    before = event.before ∧ ImageParseWorldChain event.after after rest := by
  cases h with
  | step event after rest following => exact ⟨rfl, following⟩

private theorem protocols_parse_chain_nil {E W IO V R : Type} {before after : W}
    (h : ImageParseWorldChain (E := E) (IO := IO) (V := V) (R := R) before after []) :
    before = after := by
  cases h
  rfl

private theorem protocols_parse_event_0 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (event : ImageParseEvent E W IO V R)
    (allowed : ImageParseRequestAllowed io events 0 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .readInt32 io, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | multiply factor count =>
      simp [ImageParseRequestAllowed] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed] at allowed

private theorem protocols_parse_event_1 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (event : ImageParseEvent E W IO V R)
    (allowed : ImageParseRequestAllowed io events 1 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .readInt32 io, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | multiply factor count =>
      simp [ImageParseRequestAllowed] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed] at allowed

private theorem protocols_parse_event_2 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (event : ImageParseEvent E W IO V R)
    (allowed : ImageParseRequestAllowed io events 2 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .readInt32 io, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | multiply factor count =>
      simp [ImageParseRequestAllowed] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed] at allowed

private theorem protocols_parse_event_3 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v2 : V)
    (event : ImageParseEvent E W IO V R)
    (prior2 : imageParseValueAt events 2 = some v2)
    (allowed : ImageParseRequestAllowed io events 3 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .multiply (JInt.lit .i64 8) v2, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
      have factorEq : factor = JInt.lit .i64 8 :=
        Subtype.ext (allowed.1.trans protocols_lit_eight.symm)
      subst factor
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior2] at allowed

private theorem protocols_parse_event_4 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v3 : V)
    (event : ImageParseEvent E W IO V R)
    (prior3 : imageParseValueAt events 3 = some v3)
    (allowed : ImageParseRequestAllowed io events 4 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .readCount io v3, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior3] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior3] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior3] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | constructString value =>
      simp [ImageParseRequestAllowed, prior3] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior3] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior3] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior3] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior3] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior3] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior3] at allowed

private theorem protocols_parse_event_5 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v2 : V)
    (event : ImageParseEvent E W IO V R)
    (prior2 : imageParseValueAt events 2 = some v2)
    (allowed : ImageParseRequestAllowed io events 5 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .multiply (JInt.lit .i64 8) v2, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
      have factorEq : factor = JInt.lit .i64 8 :=
        Subtype.ext (allowed.1.trans protocols_lit_eight.symm)
      subst factor
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior2] at allowed

private theorem protocols_parse_event_6 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v5 : V)
    (event : ImageParseEvent E W IO V R)
    (prior5 : imageParseValueAt events 5 = some v5)
    (allowed : ImageParseRequestAllowed io events 6 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .readCount io v5, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior5] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior5] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior5] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | constructString value =>
      simp [ImageParseRequestAllowed, prior5] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior5] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior5] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior5] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior5] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior5] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior5] at allowed

private theorem protocols_parse_event_7 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (event : ImageParseEvent E W IO V R)
    (allowed : ImageParseRequestAllowed io events 7 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .readInt32 io, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | multiply factor count =>
      simp [ImageParseRequestAllowed] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed] at allowed

private theorem protocols_parse_event_8 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v7 : V)
    (event : ImageParseEvent E W IO V R)
    (prior7 : imageParseValueAt events 7 = some v7)
    (allowed : ImageParseRequestAllowed io events 8 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .readCount io v7, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior7] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior7] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior7] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | constructString value =>
      simp [ImageParseRequestAllowed, prior7] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior7] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior7] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior7] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior7] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior7] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior7] at allowed

private theorem protocols_parse_event_9 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v8 : V)
    (event : ImageParseEvent E W IO V R)
    (prior8 : imageParseValueAt events 8 = some v8)
    (allowed : ImageParseRequestAllowed io events 9 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .constructString v8, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior8] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior8] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior8] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior8] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior8] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior8] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior8] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior8] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior8] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior8] at allowed

private theorem protocols_parse_event_10 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (event : ImageParseEvent E W IO V R)
    (allowed : ImageParseRequestAllowed io events 10 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .readInt32 io, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | multiply factor count =>
      simp [ImageParseRequestAllowed] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed] at allowed

private theorem protocols_parse_event_11 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v10 : V)
    (event : ImageParseEvent E W IO V R)
    (prior10 : imageParseValueAt events 10 = some v10)
    (allowed : ImageParseRequestAllowed io events 11 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .readCount io v10, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior10] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior10] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior10] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | constructString value =>
      simp [ImageParseRequestAllowed, prior10] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior10] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior10] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior10] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior10] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior10] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior10] at allowed

private theorem protocols_parse_event_12 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v11 : V)
    (event : ImageParseEvent E W IO V R)
    (prior11 : imageParseValueAt events 11 = some v11)
    (allowed : ImageParseRequestAllowed io events 12 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .constructString v11, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior11] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior11] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior11] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior11] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior11] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior11] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior11] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior11] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior11] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior11] at allowed

private theorem protocols_parse_event_13 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v4 : V)
    (event : ImageParseEvent E W IO V R)
    (prior4 : imageParseValueAt events 4 = some v4)
    (allowed : ImageParseRequestAllowed io events 13 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .cconvertPointer v4, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior4] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior4] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior4] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior4] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior4] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior4] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior4] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior4] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior4] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior4] at allowed

private theorem protocols_parse_event_14 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v2 : V)
    (event : ImageParseEvent E W IO V R)
    (prior2 : imageParseValueAt events 2 = some v2)
    (allowed : ImageParseRequestAllowed io events 14 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .cconvertInt32 v2, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior2] at allowed

private theorem protocols_parse_event_15 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v13 : V)
    (v14 : V)
    (event : ImageParseEvent E W IO V R)
    (prior13 : imageParseValueAt events 13 = some v13)
    (prior14 : imageParseValueAt events 14 = some v14)
    (allowed : ImageParseRequestAllowed io events 15 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .pointer)),
      event = ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | unsafeConvertPointer owners owner =>
      cases owners with | mk pointerOwner countOwner =>
        simp [ImageParseRequestAllowed, prior13, prior14] at allowed
        refine ⟨before, after, outcome, ?_⟩
        simp_all
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed

private theorem protocols_parse_event_16 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v13 : V)
    (v14 : V)
    (event : ImageParseEvent E W IO V R)
    (prior13 : imageParseValueAt events 13 = some v13)
    (prior14 : imageParseValueAt events 14 = some v14)
    (allowed : ImageParseRequestAllowed io events 16 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .int32)),
      event = ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | unsafeConvertInt32 owners owner =>
      cases owners with | mk pointerOwner countOwner =>
        simp [ImageParseRequestAllowed, prior13, prior14] at allowed
        refine ⟨before, after, outcome, ?_⟩
        simp_all
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior13, prior14] at allowed

private theorem protocols_parse_event_17 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v13 : V)
    (v14 : V)
    (v15 : ImageBytePointer)
    (v16 : JInt .i32)
    (event : ImageParseEvent E W IO V R)
    (prior13 : imageParseValueAt events 13 = some v13)
    (prior14 : imageParseValueAt events 14 = some v14)
    (prior15 : imageParsePointerAt events 15 = some v15)
    (prior16 : imageParseInt32At events 16 = some v16)
    (allowed : ImageParseRequestAllowed io events 17 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .nativeString)),
      event = ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior13, prior14, prior15, prior16] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior13, prior14, prior15, prior16] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior13, prior14, prior15, prior16] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior13, prior14, prior15, prior16] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior13, prior14, prior15, prior16] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior13, prior14, prior15, prior16] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior13, prior14, prior15, prior16] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior13, prior14, prior15, prior16] at allowed
  | featureBitsToString owners pointer count =>
      cases owners with | mk pointerOwner countOwner =>
        simp [ImageParseRequestAllowed, prior13, prior14, prior15, prior16] at allowed
        refine ⟨before, after, outcome, ?_⟩
        simp_all
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior13, prior14, prior15, prior16] at allowed

private theorem protocols_parse_event_18 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v6 : V)
    (event : ImageParseEvent E W IO V R)
    (prior6 : imageParseValueAt events 6 = some v6)
    (allowed : ImageParseRequestAllowed io events 18 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .cconvertPointer v6, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior6] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior6] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior6] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior6] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior6] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior6] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior6] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior6] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior6] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior6] at allowed

private theorem protocols_parse_event_19 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v2 : V)
    (event : ImageParseEvent E W IO V R)
    (prior2 : imageParseValueAt events 2 = some v2)
    (allowed : ImageParseRequestAllowed io events 19 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .value)),
      event = ⟨.value, .cconvertInt32 v2, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior2] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior2] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior2] at allowed

private theorem protocols_parse_event_20 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v18 : V)
    (v19 : V)
    (event : ImageParseEvent E W IO V R)
    (prior18 : imageParseValueAt events 18 = some v18)
    (prior19 : imageParseValueAt events 19 = some v19)
    (allowed : ImageParseRequestAllowed io events 20 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .pointer)),
      event = ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | unsafeConvertPointer owners owner =>
      cases owners with | mk pointerOwner countOwner =>
        simp [ImageParseRequestAllowed, prior18, prior19] at allowed
        refine ⟨before, after, outcome, ?_⟩
        simp_all
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed

private theorem protocols_parse_event_21 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v18 : V)
    (v19 : V)
    (event : ImageParseEvent E W IO V R)
    (prior18 : imageParseValueAt events 18 = some v18)
    (prior19 : imageParseValueAt events 19 = some v19)
    (allowed : ImageParseRequestAllowed io events 21 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .int32)),
      event = ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | unsafeConvertInt32 owners owner =>
      cases owners with | mk pointerOwner countOwner =>
        simp [ImageParseRequestAllowed, prior18, prior19] at allowed
        refine ⟨before, after, outcome, ?_⟩
        simp_all
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior18, prior19] at allowed

private theorem protocols_parse_event_22 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v18 : V)
    (v19 : V)
    (v20 : ImageBytePointer)
    (v21 : JInt .i32)
    (event : ImageParseEvent E W IO V R)
    (prior18 : imageParseValueAt events 18 = some v18)
    (prior19 : imageParseValueAt events 19 = some v19)
    (prior20 : imageParsePointerAt events 20 = some v20)
    (prior21 : imageParseInt32At events 21 = some v21)
    (allowed : ImageParseRequestAllowed io events 22 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .nativeString)),
      event = ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior18, prior19, prior20, prior21] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior18, prior19, prior20, prior21] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior18, prior19, prior20, prior21] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior18, prior19, prior20, prior21] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior18, prior19, prior20, prior21] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior18, prior19, prior20, prior21] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior18, prior19, prior20, prior21] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior18, prior19, prior20, prior21] at allowed
  | featureBitsToString owners pointer count =>
      cases owners with | mk pointerOwner countOwner =>
        simp [ImageParseRequestAllowed, prior18, prior19, prior20, prior21] at allowed
        refine ⟨before, after, outcome, ?_⟩
        simp_all
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior18, prior19, prior20, prior21] at allowed

private theorem protocols_parse_event_23 {E W IO V R : Type}
    (io : IO) (events : List (ImageParseEvent E W IO V R))
    (v9 : V)
    (v0 : V)
    (v1 : V)
    (v12 : V)
    (v17 : JuliaLean.Strings.JStr)
    (v22 : JuliaLean.Strings.JStr)
    (event : ImageParseEvent E W IO V R)
    (prior9 : imageParseValueAt events 9 = some v9)
    (prior0 : imageParseValueAt events 0 = some v0)
    (prior1 : imageParseValueAt events 1 = some v1)
    (prior12 : imageParseValueAt events 12 = some v12)
    (prior17 : imageParseStringAt events 17 = some v17)
    (prior22 : imageParseStringAt events 22 = some v22)
    (allowed : ImageParseRequestAllowed io events 23 event.request) :
    ∃ (before after : W) (outcome : Except (ImageParseException E) (ImageParseResponse V R .result)),
      event = ⟨.result, .constructImageTarget v9 v0 v1 v12 v17 v22, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request with
  | readInt32 actualIO =>
      simp [ImageParseRequestAllowed, prior9, prior0, prior1, prior12, prior17, prior22] at allowed
  | multiply factor count =>
      simp [ImageParseRequestAllowed, prior9, prior0, prior1, prior12, prior17, prior22] at allowed
  | readCount actualIO count =>
      simp [ImageParseRequestAllowed, prior9, prior0, prior1, prior12, prior17, prior22] at allowed
  | constructString value =>
      simp [ImageParseRequestAllowed, prior9, prior0, prior1, prior12, prior17, prior22] at allowed
  | cconvertPointer value =>
      simp [ImageParseRequestAllowed, prior9, prior0, prior1, prior12, prior17, prior22] at allowed
  | cconvertInt32 value =>
      simp [ImageParseRequestAllowed, prior9, prior0, prior1, prior12, prior17, prior22] at allowed
  | unsafeConvertPointer owners owner =>
      simp [ImageParseRequestAllowed, prior9, prior0, prior1, prior12, prior17, prior22] at allowed
  | unsafeConvertInt32 owners owner =>
      simp [ImageParseRequestAllowed, prior9, prior0, prior1, prior12, prior17, prior22] at allowed
  | featureBitsToString owners pointer count =>
      simp [ImageParseRequestAllowed, prior9, prior0, prior1, prior12, prior17, prior22] at allowed
  | constructImageTarget name flags base extFeatures featuresEnabled featuresDisabled =>
      simp [ImageParseRequestAllowed, prior9, prior0, prior1, prior12, prior17, prior22] at allowed
      refine ⟨before, after, outcome, ?_⟩
      simp_all

private def Erases {Err W Event A : Type} (plain : ObservationM Err W A)
    (traced : ObservationM Err (W × List Event) A) : Prop :=
  ∀ world events, observe plain world = (observe traced (world, events)).map
    (fun observation => (observation.1, observation.2.1))

private theorem erases_bind {Err W Event A B : Type}
    {plain : ObservationM Err W A} {traced : ObservationM Err (W × List Event) A}
    {f : A → ObservationM Err W B} {g : A → ObservationM Err (W × List Event) B}
    (h : Erases plain traced) (hg : ∀ a, Erases (f a) (g a)) :
    Erases (plain >>= f) (traced >>= g) := by
  intro world events
  rw [observe_bind, observe_bind, h world events]
  cases observe traced (world, events) with
  | none => rfl
  | some observation =>
      rcases observation with ⟨outcome, after, events'⟩
      cases outcome with
      | error _ => rfl
      | ok a => exact hg a after events'

private theorem erases_record {Err W Event A : Type} (act : ObservationM Err W A)
    (event : W → Except (DispatchError Err) A → W → Event) :
    Erases act (recordPackageStep event act) := by
  intro world events
  rw [observe_recordPackageStep]
  cases observe act world with
  | none => rfl
  | some observation => cases observation; rfl

private theorem erases_assert {E W Event A B : Type}
    (result : JuliaLean.base.abstractarray.Models1Group1.TypeAssertion A B) :
    Erases (Event := Event)
      (assertImageABI (E := E)
        (m := ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) result)
      (assertImageABI (E := E) result) := by
  cases result <;> intro world events <;> rfl

private theorem protocols_parse_erasure {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W) :
    observe (parseImageTarget (E := E) ops io) world =
      (observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, [])).map
        (fun observation => (observation.1, observation.2.1)) := by
  refine (show Erases (parseImageTarget (E := E) ops io)
    (parseImageTarget (E := E) (traceParseImage ops) io) from ?_) world []
  simp only [parseImageTarget, imageFeatureBitsToString, traceParseImage]
  repeat (first | apply erases_bind | apply erases_record | apply erases_assert | intro _)


private theorem protocols_parse_terminal_stage23 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (w21 : W) (v20 : ImageBytePointer)
    (h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 = some (.ok (.accepted v20), w21))
    (w22 : W) (v21 : JInt .i32)
    (h21 : observe (ops.unsafeConvertInt32 ⟨v18, v19⟩ v19) w21 = some (.ok (.accepted v21), w22))
    (w23 : W) (v22 : JuliaLean.Strings.JStr)
    (h22 : observe (ops.featureBitsToString ⟨v18, v19⟩ v20 v21) w22 = some (.ok v22, w23))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h23 : observe (ops.constructImageTarget v9 v0 v1 v12 v17 v22) w23 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w24⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w24, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩, ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .ok v22, w23⟩, ⟨.result, .constructImageTarget v9 v0 v1 v12 v17 v22, w23, .error error, w24⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                cases slot with
                                                                                | zero =>
                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                    subst event
                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                | succ slot =>
                                                                                    cases slot with
                                                                                    | zero =>
                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                        subst event
                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                    | succ slot =>
                                                                                        cases slot with
                                                                                        | zero =>
                                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                            subst event
                                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                        | succ slot =>
                                                                                            cases slot with
                                                                                            | zero =>
                                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                subst event
                                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                            | succ slot =>
                                                                                                cases slot with
                                                                                                | zero =>
                                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                    subst event
                                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                | succ slot =>
                                                                                                    cases slot with
                                                                                                    | zero =>
                                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                        subst event
                                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                    | succ slot =>
                                                                                                        cases slot with
                                                                                                        | zero =>
                                                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                            subst event
                                                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                        | succ slot =>
                                                                                                            simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩, ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .ok v22, w23⟩], ⟨.result, .constructImageTarget v9 v0 v1 v12 v17 v22, w23, .error error, w24⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v23 := value
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.ok v23, (w24, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩, ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .ok v22, w23⟩, ⟨.result, .constructImageTarget v9 v0 v1 v12 v17 v22, w23, .ok v23, w24⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                cases slot with
                                                                                | zero =>
                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                    subst event
                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                | succ slot =>
                                                                                    cases slot with
                                                                                    | zero =>
                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                        subst event
                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                    | succ slot =>
                                                                                        cases slot with
                                                                                        | zero =>
                                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                            subst event
                                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                        | succ slot =>
                                                                                            cases slot with
                                                                                            | zero =>
                                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                subst event
                                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                            | succ slot =>
                                                                                                cases slot with
                                                                                                | zero =>
                                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                    subst event
                                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                | succ slot =>
                                                                                                    cases slot with
                                                                                                    | zero =>
                                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                        subst event
                                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                    | succ slot =>
                                                                                                        cases slot with
                                                                                                        | zero =>
                                                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                            subst event
                                                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                        | succ slot =>
                                                                                                            simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩, ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .ok v22, w23⟩], ⟨.result, .constructImageTarget v9 v0 v1 v12 v17 v22, w23, .ok v23, w24⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl

private theorem protocols_parse_terminal_stage22 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (w21 : W) (v20 : ImageBytePointer)
    (h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 = some (.ok (.accepted v20), w21))
    (w22 : W) (v21 : JInt .i32)
    (h21 : observe (ops.unsafeConvertInt32 ⟨v18, v19⟩ v19) w21 = some (.ok (.accepted v21), w22))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h22 : observe (ops.featureBitsToString ⟨v18, v19⟩ v20 v21) w22 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w23⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w23, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩, ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .error error, w23⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                cases slot with
                                                                                | zero =>
                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                    subst event
                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                | succ slot =>
                                                                                    cases slot with
                                                                                    | zero =>
                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                        subst event
                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                    | succ slot =>
                                                                                        cases slot with
                                                                                        | zero =>
                                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                            subst event
                                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                        | succ slot =>
                                                                                            cases slot with
                                                                                            | zero =>
                                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                subst event
                                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                            | succ slot =>
                                                                                                cases slot with
                                                                                                | zero =>
                                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                    subst event
                                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                | succ slot =>
                                                                                                    cases slot with
                                                                                                    | zero =>
                                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                        subst event
                                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                    | succ slot =>
                                                                                                        simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩], ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .error error, w23⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v22 := value
          exact protocols_parse_terminal_stage23 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19 w21 v20 h20 w22 v21 h21 w23 v22 h22 result finalWorld events observed

private theorem protocols_parse_terminal_stage21 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (w21 : W) (v20 : ImageBytePointer)
    (h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 = some (.ok (.accepted v20), w21))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h21 : observe (ops.unsafeConvertInt32 ⟨v18, v19⟩ v19) w21 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w22⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w22, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .error error, w22⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                cases slot with
                                                                                | zero =>
                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                    subst event
                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                | succ slot =>
                                                                                    cases slot with
                                                                                    | zero =>
                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                        subst event
                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                    | succ slot =>
                                                                                        cases slot with
                                                                                        | zero =>
                                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                            subst event
                                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                        | succ slot =>
                                                                                            cases slot with
                                                                                            | zero =>
                                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                subst event
                                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                            | succ slot =>
                                                                                                cases slot with
                                                                                                | zero =>
                                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                    subst event
                                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                | succ slot =>
                                                                                                    simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩], ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .error error, w22⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          cases value with
          | rejected wrong =>
              have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
                  some (.error .typeError, (w22, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.rejected wrong), w22⟩])) := by
                simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21] <;> (repeat (first | rfl | apply And.intro))
              rw [traceRun] at observed
              injection observed with pairEq
              injection pairEq with resultEq stateEq
              injection stateEq with worldEq eventsEq
              subst result finalWorld events
              refine ⟨by simp, ?_, ?_, ?_⟩
              ·
                intro slot event atSlot
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                cases slot with
                                                                                | zero =>
                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                    subst event
                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                | succ slot =>
                                                                                    cases slot with
                                                                                    | zero =>
                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                        subst event
                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                    | succ slot =>
                                                                                        cases slot with
                                                                                        | zero =>
                                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                            subst event
                                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                        | succ slot =>
                                                                                            cases slot with
                                                                                            | zero =>
                                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                subst event
                                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                            | succ slot =>
                                                                                                cases slot with
                                                                                                | zero =>
                                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                    subst event
                                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                | succ slot =>
                                                                                                    cases slot with
                                                                                                    | zero =>
                                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                        subst event
                                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                    | succ slot =>
                                                                                                        simp at atSlot
              ·
                build_image_chain
              · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩], ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.rejected wrong), w22⟩, rfl, ?_, ?_⟩
                · intro event member
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals trivial
                · rfl
          | accepted v21 =>
              exact protocols_parse_terminal_stage22 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19 w21 v20 h20 w22 v21 h21 result finalWorld events observed

private theorem protocols_parse_terminal_stage20 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w21⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w21, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .error error, w21⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                cases slot with
                                                                                | zero =>
                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                    subst event
                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                | succ slot =>
                                                                                    cases slot with
                                                                                    | zero =>
                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                        subst event
                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                    | succ slot =>
                                                                                        cases slot with
                                                                                        | zero =>
                                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                            subst event
                                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                        | succ slot =>
                                                                                            cases slot with
                                                                                            | zero =>
                                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                subst event
                                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                            | succ slot =>
                                                                                                simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩], ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .error error, w21⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          cases value with
          | rejected wrong =>
              have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
                  some (.error .typeError, (w21, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.rejected wrong), w21⟩])) := by
                simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20] <;> (repeat (first | rfl | apply And.intro))
              rw [traceRun] at observed
              injection observed with pairEq
              injection pairEq with resultEq stateEq
              injection stateEq with worldEq eventsEq
              subst result finalWorld events
              refine ⟨by simp, ?_, ?_, ?_⟩
              ·
                intro slot event atSlot
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                cases slot with
                                                                                | zero =>
                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                    subst event
                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                | succ slot =>
                                                                                    cases slot with
                                                                                    | zero =>
                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                        subst event
                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                    | succ slot =>
                                                                                        cases slot with
                                                                                        | zero =>
                                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                            subst event
                                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                        | succ slot =>
                                                                                            cases slot with
                                                                                            | zero =>
                                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                subst event
                                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                            | succ slot =>
                                                                                                cases slot with
                                                                                                | zero =>
                                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                    subst event
                                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                | succ slot =>
                                                                                                    simp at atSlot
              ·
                build_image_chain
              · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩], ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.rejected wrong), w21⟩, rfl, ?_, ?_⟩
                · intro event member
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals trivial
                · rfl
          | accepted v20 =>
              exact protocols_parse_terminal_stage21 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19 w21 v20 h20 result finalWorld events observed

private theorem protocols_parse_terminal_stage19 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h19 : observe (ops.cconvertInt32 v2) w19 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w20⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w20, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .error error, w20⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                cases slot with
                                                                                | zero =>
                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                    subst event
                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                | succ slot =>
                                                                                    cases slot with
                                                                                    | zero =>
                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                        subst event
                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                    | succ slot =>
                                                                                        cases slot with
                                                                                        | zero =>
                                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                            subst event
                                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                        | succ slot =>
                                                                                            simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩], ⟨.value, .cconvertInt32 v2, w19, .error error, w20⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v19 := value
          exact protocols_parse_terminal_stage20 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19 result finalWorld events observed

private theorem protocols_parse_terminal_stage18 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h18 : observe (ops.cconvertPointer v6) w18 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w19⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w19, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .error error, w19⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                cases slot with
                                                                                | zero =>
                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                    subst event
                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                | succ slot =>
                                                                                    cases slot with
                                                                                    | zero =>
                                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                        subst event
                                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                    | succ slot =>
                                                                                        simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩], ⟨.value, .cconvertPointer v6, w18, .error error, w19⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v18 := value
          exact protocols_parse_terminal_stage19 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 result finalWorld events observed

private theorem protocols_parse_terminal_stage17 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w18⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w18, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .error error, w18⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                cases slot with
                                                                                | zero =>
                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                    subst event
                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                | succ slot =>
                                                                                    simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩], ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .error error, w18⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v17 := value
          exact protocols_parse_terminal_stage18 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 result finalWorld events observed

private theorem protocols_parse_terminal_stage16 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w17⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w17, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .error error, w17⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩], ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .error error, w17⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          cases value with
          | rejected wrong =>
              have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
                  some (.error .typeError, (w17, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.rejected wrong), w17⟩])) := by
                simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16] <;> (repeat (first | rfl | apply And.intro))
              rw [traceRun] at observed
              injection observed with pairEq
              injection pairEq with resultEq stateEq
              injection stateEq with worldEq eventsEq
              subst result finalWorld events
              refine ⟨by simp, ?_, ?_, ?_⟩
              ·
                intro slot event atSlot
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                cases slot with
                                                                                | zero =>
                                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                    subst event
                                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                | succ slot =>
                                                                                    simp at atSlot
              ·
                build_image_chain
              · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩], ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.rejected wrong), w17⟩, rfl, ?_, ?_⟩
                · intro event member
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals trivial
                · rfl
          | accepted v16 =>
              exact protocols_parse_terminal_stage17 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 result finalWorld events observed

private theorem protocols_parse_terminal_stage15 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w16⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w16, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .error error, w16⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩], ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .error error, w16⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          cases value with
          | rejected wrong =>
              have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
                  some (.error .typeError, (w16, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.rejected wrong), w16⟩])) := by
                simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] <;> (repeat (first | rfl | apply And.intro))
              rw [traceRun] at observed
              injection observed with pairEq
              injection pairEq with resultEq stateEq
              injection stateEq with worldEq eventsEq
              subst result finalWorld events
              refine ⟨by simp, ?_, ?_, ?_⟩
              ·
                intro slot event atSlot
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        cases slot with
                                                                        | zero =>
                                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                            subst event
                                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                        | succ slot =>
                                                                            cases slot with
                                                                            | zero =>
                                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                subst event
                                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                            | succ slot =>
                                                                                simp at atSlot
              ·
                build_image_chain
              · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩], ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.rejected wrong), w16⟩, rfl, ?_, ?_⟩
                · intro event member
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals trivial
                · rfl
          | accepted v15 =>
              exact protocols_parse_terminal_stage16 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 result finalWorld events observed

private theorem protocols_parse_terminal_stage14 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h14 : observe (ops.cconvertInt32 v2) w14 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w15⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w15, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .error error, w15⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    cases slot with
                                                                    | zero =>
                                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                        subst event
                                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                    | succ slot =>
                                                                        simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩], ⟨.value, .cconvertInt32 v2, w14, .error error, w15⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v14 := value
          exact protocols_parse_terminal_stage15 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 result finalWorld events observed

private theorem protocols_parse_terminal_stage13 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h13 : observe (ops.cconvertPointer v4) w13 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w14⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w14, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .error error, w14⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                cases slot with
                                                                | zero =>
                                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                    subst event
                                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                | succ slot =>
                                                                    simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩], ⟨.value, .cconvertPointer v4, w13, .error error, w14⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v13 := value
          exact protocols_parse_terminal_stage14 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 result finalWorld events observed

private theorem protocols_parse_terminal_stage12 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h12 : observe (ops.constructString v11) w12 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w13⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w13, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .error error, w13⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            cases slot with
                                                            | zero =>
                                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                subst event
                                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                            | succ slot =>
                                                                simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩], ⟨.value, .constructString v11, w12, .error error, w13⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v12 := value
          exact protocols_parse_terminal_stage13 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 result finalWorld events observed

private theorem protocols_parse_terminal_stage11 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h11 : observe (ops.readCount io v10) w11 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w12⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w12, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .error error, w12⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        cases slot with
                                                        | zero =>
                                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                            subst event
                                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                        | succ slot =>
                                                            simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩], ⟨.value, .readCount io v10, w11, .error error, w12⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v11 := value
          exact protocols_parse_terminal_stage12 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 result finalWorld events observed

private theorem protocols_parse_terminal_stage10 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h10 : observe (ops.readInt32 io) w10 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w11⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w11, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .error error, w11⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    cases slot with
                                                    | zero =>
                                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                        subst event
                                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                    | succ slot =>
                                                        simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩], ⟨.value, .readInt32 io, w10, .error error, w11⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v10 := value
          exact protocols_parse_terminal_stage11 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 result finalWorld events observed

private theorem protocols_parse_terminal_stage9 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h9 : observe (ops.constructString v8) w9 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w10⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w10, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .error error, w10⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                cases slot with
                                                | zero =>
                                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                    subst event
                                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                | succ slot =>
                                                    simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩], ⟨.value, .constructString v8, w9, .error error, w10⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v9 := value
          exact protocols_parse_terminal_stage10 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 result finalWorld events observed

private theorem protocols_parse_terminal_stage8 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h8 : observe (ops.readCount io v7) w8 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w9⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w9, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .error error, w9⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7, h8] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            cases slot with
                                            | zero =>
                                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                subst event
                                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                            | succ slot =>
                                                simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩], ⟨.value, .readCount io v7, w8, .error error, w9⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v8 := value
          exact protocols_parse_terminal_stage9 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 result finalWorld events observed

private theorem protocols_parse_terminal_stage7 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h7 : observe (ops.readInt32 io) w7 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w8⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w8, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .error error, w8⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6, h7] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        cases slot with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                            subst event
                                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                        | succ slot =>
                                            simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩], ⟨.value, .readInt32 io, w7, .error error, w8⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v7 := value
          exact protocols_parse_terminal_stage8 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 result finalWorld events observed

private theorem protocols_parse_terminal_stage6 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h6 : observe (ops.readCount io v5) w6 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w7⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w7, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .error error, w7⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5, h6] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    cases slot with
                                    | zero =>
                                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                        subst event
                                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                    | succ slot =>
                                        simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩], ⟨.value, .readCount io v5, w6, .error error, w7⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v6 := value
          exact protocols_parse_terminal_stage7 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 result finalWorld events observed

private theorem protocols_parse_terminal_stage5 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w6⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w6, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .error error, w6⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4, h5] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                cases slot with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                    subst event
                                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                | succ slot =>
                                    simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩], ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .error error, w6⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v5 := value
          exact protocols_parse_terminal_stage6 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 result finalWorld events observed

private theorem protocols_parse_terminal_stage4 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h4 : observe (ops.readCount io v3) w4 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w5⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w5, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .error error, w5⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3, h4] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            cases slot with
                            | zero =>
                                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                subst event
                                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                            | succ slot =>
                                simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩], ⟨.value, .readCount io v3, w4, .error error, w5⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v4 := value
          exact protocols_parse_terminal_stage5 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 result finalWorld events observed

private theorem protocols_parse_terminal_stage3 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w4⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w4, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .error error, w4⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2, h3] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        cases slot with
                        | zero =>
                            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                            subst event
                            simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                        | succ slot =>
                            simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩], ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .error error, w4⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v3 := value
          exact protocols_parse_terminal_stage4 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 result finalWorld events observed

private theorem protocols_parse_terminal_stage2 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h2 : observe (ops.readInt32 io) w2 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w3⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w3, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .error error, w3⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1, h2] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    cases slot with
                    | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                        subst event
                        simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                    | succ slot =>
                        simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩], ⟨.value, .readInt32 io, w2, .error error, w3⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v2 := value
          exact protocols_parse_terminal_stage3 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 result finalWorld events observed

private theorem protocols_parse_terminal_stage1 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h1 : observe (ops.readInt32 io) w1 with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w2⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w2, [⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .error error, w2⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0, h1] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                cases slot with
                | zero =>
                    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                    subst event
                    simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                | succ slot =>
                    simp at atSlot
          ·
            build_image_chain
          · refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩], ⟨.value, .readInt32 io, w1, .error error, w2⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl
              all_goals trivial
            · rfl
      | ok value =>
          let v1 := value
          exact protocols_parse_terminal_stage2 ops io world w1 v0 h0 w2 v1 h1 result finalWorld events observed

private theorem protocols_parse_terminal {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (result : Except (ImageParseException E) R) (finalWorld : W)
    (events : List (ImageParseEvent E W IO V R))
    (observed : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
      some (result, (finalWorld, events))) :
    ImageParseTerminal io world result finalWorld events := by
  cases h0 : observe (ops.readInt32 io) world with
  | none =>
      have run : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) = none := by
        simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0] <;> (repeat (first | rfl | apply And.intro))
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w1⟩
      cases outcome with
      | error error =>
          have traceRun : observe (parseImageTarget (E := E) (traceParseImage ops) io) (world, []) =
              some (.error error, (w1, [⟨.value, .readInt32 io, world, .error error, w1⟩])) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, traceParseImage, observe_recordPackageStep, h0] <;> (repeat (first | rfl | apply And.intro))
          rw [traceRun] at observed
          injection observed with pairEq
          injection pairEq with resultEq stateEq
          injection stateEq with worldEq eventsEq
          subst result finalWorld events
          refine ⟨by simp, ?_, ?_, ?_⟩
          ·
            intro slot event atSlot
            cases slot with
            | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                subst event
                simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
            | succ slot =>
                simp at atSlot
          ·
            build_image_chain
          · refine ⟨[], ⟨.value, .readInt32 io, world, .error error, w1⟩, rfl, ?_, ?_⟩
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
            · rfl
      | ok value =>
          let v0 := value
          exact protocols_parse_terminal_stage1 ops io world w1 v0 h0 result finalWorld events observed

private theorem protocols_parse_divergence_forward_stage23 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (w21 : W) (v20 : ImageBytePointer)
    (h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 = some (.ok (.accepted v20), w21))
    (w22 : W) (v21 : JInt .i32)
    (h21 : observe (ops.unsafeConvertInt32 ⟨v18, v19⟩ v19) w21 = some (.ok (.accepted v21), w22))
    (w23 : W) (v22 : JuliaLean.Strings.JStr)
    (h22 : observe (ops.featureBitsToString ⟨v18, v19⟩ v20 v21) w22 = some (.ok v22, w23))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h23 : observe (ops.constructImageTarget v9 v0 v1 v12 v17 v22) w23 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩, ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .ok v22, w23⟩], w23, .result, .constructImageTarget v9 v0 v1 v12 v17 v22, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          cases slot with
                                                          | zero =>
                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                              subst event
                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                          | succ slot =>
                                                              cases slot with
                                                              | zero =>
                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                  subst event
                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                              | succ slot =>
                                                                  cases slot with
                                                                  | zero =>
                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                      subst event
                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                  | succ slot =>
                                                                      cases slot with
                                                                      | zero =>
                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                          subst event
                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                      | succ slot =>
                                                                          cases slot with
                                                                          | zero =>
                                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                              subst event
                                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                          | succ slot =>
                                                                              cases slot with
                                                                              | zero =>
                                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                  subst event
                                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                              | succ slot =>
                                                                                  cases slot with
                                                                                  | zero =>
                                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                      subst event
                                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                  | succ slot =>
                                                                                      cases slot with
                                                                                      | zero =>
                                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                          subst event
                                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                      | succ slot =>
                                                                                          cases slot with
                                                                                          | zero =>
                                                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                              subst event
                                                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                          | succ slot =>
                                                                                              cases slot with
                                                                                              | zero =>
                                                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                  subst event
                                                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                              | succ slot =>
                                                                                                  cases slot with
                                                                                                  | zero =>
                                                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                      subst event
                                                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                                  | succ slot =>
                                                                                                      simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
          · exact ⟨by trivial, by exact h12⟩
          · exact ⟨by trivial, by exact h13⟩
          · exact ⟨by trivial, by exact h14⟩
          · exact ⟨by trivial, by exact h15⟩
          · exact ⟨by trivial, by exact h16⟩
          · exact ⟨by trivial, by exact h17⟩
          · exact ⟨by trivial, by exact h18⟩
          · exact ⟨by trivial, by exact h19⟩
          · exact ⟨by trivial, by exact h20⟩
          · exact ⟨by trivial, by exact h21⟩
          · exact ⟨by trivial, by exact h22⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h23
  | some pair =>
      rcases pair with ⟨outcome, w24⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w24) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v23 := value
          have run : observe (parseImageTarget (E := E) ops io) world = some (.ok v23, w24) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23] <;> rfl
          rw [run] at divergent
          cases divergent

private theorem protocols_parse_divergence_forward_stage22 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (w21 : W) (v20 : ImageBytePointer)
    (h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 = some (.ok (.accepted v20), w21))
    (w22 : W) (v21 : JInt .i32)
    (h21 : observe (ops.unsafeConvertInt32 ⟨v18, v19⟩ v19) w21 = some (.ok (.accepted v21), w22))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h22 : observe (ops.featureBitsToString ⟨v18, v19⟩ v20 v21) w22 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩], w22, .nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          cases slot with
                                                          | zero =>
                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                              subst event
                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                          | succ slot =>
                                                              cases slot with
                                                              | zero =>
                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                  subst event
                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                              | succ slot =>
                                                                  cases slot with
                                                                  | zero =>
                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                      subst event
                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                  | succ slot =>
                                                                      cases slot with
                                                                      | zero =>
                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                          subst event
                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                      | succ slot =>
                                                                          cases slot with
                                                                          | zero =>
                                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                              subst event
                                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                          | succ slot =>
                                                                              cases slot with
                                                                              | zero =>
                                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                  subst event
                                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                              | succ slot =>
                                                                                  cases slot with
                                                                                  | zero =>
                                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                      subst event
                                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                  | succ slot =>
                                                                                      cases slot with
                                                                                      | zero =>
                                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                          subst event
                                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                      | succ slot =>
                                                                                          cases slot with
                                                                                          | zero =>
                                                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                              subst event
                                                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                          | succ slot =>
                                                                                              cases slot with
                                                                                              | zero =>
                                                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                                  subst event
                                                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                              | succ slot =>
                                                                                                  simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
          · exact ⟨by trivial, by exact h12⟩
          · exact ⟨by trivial, by exact h13⟩
          · exact ⟨by trivial, by exact h14⟩
          · exact ⟨by trivial, by exact h15⟩
          · exact ⟨by trivial, by exact h16⟩
          · exact ⟨by trivial, by exact h17⟩
          · exact ⟨by trivial, by exact h18⟩
          · exact ⟨by trivial, by exact h19⟩
          · exact ⟨by trivial, by exact h20⟩
          · exact ⟨by trivial, by exact h21⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h22
  | some pair =>
      rcases pair with ⟨outcome, w23⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w23) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v22 := value
          exact protocols_parse_divergence_forward_stage23 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19 w21 v20 h20 w22 v21 h21 w23 v22 h22 divergent

private theorem protocols_parse_divergence_forward_stage21 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (w21 : W) (v20 : ImageBytePointer)
    (h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 = some (.ok (.accepted v20), w21))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h21 : observe (ops.unsafeConvertInt32 ⟨v18, v19⟩ v19) w21 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩], w21, .int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          cases slot with
                                                          | zero =>
                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                              subst event
                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                          | succ slot =>
                                                              cases slot with
                                                              | zero =>
                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                  subst event
                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                              | succ slot =>
                                                                  cases slot with
                                                                  | zero =>
                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                      subst event
                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                  | succ slot =>
                                                                      cases slot with
                                                                      | zero =>
                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                          subst event
                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                      | succ slot =>
                                                                          cases slot with
                                                                          | zero =>
                                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                              subst event
                                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                          | succ slot =>
                                                                              cases slot with
                                                                              | zero =>
                                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                  subst event
                                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                              | succ slot =>
                                                                                  cases slot with
                                                                                  | zero =>
                                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                      subst event
                                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                  | succ slot =>
                                                                                      cases slot with
                                                                                      | zero =>
                                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                          subst event
                                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                      | succ slot =>
                                                                                          cases slot with
                                                                                          | zero =>
                                                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                              subst event
                                                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                          | succ slot =>
                                                                                              simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
          · exact ⟨by trivial, by exact h12⟩
          · exact ⟨by trivial, by exact h13⟩
          · exact ⟨by trivial, by exact h14⟩
          · exact ⟨by trivial, by exact h15⟩
          · exact ⟨by trivial, by exact h16⟩
          · exact ⟨by trivial, by exact h17⟩
          · exact ⟨by trivial, by exact h18⟩
          · exact ⟨by trivial, by exact h19⟩
          · exact ⟨by trivial, by exact h20⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h21
  | some pair =>
      rcases pair with ⟨outcome, w22⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w22) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          cases value with
          | rejected wrong =>
              have run : observe (parseImageTarget (E := E) ops io) world = some (.error .typeError, w22) := by
                simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21] <;> rfl
              rw [run] at divergent
              cases divergent
          | accepted v21 =>
              exact protocols_parse_divergence_forward_stage22 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19 w21 v20 h20 w22 v21 h21 divergent

private theorem protocols_parse_divergence_forward_stage20 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩], w20, .pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          cases slot with
                                                          | zero =>
                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                              subst event
                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                          | succ slot =>
                                                              cases slot with
                                                              | zero =>
                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                  subst event
                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                              | succ slot =>
                                                                  cases slot with
                                                                  | zero =>
                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                      subst event
                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                  | succ slot =>
                                                                      cases slot with
                                                                      | zero =>
                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                          subst event
                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                      | succ slot =>
                                                                          cases slot with
                                                                          | zero =>
                                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                              subst event
                                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                          | succ slot =>
                                                                              cases slot with
                                                                              | zero =>
                                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                  subst event
                                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                              | succ slot =>
                                                                                  cases slot with
                                                                                  | zero =>
                                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                      subst event
                                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                  | succ slot =>
                                                                                      cases slot with
                                                                                      | zero =>
                                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                          subst event
                                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                      | succ slot =>
                                                                                          simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
          · exact ⟨by trivial, by exact h12⟩
          · exact ⟨by trivial, by exact h13⟩
          · exact ⟨by trivial, by exact h14⟩
          · exact ⟨by trivial, by exact h15⟩
          · exact ⟨by trivial, by exact h16⟩
          · exact ⟨by trivial, by exact h17⟩
          · exact ⟨by trivial, by exact h18⟩
          · exact ⟨by trivial, by exact h19⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h20
  | some pair =>
      rcases pair with ⟨outcome, w21⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w21) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          cases value with
          | rejected wrong =>
              have run : observe (parseImageTarget (E := E) ops io) world = some (.error .typeError, w21) := by
                simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20] <;> rfl
              rw [run] at divergent
              cases divergent
          | accepted v20 =>
              exact protocols_parse_divergence_forward_stage21 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19 w21 v20 h20 divergent

private theorem protocols_parse_divergence_forward_stage19 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h19 : observe (ops.cconvertInt32 v2) w19 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩], w19, .value, .cconvertInt32 v2, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          cases slot with
                                                          | zero =>
                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                              subst event
                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                          | succ slot =>
                                                              cases slot with
                                                              | zero =>
                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                  subst event
                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                              | succ slot =>
                                                                  cases slot with
                                                                  | zero =>
                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                      subst event
                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                  | succ slot =>
                                                                      cases slot with
                                                                      | zero =>
                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                          subst event
                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                      | succ slot =>
                                                                          cases slot with
                                                                          | zero =>
                                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                              subst event
                                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                          | succ slot =>
                                                                              cases slot with
                                                                              | zero =>
                                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                  subst event
                                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                              | succ slot =>
                                                                                  cases slot with
                                                                                  | zero =>
                                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                      subst event
                                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                                  | succ slot =>
                                                                                      simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
          · exact ⟨by trivial, by exact h12⟩
          · exact ⟨by trivial, by exact h13⟩
          · exact ⟨by trivial, by exact h14⟩
          · exact ⟨by trivial, by exact h15⟩
          · exact ⟨by trivial, by exact h16⟩
          · exact ⟨by trivial, by exact h17⟩
          · exact ⟨by trivial, by exact h18⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h19
  | some pair =>
      rcases pair with ⟨outcome, w20⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w20) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v19 := value
          exact protocols_parse_divergence_forward_stage20 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19 divergent

private theorem protocols_parse_divergence_forward_stage18 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h18 : observe (ops.cconvertPointer v6) w18 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩], w18, .value, .cconvertPointer v6, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          cases slot with
                                                          | zero =>
                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                              subst event
                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                          | succ slot =>
                                                              cases slot with
                                                              | zero =>
                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                  subst event
                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                              | succ slot =>
                                                                  cases slot with
                                                                  | zero =>
                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                      subst event
                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                  | succ slot =>
                                                                      cases slot with
                                                                      | zero =>
                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                          subst event
                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                      | succ slot =>
                                                                          cases slot with
                                                                          | zero =>
                                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                              subst event
                                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                          | succ slot =>
                                                                              cases slot with
                                                                              | zero =>
                                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                                  subst event
                                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                              | succ slot =>
                                                                                  simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
          · exact ⟨by trivial, by exact h12⟩
          · exact ⟨by trivial, by exact h13⟩
          · exact ⟨by trivial, by exact h14⟩
          · exact ⟨by trivial, by exact h15⟩
          · exact ⟨by trivial, by exact h16⟩
          · exact ⟨by trivial, by exact h17⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h18
  | some pair =>
      rcases pair with ⟨outcome, w19⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w19) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v18 := value
          exact protocols_parse_divergence_forward_stage19 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 divergent

private theorem protocols_parse_divergence_forward_stage17 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩], w17, .nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          cases slot with
                                                          | zero =>
                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                              subst event
                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                          | succ slot =>
                                                              cases slot with
                                                              | zero =>
                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                  subst event
                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                              | succ slot =>
                                                                  cases slot with
                                                                  | zero =>
                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                      subst event
                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                  | succ slot =>
                                                                      cases slot with
                                                                      | zero =>
                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                          subst event
                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                      | succ slot =>
                                                                          cases slot with
                                                                          | zero =>
                                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                              subst event
                                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                          | succ slot =>
                                                                              simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
          · exact ⟨by trivial, by exact h12⟩
          · exact ⟨by trivial, by exact h13⟩
          · exact ⟨by trivial, by exact h14⟩
          · exact ⟨by trivial, by exact h15⟩
          · exact ⟨by trivial, by exact h16⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h17
  | some pair =>
      rcases pair with ⟨outcome, w18⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w18) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v17 := value
          exact protocols_parse_divergence_forward_stage18 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 divergent

private theorem protocols_parse_divergence_forward_stage16 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩], w16, .int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          cases slot with
                                                          | zero =>
                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                              subst event
                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                          | succ slot =>
                                                              cases slot with
                                                              | zero =>
                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                  subst event
                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                              | succ slot =>
                                                                  cases slot with
                                                                  | zero =>
                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                      subst event
                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                  | succ slot =>
                                                                      cases slot with
                                                                      | zero =>
                                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                          subst event
                                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                      | succ slot =>
                                                                          simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
          · exact ⟨by trivial, by exact h12⟩
          · exact ⟨by trivial, by exact h13⟩
          · exact ⟨by trivial, by exact h14⟩
          · exact ⟨by trivial, by exact h15⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h16
  | some pair =>
      rcases pair with ⟨outcome, w17⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w17) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          cases value with
          | rejected wrong =>
              have run : observe (parseImageTarget (E := E) ops io) world = some (.error .typeError, w17) := by
                simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16] <;> rfl
              rw [run] at divergent
              cases divergent
          | accepted v16 =>
              exact protocols_parse_divergence_forward_stage17 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 divergent

private theorem protocols_parse_divergence_forward_stage15 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩], w15, .pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          cases slot with
                                                          | zero =>
                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                              subst event
                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                          | succ slot =>
                                                              cases slot with
                                                              | zero =>
                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                  subst event
                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                              | succ slot =>
                                                                  cases slot with
                                                                  | zero =>
                                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                      subst event
                                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                                  | succ slot =>
                                                                      simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
          · exact ⟨by trivial, by exact h12⟩
          · exact ⟨by trivial, by exact h13⟩
          · exact ⟨by trivial, by exact h14⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h15
  | some pair =>
      rcases pair with ⟨outcome, w16⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w16) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          cases value with
          | rejected wrong =>
              have run : observe (parseImageTarget (E := E) ops io) world = some (.error .typeError, w16) := by
                simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] <;> rfl
              rw [run] at divergent
              cases divergent
          | accepted v15 =>
              exact protocols_parse_divergence_forward_stage16 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 divergent

private theorem protocols_parse_divergence_forward_stage14 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h14 : observe (ops.cconvertInt32 v2) w14 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩], w14, .value, .cconvertInt32 v2, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          cases slot with
                                                          | zero =>
                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                              subst event
                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                          | succ slot =>
                                                              cases slot with
                                                              | zero =>
                                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                                  subst event
                                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                              | succ slot =>
                                                                  simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
          · exact ⟨by trivial, by exact h12⟩
          · exact ⟨by trivial, by exact h13⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h14
  | some pair =>
      rcases pair with ⟨outcome, w15⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w15) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v14 := value
          exact protocols_parse_divergence_forward_stage15 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 divergent

private theorem protocols_parse_divergence_forward_stage13 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h13 : observe (ops.cconvertPointer v4) w13 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩], w13, .value, .cconvertPointer v4, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          cases slot with
                                                          | zero =>
                                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                              subst event
                                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                          | succ slot =>
                                                              simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
          · exact ⟨by trivial, by exact h12⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h13
  | some pair =>
      rcases pair with ⟨outcome, w14⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w14) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v13 := value
          exact protocols_parse_divergence_forward_stage14 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 divergent

private theorem protocols_parse_divergence_forward_stage12 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h12 : observe (ops.constructString v11) w12 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩], w12, .value, .constructString v11, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      cases slot with
                                                      | zero =>
                                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                          subst event
                                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                      | succ slot =>
                                                          simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
          · exact ⟨by trivial, by exact h11⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h12
  | some pair =>
      rcases pair with ⟨outcome, w13⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w13) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v12 := value
          exact protocols_parse_divergence_forward_stage13 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 divergent

private theorem protocols_parse_divergence_forward_stage11 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h11 : observe (ops.readCount io v10) w11 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩], w11, .value, .readCount io v10, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  cases slot with
                                                  | zero =>
                                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                      subst event
                                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                                  | succ slot =>
                                                      simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
          · exact ⟨by trivial, by exact h10⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h11
  | some pair =>
      rcases pair with ⟨outcome, w12⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w12) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v11 := value
          exact protocols_parse_divergence_forward_stage12 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 divergent

private theorem protocols_parse_divergence_forward_stage10 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h10 : observe (ops.readInt32 io) w10 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩], w10, .value, .readInt32 io, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              cases slot with
                                              | zero =>
                                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                                  subst event
                                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                              | succ slot =>
                                                  simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
          · exact ⟨by trivial, by exact h9⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h10
  | some pair =>
      rcases pair with ⟨outcome, w11⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w11) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v10 := value
          exact protocols_parse_divergence_forward_stage11 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 divergent

private theorem protocols_parse_divergence_forward_stage9 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h9 : observe (ops.constructString v8) w9 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩], w9, .value, .constructString v8, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          cases slot with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                              subst event
                                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                          | succ slot =>
                                              simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
          · exact ⟨by trivial, by exact h8⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h9
  | some pair =>
      rcases pair with ⟨outcome, w10⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w10) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v9 := value
          exact protocols_parse_divergence_forward_stage10 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 divergent

private theorem protocols_parse_divergence_forward_stage8 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h8 : observe (ops.readCount io v7) w8 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩], w8, .value, .readCount io v7, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      cases slot with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                          subst event
                                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                      | succ slot =>
                                          simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
          · exact ⟨by trivial, by exact h7⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h8
  | some pair =>
      rcases pair with ⟨outcome, w9⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w9) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v8 := value
          exact protocols_parse_divergence_forward_stage9 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 divergent

private theorem protocols_parse_divergence_forward_stage7 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h7 : observe (ops.readInt32 io) w7 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩], w7, .value, .readInt32 io, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  cases slot with
                                  | zero =>
                                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                      subst event
                                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                                  | succ slot =>
                                      simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
          · exact ⟨by trivial, by exact h6⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h7
  | some pair =>
      rcases pair with ⟨outcome, w8⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w8) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v7 := value
          exact protocols_parse_divergence_forward_stage8 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 divergent

private theorem protocols_parse_divergence_forward_stage6 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h6 : observe (ops.readCount io v5) w6 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩], w6, .value, .readCount io v5, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              cases slot with
                              | zero =>
                                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                                  subst event
                                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                              | succ slot =>
                                  simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
          · exact ⟨by trivial, by exact h5⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h6
  | some pair =>
      rcases pair with ⟨outcome, w7⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w7) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v6 := value
          exact protocols_parse_divergence_forward_stage7 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 divergent

private theorem protocols_parse_divergence_forward_stage5 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩], w5, .value, .multiply (JInt.lit .i64 8) v2, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                          | succ slot =>
                              simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
          · exact ⟨by trivial, by exact h4⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h5
  | some pair =>
      rcases pair with ⟨outcome, w6⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w6) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v5 := value
          exact protocols_parse_divergence_forward_stage6 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 divergent

private theorem protocols_parse_divergence_forward_stage4 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h4 : observe (ops.readCount io v3) w4 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩], w4, .value, .readCount io v3, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                      | succ slot =>
                          simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
          · exact ⟨by trivial, by exact h3⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h4
  | some pair =>
      rcases pair with ⟨outcome, w5⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w5) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v4 := value
          exact protocols_parse_divergence_forward_stage5 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 divergent

private theorem protocols_parse_divergence_forward_stage3 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩], w3, .value, .multiply (JInt.lit .i64 8) v2, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
                  | succ slot =>
                      simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
          · exact ⟨by trivial, by exact h2⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h3
  | some pair =>
      rcases pair with ⟨outcome, w4⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w4) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v3 := value
          exact protocols_parse_divergence_forward_stage4 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 divergent

private theorem protocols_parse_divergence_forward_stage2 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h2 : observe (ops.readInt32 io) w2 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩], w2, .value, .readInt32 io, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
              | succ slot =>
                  simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact ⟨by trivial, by exact h0⟩
          · exact ⟨by trivial, by exact h1⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h2
  | some pair =>
      rcases pair with ⟨outcome, w3⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w3) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v2 := value
          exact protocols_parse_divergence_forward_stage3 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 divergent

private theorem protocols_parse_divergence_forward_stage1 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h1 : observe (ops.readInt32 io) w1 with
  | none =>
      refine ⟨[⟨.value, .readInt32 io, world, .ok v0, w1⟩], w1, .value, .readInt32 io, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
          | succ slot =>
              simp at atSlot
        ·
          build_image_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl
          · exact ⟨by trivial, by exact h0⟩
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h1
  | some pair =>
      rcases pair with ⟨outcome, w2⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w2) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v1 := value
          exact protocols_parse_divergence_forward_stage2 ops io world w1 v0 h0 w2 v1 h1 divergent

private theorem protocols_parse_divergence_forward {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (divergent : observe (parseImageTarget (E := E) ops io) world = none) :
    ImageParseDivergence ops io world := by
  cases h0 : observe (ops.readInt32 io) world with
  | none =>
      refine ⟨[], world, .value, .readInt32 io, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        ·
          intro slot event atSlot
          simp at atSlot
        ·
          exact .empty _
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
      · simp [ImageParseRequestAllowed, imageParseValueAt, imageParsePointerAt, imageParseInt32At, imageParseStringAt, protocols_lit_eight]
      · exact h0
  | some pair =>
      rcases pair with ⟨outcome, w1⟩
      cases outcome with
      | error error =>
          have run : observe (parseImageTarget (E := E) ops io) world = some (.error error, w1) := by
            simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0] <;> rfl
          rw [run] at divergent
          cases divergent
      | ok value =>
          let v0 := value
          exact protocols_parse_divergence_forward_stage1 ops io world w1 v0 h0 divergent

private theorem protocols_parse_divergence_reverse_stage23 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (w21 : W) (v20 : ImageBytePointer)
    (h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 = some (.ok (.accepted v20), w21))
    (w22 : W) (v21 : JInt .i32)
    (h21 : observe (ops.unsafeConvertInt32 ⟨v18, v19⟩ v19) w21 = some (.ok (.accepted v21), w22))
    (w23 : W) (v22 : JuliaLean.Strings.JStr)
    (h22 : observe (ops.featureBitsToString ⟨v18, v19⟩ v20 v21) w22 = some (.ok v22, w23))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩, ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .ok v22, w23⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩, ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .ok v22, w23⟩] ++ remaining))
    (chain : ImageParseWorldChain w23 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩, ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .ok v22, w23⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩, ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .ok v22, w23⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩, ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, .ok v22, w23⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w23, .error .typeError, w23⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_23 io _ v9 v0 v1 v12 v17 v22 probe (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (allowed)
      have hnext : observe (ops.constructImageTarget v9 v0 v1 v12 v17 v22) w23 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w23 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, hnext] <;> rfl
  | cons current rest =>
      simp only [List.length_append, List.length_cons, List.length_nil] at bound
      omega

private theorem protocols_parse_divergence_reverse_stage22 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (w21 : W) (v20 : ImageBytePointer)
    (h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 = some (.ok (.accepted v20), w21))
    (w22 : W) (v21 : JInt .i32)
    (h21 : observe (ops.unsafeConvertInt32 ⟨v18, v19⟩ v19) w21 = some (.ok (.accepted v21), w22))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩] ++ remaining))
    (chain : ImageParseWorldChain w22 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩, ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, .ok (.accepted v21), w22⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w22, .error .typeError, w22⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_22 io _ v18 v19 v20 v21 probe (by rfl) (by rfl) (by rfl) (by rfl) (allowed)
      have hnext : observe (ops.featureBitsToString ⟨v18, v19⟩ v20 v21) w22 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w22 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w23, outcome, shaped⟩ :=
        protocols_parse_event_22 io _ v18 v19 v20 v21 current (by rfl) (by rfl) (by rfl) (by rfl) (order 22 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.nativeString, .featureBitsToString ⟨v18, v19⟩ v20 v21, w22, outcome, w23⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v22 := value
          have h22 : observe (ops.featureBitsToString ⟨v18, v19⟩ v20 v21) w22 = some (.ok v22, w23) := by
            exact step
          exact protocols_parse_divergence_reverse_stage23 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19 w21 v20 h20 w22 v21 h21 w23 v22 h22
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage21 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (w21 : W) (v20 : ImageBytePointer)
    (h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 = some (.ok (.accepted v20), w21))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩] ++ remaining))
    (chain : ImageParseWorldChain w21 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩, ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, .ok (.accepted v20), w21⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w21, .error .typeError, w21⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_21 io _ v18 v19 probe (by rfl) (by rfl) (allowed)
      have hnext : observe (ops.unsafeConvertInt32 ⟨v18, v19⟩ v19) w21 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w21 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w22, outcome, shaped⟩ :=
        protocols_parse_event_21 io _ v18 v19 current (by rfl) (by rfl) (order 21 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.int32, .unsafeConvertInt32 ⟨v18, v19⟩ v19, w21, outcome, w22⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          cases value with
          | rejected wrong => cases continued
          | accepted v21 =>
              have h21 : observe (ops.unsafeConvertInt32 ⟨v18, v19⟩ v19) w21 = some (.ok (.accepted v21), w22) := by
                exact step
              exact protocols_parse_divergence_reverse_stage22 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19 w21 v20 h20 w22 v21 h21
                rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage20 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (w20 : W) (v19 : V)
    (h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩] ++ remaining))
    (chain : ImageParseWorldChain w20 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩, ⟨.value, .cconvertInt32 v2, w19, .ok v19, w20⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w20, .error .typeError, w20⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_20 io _ v18 v19 probe (by rfl) (by rfl) (allowed)
      have hnext : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w20 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w21, outcome, shaped⟩ :=
        protocols_parse_event_20 io _ v18 v19 current (by rfl) (by rfl) (order 20 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.pointer, .unsafeConvertPointer ⟨v18, v19⟩ v18, w20, outcome, w21⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          cases value with
          | rejected wrong => cases continued
          | accepted v20 =>
              have h20 : observe (ops.unsafeConvertPointer ⟨v18, v19⟩ v18) w20 = some (.ok (.accepted v20), w21) := by
                exact step
              exact protocols_parse_divergence_reverse_stage21 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19 w21 v20 h20
                rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage19 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (w19 : W) (v18 : V)
    (h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩] ++ remaining))
    (chain : ImageParseWorldChain w19 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩, ⟨.value, .cconvertPointer v6, w18, .ok v18, w19⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w19, .error .typeError, w19⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_19 io _ v2 probe (by rfl) (allowed)
      have hnext : observe (ops.cconvertInt32 v2) w19 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w19 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w20, outcome, shaped⟩ :=
        protocols_parse_event_19 io _ v2 current (by rfl) (order 19 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .cconvertInt32 v2, w19, outcome, w20⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v19 := value
          have h19 : observe (ops.cconvertInt32 v2) w19 = some (.ok v19, w20) := by
            exact step
          exact protocols_parse_divergence_reverse_stage20 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18 w20 v19 h19
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage18 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (w18 : W) (v17 : JuliaLean.Strings.JStr)
    (h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩] ++ remaining))
    (chain : ImageParseWorldChain w18 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩, ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, .ok v17, w18⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w18, .error .typeError, w18⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_18 io _ v6 probe (by rfl) (allowed)
      have hnext : observe (ops.cconvertPointer v6) w18 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w18 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w19, outcome, shaped⟩ :=
        protocols_parse_event_18 io _ v6 current (by rfl) (order 18 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .cconvertPointer v6, w18, outcome, w19⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v18 := value
          have h18 : observe (ops.cconvertPointer v6) w18 = some (.ok v18, w19) := by
            exact step
          exact protocols_parse_divergence_reverse_stage19 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17 w19 v18 h18
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage17 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (w17 : W) (v16 : JInt .i32)
    (h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩] ++ remaining))
    (chain : ImageParseWorldChain w17 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩, ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, .ok (.accepted v16), w17⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w17, .error .typeError, w17⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_17 io _ v13 v14 v15 v16 probe (by rfl) (by rfl) (by rfl) (by rfl) (allowed)
      have hnext : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w17 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w18, outcome, shaped⟩ :=
        protocols_parse_event_17 io _ v13 v14 v15 v16 current (by rfl) (by rfl) (by rfl) (by rfl) (order 17 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.nativeString, .featureBitsToString ⟨v13, v14⟩ v15 v16, w17, outcome, w18⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v17 := value
          have h17 : observe (ops.featureBitsToString ⟨v13, v14⟩ v15 v16) w17 = some (.ok v17, w18) := by
            exact step
          exact protocols_parse_divergence_reverse_stage18 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16 w18 v17 h17
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage16 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (w16 : W) (v15 : ImageBytePointer)
    (h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩] ++ remaining))
    (chain : ImageParseWorldChain w16 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩, ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, .ok (.accepted v15), w16⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w16, .error .typeError, w16⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_16 io _ v13 v14 probe (by rfl) (by rfl) (allowed)
      have hnext : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w16 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w17, outcome, shaped⟩ :=
        protocols_parse_event_16 io _ v13 v14 current (by rfl) (by rfl) (order 16 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.int32, .unsafeConvertInt32 ⟨v13, v14⟩ v14, w16, outcome, w17⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          cases value with
          | rejected wrong => cases continued
          | accepted v16 =>
              have h16 : observe (ops.unsafeConvertInt32 ⟨v13, v14⟩ v14) w16 = some (.ok (.accepted v16), w17) := by
                exact step
              exact protocols_parse_divergence_reverse_stage17 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15 w17 v16 h16
                rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage15 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (w15 : W) (v14 : V)
    (h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩] ++ remaining))
    (chain : ImageParseWorldChain w15 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩, ⟨.value, .cconvertInt32 v2, w14, .ok v14, w15⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w15, .error .typeError, w15⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_15 io _ v13 v14 probe (by rfl) (by rfl) (allowed)
      have hnext : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w15 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w16, outcome, shaped⟩ :=
        protocols_parse_event_15 io _ v13 v14 current (by rfl) (by rfl) (order 15 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.pointer, .unsafeConvertPointer ⟨v13, v14⟩ v13, w15, outcome, w16⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          cases value with
          | rejected wrong => cases continued
          | accepted v15 =>
              have h15 : observe (ops.unsafeConvertPointer ⟨v13, v14⟩ v13) w15 = some (.ok (.accepted v15), w16) := by
                exact step
              exact protocols_parse_divergence_reverse_stage16 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14 w16 v15 h15
                rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage14 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (w14 : W) (v13 : V)
    (h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩] ++ remaining))
    (chain : ImageParseWorldChain w14 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩, ⟨.value, .cconvertPointer v4, w13, .ok v13, w14⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w14, .error .typeError, w14⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_14 io _ v2 probe (by rfl) (allowed)
      have hnext : observe (ops.cconvertInt32 v2) w14 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w14 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w15, outcome, shaped⟩ :=
        protocols_parse_event_14 io _ v2 current (by rfl) (order 14 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .cconvertInt32 v2, w14, outcome, w15⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v14 := value
          have h14 : observe (ops.cconvertInt32 v2) w14 = some (.ok v14, w15) := by
            exact step
          exact protocols_parse_divergence_reverse_stage15 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13 w15 v14 h14
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage13 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (w13 : W) (v12 : V)
    (h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩] ++ remaining))
    (chain : ImageParseWorldChain w13 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩, ⟨.value, .constructString v11, w12, .ok v12, w13⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w13, .error .typeError, w13⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_13 io _ v4 probe (by rfl) (allowed)
      have hnext : observe (ops.cconvertPointer v4) w13 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w13 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w14, outcome, shaped⟩ :=
        protocols_parse_event_13 io _ v4 current (by rfl) (order 13 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .cconvertPointer v4, w13, outcome, w14⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v13 := value
          have h13 : observe (ops.cconvertPointer v4) w13 = some (.ok v13, w14) := by
            exact step
          exact protocols_parse_divergence_reverse_stage14 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12 w14 v13 h13
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage12 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (w12 : W) (v11 : V)
    (h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩] ++ remaining))
    (chain : ImageParseWorldChain w12 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩, ⟨.value, .readCount io v10, w11, .ok v11, w12⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w12, .error .typeError, w12⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_12 io _ v11 probe (by rfl) (allowed)
      have hnext : observe (ops.constructString v11) w12 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w12 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w13, outcome, shaped⟩ :=
        protocols_parse_event_12 io _ v11 current (by rfl) (order 12 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .constructString v11, w12, outcome, w13⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v12 := value
          have h12 : observe (ops.constructString v11) w12 = some (.ok v12, w13) := by
            exact step
          exact protocols_parse_divergence_reverse_stage13 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11 w13 v12 h12
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage11 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (w11 : W) (v10 : V)
    (h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩] ++ remaining))
    (chain : ImageParseWorldChain w11 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩, ⟨.value, .readInt32 io, w10, .ok v10, w11⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w11, .error .typeError, w11⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_11 io _ v10 probe (by rfl) (allowed)
      have hnext : observe (ops.readCount io v10) w11 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w11 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w12, outcome, shaped⟩ :=
        protocols_parse_event_11 io _ v10 current (by rfl) (order 11 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .readCount io v10, w11, outcome, w12⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v11 := value
          have h11 : observe (ops.readCount io v10) w11 = some (.ok v11, w12) := by
            exact step
          exact protocols_parse_divergence_reverse_stage12 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10 w12 v11 h11
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage10 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (w10 : W) (v9 : V)
    (h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩] ++ remaining))
    (chain : ImageParseWorldChain w10 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩, ⟨.value, .constructString v8, w9, .ok v9, w10⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w10, .error .typeError, w10⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_10 io _ probe (allowed)
      have hnext : observe (ops.readInt32 io) w10 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w10 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w11, outcome, shaped⟩ :=
        protocols_parse_event_10 io _ current (order 10 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .readInt32 io, w10, outcome, w11⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v10 := value
          have h10 : observe (ops.readInt32 io) w10 = some (.ok v10, w11) := by
            exact step
          exact protocols_parse_divergence_reverse_stage11 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9 w11 v10 h10
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage9 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (w9 : W) (v8 : V)
    (h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩] ++ remaining))
    (chain : ImageParseWorldChain w9 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩, ⟨.value, .readCount io v7, w8, .ok v8, w9⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w9, .error .typeError, w9⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_9 io _ v8 probe (by rfl) (allowed)
      have hnext : observe (ops.constructString v8) w9 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w9 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, h8, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w10, outcome, shaped⟩ :=
        protocols_parse_event_9 io _ v8 current (by rfl) (order 9 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .constructString v8, w9, outcome, w10⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v9 := value
          have h9 : observe (ops.constructString v8) w9 = some (.ok v9, w10) := by
            exact step
          exact protocols_parse_divergence_reverse_stage10 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8 w10 v9 h9
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage8 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (w8 : W) (v7 : V)
    (h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩] ++ remaining))
    (chain : ImageParseWorldChain w8 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩, ⟨.value, .readInt32 io, w7, .ok v7, w8⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w8, .error .typeError, w8⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_8 io _ v7 probe (by rfl) (allowed)
      have hnext : observe (ops.readCount io v7) w8 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w8 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, h7, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w9, outcome, shaped⟩ :=
        protocols_parse_event_8 io _ v7 current (by rfl) (order 8 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .readCount io v7, w8, outcome, w9⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v8 := value
          have h8 : observe (ops.readCount io v7) w8 = some (.ok v8, w9) := by
            exact step
          exact protocols_parse_divergence_reverse_stage9 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7 w9 v8 h8
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage7 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (w7 : W) (v6 : V)
    (h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩] ++ remaining))
    (chain : ImageParseWorldChain w7 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩, ⟨.value, .readCount io v5, w6, .ok v6, w7⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w7, .error .typeError, w7⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_7 io _ probe (allowed)
      have hnext : observe (ops.readInt32 io) w7 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w7 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, h6, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w8, outcome, shaped⟩ :=
        protocols_parse_event_7 io _ current (order 7 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .readInt32 io, w7, outcome, w8⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v7 := value
          have h7 : observe (ops.readInt32 io) w7 = some (.ok v7, w8) := by
            exact step
          exact protocols_parse_divergence_reverse_stage8 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6 w8 v7 h7
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage6 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (w6 : W) (v5 : V)
    (h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩] ++ remaining))
    (chain : ImageParseWorldChain w6 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, .ok v5, w6⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w6, .error .typeError, w6⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_6 io _ v5 probe (by rfl) (allowed)
      have hnext : observe (ops.readCount io v5) w6 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w6 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, h5, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w7, outcome, shaped⟩ :=
        protocols_parse_event_6 io _ v5 current (by rfl) (order 6 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .readCount io v5, w6, outcome, w7⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v6 := value
          have h6 : observe (ops.readCount io v5) w6 = some (.ok v6, w7) := by
            exact step
          exact protocols_parse_divergence_reverse_stage7 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5 w7 v6 h6
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage5 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (w5 : W) (v4 : V)
    (h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩] ++ remaining))
    (chain : ImageParseWorldChain w5 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩, ⟨.value, .readCount io v3, w4, .ok v4, w5⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w5, .error .typeError, w5⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_5 io _ v2 probe (by rfl) (allowed)
      have hnext : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w5 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, h4, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w6, outcome, shaped⟩ :=
        protocols_parse_event_5 io _ v2 current (by rfl) (order 5 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .multiply (JInt.lit .i64 8) v2, w5, outcome, w6⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v5 := value
          have h5 : observe (ops.multiply (JInt.lit .i64 8) v2) w5 = some (.ok v5, w6) := by
            exact step
          exact protocols_parse_divergence_reverse_stage6 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4 w6 v5 h5
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage4 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (w4 : W) (v3 : V)
    (h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩] ++ remaining))
    (chain : ImageParseWorldChain w4 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩, ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, .ok v3, w4⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w4, .error .typeError, w4⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_4 io _ v3 probe (by rfl) (allowed)
      have hnext : observe (ops.readCount io v3) w4 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w4 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, h3, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w5, outcome, shaped⟩ :=
        protocols_parse_event_4 io _ v3 current (by rfl) (order 4 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .readCount io v3, w4, outcome, w5⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v4 := value
          have h4 : observe (ops.readCount io v3) w4 = some (.ok v4, w5) := by
            exact step
          exact protocols_parse_divergence_reverse_stage5 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3 w5 v4 h4
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage3 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (w3 : W) (v2 : V)
    (h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩] ++ remaining))
    (chain : ImageParseWorldChain w3 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩, ⟨.value, .readInt32 io, w2, .ok v2, w3⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w3, .error .typeError, w3⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_3 io _ v2 probe (by rfl) (allowed)
      have hnext : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w3 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, h2, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w4, outcome, shaped⟩ :=
        protocols_parse_event_3 io _ v2 current (by rfl) (order 3 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .multiply (JInt.lit .i64 8) v2, w3, outcome, w4⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v3 := value
          have h3 : observe (ops.multiply (JInt.lit .i64 8) v2) w3 = some (.ok v3, w4) := by
            exact step
          exact protocols_parse_divergence_reverse_stage4 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2 w4 v3 h3
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage2 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (w2 : W) (v1 : V)
    (h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩] ++ remaining))
    (chain : ImageParseWorldChain w2 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩, ⟨.value, .readInt32 io, w1, .ok v1, w2⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w2, .error .typeError, w2⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_2 io _ probe (allowed)
      have hnext : observe (ops.readInt32 io) w2 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w2 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, h1, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w3, outcome, shaped⟩ :=
        protocols_parse_event_2 io _ current (order 2 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .readInt32 io, w2, outcome, w3⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v2 := value
          have h2 : observe (ops.readInt32 io) w2 = some (.ok v2, w3) := by
            exact step
          exact protocols_parse_divergence_reverse_stage3 ops io world w1 v0 h0 w2 v1 h1 w3 v2 h2
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage1 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (w1 : W) (v0 : V)
    (h0 : observe (ops.readInt32 io) world = some (.ok v0, w1))
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : (([⟨.value, .readInt32 io, world, .ok v0, w1⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩] ++ remaining))
    (chain : ImageParseWorldChain w1 middle remaining)
    (actual : ∀ event, event ∈ ([⟨.value, .readInt32 io, world, .ok v0, w1⟩] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([⟨.value, .readInt32 io, world, .ok v0, w1⟩] ++ remaining) (([⟨.value, .readInt32 io, world, .ok v0, w1⟩] : List (ImageParseEvent E W IO V R)) ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, w1, .error .typeError, w1⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_1 io _ probe (allowed)
      have hnext : observe (ops.readInt32 io) w1 = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) w1 = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, h0, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w2, outcome, shaped⟩ :=
        protocols_parse_event_1 io _ current (order 1 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .readInt32 io, w1, outcome, w2⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v1 := value
          have h1 : observe (ops.readInt32 io) w1 = some (.ok v1, w2) := by
            exact step
          exact protocols_parse_divergence_reverse_stage2 ops io world w1 v0 h0 w2 v1 h1
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse_stage0 {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W)
    (remaining : List (ImageParseEvent E W IO V R)) (middle : W)
    (kind : ImageParseKind) (request : ImageParseRequest IO V kind)
    (bound : ([] ++ remaining).length < 24)
    (order : ImageParseCallOrder io ([] ++ remaining))
    (chain : ImageParseWorldChain world middle remaining)
    (actual : ∀ event, event ∈ ([] ++ remaining) →
      ImageParseContinues event ∧
      observe (imageParseRequestAction ops event.request) event.before =
        some (event.outcome, event.after))
    (allowed : ImageParseRequestAllowed io ([] ++ remaining) ([] ++ remaining).length request)
    (divergent : observe (imageParseRequestAction ops request) middle = none) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  cases remaining with
  | nil =>
      have middleEq := protocols_parse_chain_nil chain
      subst middle
      let probe : ImageParseEvent E W IO V R :=
        ⟨kind, request, world, .error .typeError, world⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_parse_event_0 io _ probe (allowed)
      have hnext : observe (ops.readInt32 io) world = none := by
        have transported := congrArg
          (fun event : ImageParseEvent E W IO V R =>
            observe (imageParseRequestAction ops event.request) world = none) shaped
        exact Eq.mp transported divergent
      simp [parseImageTarget, imageFeatureBitsToString, protocols_parse_assert_accepted, protocols_parse_assert_rejected, observe_bind, observe_pure, observe_throw, hnext] <;> rfl
  | cons current rest =>
      obtain ⟨before, w1, outcome, shaped⟩ :=
        protocols_parse_event_0 io _ current (order 0 current (by rfl))
      subst current
      rcases protocols_parse_chain_cons chain with ⟨beforeEq, following⟩
      simp only [ImageParseEvent.before] at beforeEq
      subst before
      rcases actual ⟨.value, .readInt32 io, world, outcome, w1⟩ (by simp) with ⟨continued, step⟩
      cases outcome with
      | error error => cases continued
      | ok value =>
          let v0 := value
          have h0 : observe (ops.readInt32 io) world = some (.ok v0, w1) := by
            exact step
          exact protocols_parse_divergence_reverse_stage1 ops io world w1 v0 h0
            rest middle kind request bound order following actual allowed divergent

private theorem protocols_parse_divergence_reverse {E W IO V R : Type}
    (ops : ParseImageTargetOps (ObservationM (Sum JuliaLean.base.abstractarray.ArrayError E) W) IO V R)
    (io : IO) (world : W) (witness : ImageParseDivergence ops io world) :
    observe (parseImageTarget (E := E) ops io) world = none := by
  rcases witness with ⟨events, middle, kind, request,
    ⟨bound, order, chain, actual⟩, allowed, divergent⟩
  exact protocols_parse_divergence_reverse_stage0 ops io world events middle kind request
    bound order chain actual allowed divergent


theorem ParseImageTargetCorrect_proven : ParseImageTargetCorrect := by
  intro E W IO V R ops io world
  refine ⟨protocols_parse_erasure ops io world, ?_, ?_⟩
  · intro result finalWorld events observed
    exact protocols_parse_terminal ops io world result finalWorld events observed
  · exact ⟨protocols_parse_divergence_forward ops io world,
      protocols_parse_divergence_reverse ops io world⟩

theorem ParseImageTargetCorrectReasonable_proven : ParseImageTargetCorrectReasonable :=
  ParseImageTargetCorrectReasonable_weaken ParseImageTargetCorrect_proven

end JuliaLean.Proofs.base.loading.Models2Group4
