import JuliaLean.base.precompilation
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.precompilation.CacheContracts

open JuliaLean JuliaLean.base JuliaLean.base.precompilation JuliaLean.Reasonable JuliaLean.Registry
open JuliaLean.base.locks_mt (M)
open JuliaLean.base.loading.Models1Group10

/-- Failure to acquire the cache lock aborts before reading the per-session set
or asking Loading to verify either cache file. -/
def CacheVerificationLockFailure : Prop :=
  ∀ (W Lock Task Queue Spin Entry Slot Source Token LockState Value X Y E D CI CF V Stream : Type)
    (n : Nat)
    (r : lock.Runtime PError (CacheWorld Lock W) Lock Task Queue Spin Entry Slot Source Token LockState Value)
    (setOps : JuliaLean.base.set.DictRuntime Bytes)
    (liftSet : {A : Type} → JuliaLean.base.set.Result A → M PError (CacheWorld Lock W) A)
    (o : loading.LOps X Y (ChecksumExternalError E) D CI CF V)
    (ops : loading.CacheIOOps o Stream) (log : ChecksumLogging o n)
    (candidates : loading.CacheCandidateOps o)
    (carrier : JuliaLean.base.set.DictRuntime ChecksumKey) (tupleCarrier : tuple.Ops FileIdentity)
    (layout : ChecksumKeyLayout)
    (liftLoading : {A : Type} → ChecksumM o n A → M PError (CacheWorld Lock W) A)
    (path : Strings.JStr) before err after,
    lock.lock r before.1.lock .default before = some (.error (err, after)) →
    checked_now_native r setOps liftSet o ops log candidates carrier tupleCarrier layout liftLoading path before =
      some (.error (err, after))

theorem cacheVerificationLock_proven : CacheVerificationLockFailure := by
  intro W Lock Task Queue Spin Entry Slot Source Token LockState Value X Y E D CI CF V Stream
    n r setOps liftSet o ops log candidates carrier tupleCarrier layout liftLoading path before err after failed
  simp [checked_now_native, lock.lockReentrantBody, Bind.bind, JuliaLean.base.locks_mt.instMonadM, failed]

def CacheSnapshotLockFailure : Prop :=
  ∀ (W Lock Task Queue Spin Entry Slot Source Token LockState Value : Type)
    (r : lock.Runtime PError (CacheWorld Lock W) Lock Task Queue Spin Entry Slot Source Token LockState Value)
    (liftDict : {A : Type} → dict.DictResult A → M PError (CacheWorld Lock W) A)
    check before err after,
    lock.lock r before.1.lock .default before = some (.error (err, after)) →
    preresolved_snapshot_native r liftDict check before = some (.error (err, after))

theorem cacheSnapshotLock_proven : CacheSnapshotLockFailure := by
  intro W Lock Task Queue Spin Entry Slot Source Token LockState Value r liftDict check before err after failed
  simp [preresolved_snapshot_native, lock.lockReentrantBody, Bind.bind,
    JuliaLean.base.locks_mt.instMonadM, failed]

def entries : List Entry := [
  { id := "precompilation-cache-verify-lock-error", juliaFile := "base/precompilation.jl"
    juliaFns := ["checked_now!"]
    statement := "A session lock error stops cache verification before inspecting the unverified set or validating cache files."
    source := "base/precompilation.jl:1199-1204", status := .proven
    prop := ``CacheVerificationLockFailure, thm := some ``cacheVerificationLock_proven },
  { id := "precompilation-cache-snapshot-lock-error", juliaFile := "base/precompilation.jl"
    juliaFns := ["preresolved_snapshot"]
    statement := "A session lock error stops cache snapshot construction before capturing or checking paths."
    source := "base/precompilation.jl:1193-1196", status := .proven
    prop := ``CacheSnapshotLockFailure, thm := some ``cacheSnapshotLock_proven }
]

end JuliaLean.Proofs.base.precompilation.CacheContracts
