import JuliaLean.base.loading

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAString

open JuliaLean
open JuliaLean.base.pointer (Byte ByteHeap)

def shaHeapWrite (heap : ByteHeap) (address : Nat) (value : Byte) : ByteHeap :=
  { heap with byteAt := fun location =>
      if location % 2 ^ 64 == address % 2 ^ 64 then value else heap.byteAt location }

private theorem shaHeapWriteRead (heap : ByteHeap) (address location : Nat) (value : Byte)
    (ha : address < 2 ^ 64) (hl : location < 2 ^ 64) :
    (shaHeapWrite heap address value).readByte location =
      if location = address then value else heap.readByte location := by
  change (if (location % 2 ^ 64) % 2 ^ 64 == address % 2 ^ 64
      then value else heap.byteAt (location % 2 ^ 64)) =
    (if location = address then value else heap.byteAt (location % 2 ^ 64))
  simp only [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt ha]
  by_cases he : location = address
  · simp only [he, beq_self_eq_true, if_true]
  · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, if_false, he] <;> rfl

def shaWriteAll (heap : ByteHeap) (address : Nat) : List UInt8 → ByteHeap
  | [] => heap
  | byte :: rest =>
      shaWriteAll (shaHeapWrite heap address (JInt.wrap .u8 (Int.ofNat byte.toNat)))
        (address + 1) rest

theorem shaWriteAllOutside (heap : ByteHeap) (address location : Nat)
    (bytes : List UInt8) (hfit : address + bytes.length < 2 ^ 64)
    (hl : location < 2 ^ 64)
    (houtside : location < address ∨ address + bytes.length ≤ location) :
    (shaWriteAll heap address bytes).readByte location = heap.readByte location := by
  induction bytes generalizing heap address with
  | nil => rfl
  | cons byte rest ih =>
      change (shaWriteAll
        (shaHeapWrite heap address (JInt.wrap .u8 (Int.ofNat byte.toNat)))
        (address + 1) rest).readByte location = _
      rw [ih _ _ (by simp only [List.length_cons] at hfit; omega) (by
        simp only [List.length_cons] at houtside
        omega)]
      rw [shaHeapWriteRead _ _ _ _ (by simp only [List.length_cons] at hfit; omega) hl]
      have hne : location ≠ address := by
        simp only [List.length_cons] at houtside
        omega
      rw [if_neg hne]

theorem shaWriteAllAt (heap : ByteHeap) (address index : Nat)
    (bytes : List UInt8) (byte : UInt8) (hfit : address + bytes.length < 2 ^ 64)
    (hbyte : bytes[index]? = some byte) :
    (shaWriteAll heap address bytes).readByte (address + index) =
      JInt.wrap .u8 (Int.ofNat byte.toNat) := by
  induction bytes generalizing heap address index with
  | nil => simp at hbyte
  | cons first rest ih =>
      cases index with
      | zero =>
          have he : first = byte := Option.some.inj hbyte
          subst first
          change (shaWriteAll
            (shaHeapWrite heap address (JInt.wrap .u8 (Int.ofNat byte.toNat)))
            (address + 1) rest).readByte address = _
          rw [shaWriteAllOutside _ _ _ _
            (by simp only [List.length_cons] at hfit; omega)
            (by simp only [List.length_cons] at hfit; omega) (Or.inl (by omega))]
          rw [shaHeapWriteRead _ _ _ _
            (by simp only [List.length_cons] at hfit; omega)
            (by simp only [List.length_cons] at hfit; omega), if_pos rfl]
      | succ index =>
          have hrest : rest[index]? = some byte := hbyte
          have step := ih
            (shaHeapWrite heap address (JInt.wrap .u8 (Int.ofNat first.toNat)))
            (address + 1) index (by simp only [List.length_cons] at hfit; omega) hrest
          simpa only [shaWriteAll, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using step

theorem shaCopiedByte (byte : UInt8) :
    UInt8.ofNat (JInt.wrap .u8 (Int.ofNat byte.toNat)).val.toNat = byte := by
  have hb : byte.toNat < 256 := byte.toNat_lt
  apply UInt8.toNat_inj.mp
  change ((Int.ofNat byte.toNat % (256 : Int)).toNat % 256) = byte.toNat
  have hmod : Int.ofNat byte.toNat % (256 : Int) = Int.ofNat byte.toNat :=
    Int.emod_eq_of_lt (Int.ofNat_zero_le _) (Int.ofNat_lt.mpr hb)
  rw [hmod]
  exact Nat.mod_eq_of_lt hb

end JuliaLean.Proofs.base.loading.Models1Group9.SHAString
