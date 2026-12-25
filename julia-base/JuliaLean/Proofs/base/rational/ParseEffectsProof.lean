import JuliaLean.Proofs.base.rational.ArrayAndIoEffects

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray.Models1Group1

local macro "finish_parse_effects" : tactic =>
  `(tactic| (
    simp +decide [parseRationalValue, observeRationalParseCalls, recordRationalParseCall,
      rememberRationalParseCondition, assertType, bind, EStateM.bind, pure, EStateM.pure,
      throw, throwThe, MonadExceptOf.throw, EStateM.throw, RationalParseOrderInvariant,
      RationalParseArgumentInvariant, RationalParseCompleted, RationalParseFailureInvariant,
      List.count_cons, *]
    all_goals repeat' apply And.intro
    all_goals first
      | (intro before after h; replace h := h.symm
         rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ |
           ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
           simp_all +decide [List.count_cons])
      | (first | rfl | exact ⟨_, rfl⟩)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem rationalParseEffects_proven : RationalParseEffects := by
  intro World Target Text Parts Length Piece Chopped OriginalValue PieceValue ChoppedValue
    NotOne NotSlash R ops target text initial
  cases hsplit : ops.split text '/' (JInt.lit .i64 2) initial with
  | error => finish_parse_effects
  | ok parts w1 =>
    cases hlength : ops.length parts w1 with
    | error => finish_parse_effects
    | ok len w2 =>
      cases hisone : ops.isone len w2 with
      | error => finish_parse_effects
      | ok one w3 =>
        cases one with
        | rejected => finish_parse_effects
        | accepted one =>
          cases one with
          | true =>
            cases horiginal : ops.parseOriginal target text w3 with
            | error => finish_parse_effects
            | ok value w4 =>
              cases hconstruct : ops.constructTyped target value w4 <;> finish_parse_effects
          | false =>
            cases hindex1 : ops.getindex .inbounds parts (JInt.lit .i64 1) w3 with
            | error => finish_parse_effects
            | ok numerator w4 =>
              cases hindex2 : ops.getindex .inbounds parts (JInt.lit .i64 2) w4 with
              | error => finish_parse_effects
              | ok denominator w5 =>
                cases hstartswith : ops.startswith denominator '/' w5 with
                | error => finish_parse_effects
                | ok slash w6 =>
                  cases slash with
                  | rejected => finish_parse_effects
                  | accepted slash =>
                    cases slash with
                    | false =>
                      cases hnum : ops.parsePiece target numerator w6 with
                      | error => finish_parse_effects
                      | ok n w7 =>
                        cases hden : ops.parsePiece target denominator w7 with
                        | error => finish_parse_effects
                        | ok d w8 =>
                          cases hdivide : ops.divideOriginal n d w8 <;> finish_parse_effects
                    | true =>
                      cases hchop : ops.chop denominator (JInt.lit .i64 1) (JInt.lit .i64 0) w6 with
                      | error => finish_parse_effects
                      | ok chopped w7 =>
                        cases hnum : ops.parsePiece target numerator w7 with
                        | error => finish_parse_effects
                        | ok n w8 =>
                          cases hden : ops.parseChopped target chopped w8 with
                          | error => finish_parse_effects
                          | ok d w9 =>
                            cases hdivide : ops.divideChopped n d w9 <;> finish_parse_effects

def RationalParseEffectsReasonable : Prop := RationalParseEffects

theorem RationalParseEffectsReasonable_weaken :
    RationalParseEffects → RationalParseEffectsReasonable := id

theorem rationalParseEffectsReasonable_proven : RationalParseEffectsReasonable :=
  rationalParseEffects_proven

end JuliaLean.Proofs.base.rational.Models2Group10
