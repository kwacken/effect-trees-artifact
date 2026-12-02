-- The `grade` tactic: inequations of grades in a typed Kleene algebra
import Lean.Meta.Tactic.Simp.RegisterCommand
import GradeSound.Algebra.Kleene

register_simp_attr grade_simp

open TPoMonoid TKA

syntax "grade" : tactic
syntax "grade_step" num : tactic
syntax "grade_norm" : tactic

macro_rules
  | `(tactic| grade_norm) =>
    `(tactic| ((try simp only [grade_simp, Kleene.plus]); repeat (first | erw [assoc] | erw [unitL] | erw [unitR])))

macro_rules
  | `(tactic| grade) => `(tactic| grade_norm <;> grade_step 8)

macro_rules
  | `(tactic| grade_step 0) => `(tactic| fail "grade: no derivation found")
  | `(tactic| grade_step $n) => do
    let m := Lean.Syntax.mkNumLit (toString (n.getNat - 1))
    `(tactic| first
      | exact le_refl
      | (refine union_le ?_ ?_) <;> grade_step $m
      | (refine le_trans seq_union ?_); grade_norm; grade_step $m
      | (refine le_trans union_seq ?_); grade_norm; grade_step $m
      | (refine monoL ?_); grade_step $m
      | (refine le_trans ?_ le_union_left); grade_step $m
      | (refine le_trans ?_ le_union_right); grade_step $m
      | (refine le_trans ?_ (monoR le_union_left)); grade_norm; grade_step $m
      | (refine le_trans ?_ (monoR le_union_right)); grade_norm; grade_step $m
      | (refine le_trans ?_ star_unfold); grade_norm; grade_step $m
      | (refine le_trans ?_ (monoR star_unfold)); grade_norm; grade_step $m)
