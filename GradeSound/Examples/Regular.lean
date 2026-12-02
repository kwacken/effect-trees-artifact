-- Ex. 3.9: regular languages of operations as grades, over a single grade type
import GradeSound.TraceBound
import GradeSound.Model.Lang

open TPoMonoid TKA

namespace Regular

inductive RegExp (O : Type) where
  | zero
  | one
  | letter (o : O)
  | plus (r s : RegExp O)
  | seq (r s : RegExp O)
  | star (r : RegExp O)

def RegExp.lang : RegExp O → List O → Prop
  | zero,     _ => False
  | one,      w => w = []
  | letter o, w => w = [o]
  | plus r s, w => r.lang w ∨ s.lang w
  | seq r s,  w => ∃ u v, r.lang u ∧ s.lang v ∧ u ++ v = w
  | star r,   w => Star r.lang w

inductive Single (O : Type) where
  | pt

abbrev Letters (O : Type) : Ops O (Single O) := ⟨fun _ => .pt, fun _ => .pt⟩

abbrev Lang (O : Type) : TKA (Single O) := (Typing.ofOps (Letters O)).lang

variable {O : Type} {κ₁ κ₂ : Single O}

def IsRegular (L : TLang (Typing.ofOps (Letters O)) κ₁ κ₂) : Prop := ∃ r : RegExp O, L.mem = r.lang

instance : TKA (Single O) where
  Gr κ₁ κ₂       := {L : TLang (Typing.ofOps (Letters O)) κ₁ κ₂ // IsRegular L}
  le L M         := (Lang O).le L.1 M.1
  seq L M        := ⟨(Lang O).seq L.1 M.1, let ⟨r, hr⟩ := L.2; let ⟨s, hs⟩ := M.2; ⟨.seq r s, by
                      funext w; simp only [RegExp.lang, ← hr, ← hs]; rfl⟩⟩
  one _          := ⟨(Lang O).one _, ⟨.one, rfl⟩⟩
  zero           := ⟨(Lang O).zero, ⟨.zero, rfl⟩⟩
  union L M      := ⟨(Lang O).union L.1 M.1, let ⟨r, hr⟩ := L.2; let ⟨s, hs⟩ := M.2; ⟨.plus r s, by
                      funext w; simp only [RegExp.lang, ← hr, ← hs]; rfl⟩⟩
  star L         := ⟨(Lang O).star L.1, let ⟨r, hr⟩ := L.2; ⟨.star r, by
                      funext w; simp only [RegExp.lang, ← hr]; rfl⟩⟩
  le_refl        := (Lang O).le_refl
  le_trans       := (Lang O).le_trans
  le_anti h₁ h₂  := Subtype.ext ((Lang O).le_anti h₁ h₂)
  assoc          := Subtype.ext (Lang O).assoc
  unitL          := Subtype.ext (Lang O).unitL
  unitR          := Subtype.ext (Lang O).unitR
  monoL          := (Lang O).monoL
  monoR          := (Lang O).monoR
  zero_le        := (Lang O).zero_le
  seq_zero       := Subtype.ext (Lang O).seq_zero
  zero_seq       := Subtype.ext (Lang O).zero_seq
  le_union_left  := (Lang O).le_union_left
  le_union_right := (Lang O).le_union_right
  union_le       := (Lang O).union_le
  seq_union      := (Lang O).seq_union
  union_seq      := (Lang O).union_seq
  one_le_star    := (Lang O).one_le_star
  seq_star_le    := (Lang O).seq_star_le
  star_ind       := (Lang O).star_ind
  star_ind_r     := (Lang O).star_ind_r

instance : Membership (List O) (κ₁ ⇝ κ₂) := ⟨fun e w => e.1.mem w⟩

abbrev Words (O : Type) : Sig O (Single O) := ⟨Letters O, fun o => ⟨TLang.letter (Letters O) o, ⟨.letter o, rfl⟩⟩⟩

theorem gr_letter (o : O) : u ∈ (Words O).gr o ↔ u = [o] := .rfl

theorem gr_word : (v : Word (Letters O) κ₁ κ₂) → (u ∈ v.gr (S := Words O) ↔ u = v.toList)
  | .nil => .rfl
  | .cons o v => by
    show (∃ a b, a = [o] ∧ b ∈ v.gr (S := Words O) ∧ a ++ b = u) ↔ u = o :: v.toList
    simp only [gr_word v]
    exact ⟨fun ⟨_, _, ha, hb, h⟩ => by subst ha hb; exact h.symm, fun h => ⟨_, _, rfl, rfl, h.symm⟩⟩

local notation:50 "gr " w:max " ∙ " e':max " ≤ " e:51 => Sig.GrSeqLe (Words _) w e' e

variable {P : GrType (Single O)} {e : κ₁ ⇝ κ₂} {w : List O} {L : Leaf P κ₂}

theorem remaining_in_derivative (t : FreeE (Words O) P e) (h : (w, L) ∈ Tr ⌊t⌋) : ∀ v ∈ L.e, w ++ v ∈ e := by
  obtain ⟨u, rfl, hle⟩ := (tree_bound t h).1
  exact fun v hv => hle _ ⟨_, _, (gr_word u).2 rfl, hv, rfl⟩

theorem finished_in_grade (t : FreeE (Words O) P e) (h : (w, L) ∈ Tr ⌊t⌋) (hL : [] ∈ L.e) : w ∈ e := by
  obtain ⟨u, rfl, hle⟩ := (tree_bound t h).2 (.intro fun v hv => by subst hv; exact hL)
  exact hle _ ((gr_word u).2 rfl)

theorem empty_remaining {κ : Single O} (u : Word (Letters O) κ₁ κ) (e : κ₁ ⇝ κ₂) : u.gr (S := Words O) ∙ 0 ≤ e := by
  rw [seq_zero]; exact zero_le

end Regular
