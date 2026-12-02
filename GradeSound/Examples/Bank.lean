-- §7.2: the bank, with balances as the state
import GradeSound.Examples.Triples
import GradeSound.Utils.Surface
import GradeSound.Lang.Ops

open GPCF MPCF TPoMonoid TKA Triples

namespace Bank

abbrev S := Int × Int

def P (m : Int) : S → Prop := fun s => s.1 + s.2 = m

inductive Cmd where
  | debit
  | credit

def Cmd.rel : Cmd → S → S → Prop
  | .debit,  s, s' => s' = (s.1 - 1, s.2)
  | .credit, s, s' => s' = (s.1, s.2 + 1)

def Cmd.run : Cmd → Nat → StateM S Nat
  | .debit, _  => fun (a, b) => ((a - 1).toNat, (a - 1, b))
  | .credit, _ => fun (a, b) => (0, (a, b + 1))

def Commands : Triples.Commands S := ⟨Cmd, Cmd.rel, Cmd.run, by intro c _ _; cases c <;> rfl⟩

abbrev Op := Triples.Op Commands

abbrev Balances : Sig Op (S → Prop) := Copies Commands

abbrev debit {m : Int} : Op :=
  .cmd .debit (P m) (P (m - 1)) fun h e => by simp only [Commands, Cmd.rel] at e; subst e; simp only [P] at *; omega
abbrev credit {m : Int} : Op :=
  .cmd .credit (P (m - 1)) (P m) fun h e => by simp only [Commands, Cmd.rel] at e; subst e; simp only [P] at *; omega

abbrev gr (o : Op) := Balances.gr o

---------------------------------------- Terms ----------------------------------------

@[grade_simp] def dc (n : Int) := gr (debit (m := n)) ∙ gr (credit (m := n))

def mover (n : Int) : Balances ⨟ • ⊢ .mon (dc n)⁺ .nat := ⟪
  fix r. x ← op debit; op credit; ifz x then ret 0 else r ⟫

---------------------------------------- Running ----------------------------------------

variable {L : Op ⨟ • ⊢ .mon .nat}

theorem mover_total (hs : P n s) (h : (I^k ⌊mover n⌋).init run s = (L, s')) (hL : L.Value) : P n s' :=
  partial_correctness _ hs h hL

theorem mover_ops : ⌊mover n⌋.Ops (fun o => o = debit (m := n) ∨ o = credit (m := n)) := by
  simp [mover, Tm.ifzJ, Tm.erase, Tm.Ops]

theorem word_total : (v : Word Balances.toOps κ₁ κ₂) → (∀ o ∈ v.toList, o = debit (m := n) ∨ o = credit (m := n)) →
    κ₁ = P n ∨ κ₁ = P (n - 1) → κ₂ = P n ∨ κ₂ = P (n - 1)
  | .nil, _, h => h
  | .cons o v, ho, _ =>
    word_total v (fun o' h => ho o' (.tail _ h)) (by rcases ho o (.head _) with rfl | rfl <;> simp [Op.post])

theorem mover_in_flight (hs : P n s) (h : (I^k ⌊mover n⌋).init run s = (L, s')) : P n s' ∨ P (n - 1) s' := by
  obtain ⟨w, hw, hr⟩ := run_trace _ h
  obtain ⟨_, -, -, ⟨v, rfl, -⟩, -⟩ := (grade_soundness (mover n) hw).1
  have h' := v.gr.ok hs (word_relates v hr)
  rcases word_total v (trace_ops mover_ops hw) (.inl rfl) with h₁ | h₁
  · exact .inl (h₁ ▸ h')
  · exact .inr (h₁ ▸ h')

end Bank
