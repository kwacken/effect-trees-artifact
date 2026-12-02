-- §7.1: lock discipline
import GradeSound.Model.Lang
import GradeSound.Utils.Surface
import GradeSound.Utils.Show

open GPCF MPCF TPoMonoid TKA

namespace Locks

structure Held where
  locks  : List Nat
  sorted : locks.Pairwise (· < ·)

instance : EmptyCollection Held := ⟨⟨[], .nil⟩⟩
instance : Membership Nat Held := ⟨fun H ℓ => ℓ ∈ H.locks⟩
instance (ℓ : Nat) (H : Held) : Decidable (ℓ ∈ H) := inferInstanceAs (Decidable (ℓ ∈ H.locks))
instance (ℓ : Nat) (H : Held) : Decidable (∀ x ∈ H, x < ℓ) := inferInstanceAs (Decidable (∀ x ∈ H.locks, x < ℓ))

def Held.add (H : Held) (ℓ : Nat) (h : ∀ x ∈ H, x < ℓ) : Held :=
  ⟨H.locks ++ [ℓ], List.pairwise_append.2 ⟨H.sorted, List.pairwise_singleton _ _,
    fun _ ha _ hb => List.eq_of_mem_singleton hb ▸ h _ ha⟩⟩

def Held.erase (H : Held) (ℓ : Nat) : Held := ⟨H.locks.erase ℓ, H.sorted.sublist (List.erase_sublist ..)⟩

inductive Op where
  | acq (ℓ : Nat) (H : Held) (h : ∀ x ∈ H, x < ℓ)
  | rel (ℓ : Nat) (H : Held) (h : ℓ ∈ H)
  | other (name : String) (H : Held)

instance : ToString Op where
  toString | .acq ℓ _ _ => s!"acq{ℓ}" | .rel ℓ _ _ => s!"rel{ℓ}" | .other name _ => name

abbrev Discipline : Ops Op Held where
  dom | .acq _ H _ => H | .rel _ H _ => H | .other _ H => H
  cod | .acq ℓ H h => H.add ℓ h | .rel ℓ H _ => H.erase ℓ | .other _ H => H

instance : TKA Held := (Typing.ofOps Discipline).lang

abbrev Bank : Sig Op Held := ⟨Discipline, TLang.letter Discipline⟩

abbrev acq (ℓ : Nat) {H : Held} (h : ∀ x ∈ H, x < ℓ := by all_goals decide) : Op := .acq ℓ H h
abbrev rel (ℓ : Nat) {H : Held} (h : ℓ ∈ H := by all_goals decide) : Op := .rel ℓ H h
abbrev debit {H : Held} : Op := .other "debit" H
abbrev credit {H : Held} : Op := .other "credit" H

abbrev gr (o : Op) := Bank.gr o

---------------------------------------- Terms ----------------------------------------

@[grade_simp] def t : (∅ : Held) ⇝ ∅ :=
  gr (acq 1) ∙ gr (acq 2) ∙ gr debit ∙ gr credit ∙ gr (rel 1) ∙ gr (rel 2)

def transfer : Bank ⨟ • ⊢ .mon t .nat := ⟪
  x ← op (acq 1); op (acq 2); op debit; op credit; op (rel 1); op (rel 2); ret x ⟫

def teller : Bank ⨟ • ⊢ .mon t⁺ .nat := ⟪
  fix r. x ← transfer; ifz x then ret 0 else r ⟫

theorem no_acq_1_holding_2 (H : Held) (h : 2 ∈ H) : ¬ ∀ x ∈ H, x < 1 := fun h' => by have := h' 2 h; omega

---------------------------------------- Running ----------------------------------------

abbrev L := StateT (Held × Nat) Option

def run (act : String → Nat → Nat → Nat × Nat) : Op → Nat → L Nat
  | .acq ℓ _ _, _ => fun (H, k) => if h : ∀ x ∈ H, x < ℓ then some (k, H.add ℓ h, k - 1) else none
  | .rel ℓ _ _, _ => fun (H, k) => if ℓ ∈ H then some (0, H.erase ℓ, k) else none
  | .other name _, n => fun (H, k) => some ((act name n k).1, H, (act name n k).2)

def bank : String → Nat → Nat → Nat × Nat := fun _ _ k => (0, k)

variable {act : String → Nat → Nat → Nat × Nat}

theorem run_dom (o : Op) (n k : Nat) :
    ∃ m k', run act o n (Discipline.dom o, k) = some (m, Discipline.cod o, k') := by
  cases o with
  | acq ℓ H h => exact ⟨k, k - 1, by simp only [run, dif_pos h]⟩
  | rel ℓ H h => exact ⟨0, k, by simp only [run, if_pos h]⟩
  | other name H => exact ⟨_, _, rfl⟩

theorem safe (t : Free Op A) (ht : ∀ {w a}, (w, a) ∈ Tr t → ∃ H', Discipline.Runs H w H') (k : Nat) :
    t.init (run act) (H, k) ≠ none := by
  induction t generalizing H k with
  | leaf a => exact nofun
  | node o n c ih =>
    obtain ⟨w, a, hw⟩ := (c 0).exists_trace
    obtain ⟨_, v, hv⟩ := ht (.nodeTr hw)
    obtain ⟨hdom, -⟩ := v.cons_inv hv
    subst hdom
    obtain ⟨m, k', hrun⟩ := run_dom (act := act) o n k
    show (run act o n >>= fun m => (c m).init (run act)) (Discipline.dom o, k) ≠ none
    simp only [bind, StateT.bind, hrun]
    refine ih m (fun h => ?_) k'
    obtain ⟨_, v, hv⟩ := ht (.nodeTr h)
    obtain ⟨v', hv'⟩ := (v.cons_inv hv).2
    exact ⟨_, v', hv'⟩

variable {τ : GPCF.Ty Held} {H H' : Held} {e : H ⇝ H'} {w : List Op} {L : Op ⨟ • ⊢ .mon ⌊τ⌋}

theorem lock_safety (M : Bank ⨟ • ⊢ .mon e τ) (n k : Nat) : (I^n ⌊M⌋).init (run act) (H, k) ≠ none := by
  refine safe _ (fun h => ?_) k
  obtain ⟨_, -, -, ⟨v, hv, -⟩, -⟩ := (grade_soundness M h).1
  exact ⟨_, v, hv⟩

theorem teller_safe (n k : Nat) : (I^n ⌊teller⌋).init (run bank) (∅, k) ≠ none := lock_safety teller n k

theorem releases (M : Bank ⨟ • ⊢ .mon e τ) (h : (w, L) ∈ Tr (I^n ⌊M⌋)) (hL : L.Value) :
    Discipline.Runs H w H' :=
  let ⟨v, hv, _⟩ := (grade_soundness M h).2 hL
  ⟨v, hv⟩

end Locks
