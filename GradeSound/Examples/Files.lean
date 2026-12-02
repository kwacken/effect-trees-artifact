-- §2 and §8.2: files
import GradeSound.Model.Lang
import GradeSound.Utils.Surface
import GradeSound.Utils.Show

open TPoMonoid TKA

namespace FileIO

inductive File where
  | closed
  | «open»

inductive Op where
  | «open»
  | read
  | print
  | close

instance : ToString Op where
  toString | .open => "open" | .read => "read" | .print => "print" | .close => "close"

abbrev Handle : Ops Op File where
  dom | .open => .closed | _ => .open
  cod | .close => .closed | _ => .open

instance : TKA File := (Typing.ofOps Handle).lang

abbrev Files : Sig Op File := ⟨Handle, TLang.letter Handle⟩

abbrev gr (o : Op) := Files.gr o

@[grade_simp] def r : (.open : File) ⇝ .open := (gr .read ∙ gr .print)⋆ ∙ gr .read

theorem Word.mem_gr : (v : Word Handle κ₁ κ₂) → (Word.gr (S := Files) v).mem v.toList
  | .nil => rfl
  | .cons _ v => ⟨_, _, rfl, Word.mem_gr v, rfl⟩

---------------------------------------- §2: λG ----------------------------------------

namespace Monadic

open GPCF MPCF

def drain : Files ⨟ • ⊢ .mon r .nat := ⟪
  fix r. x ← op Op.read; ifz x then ret 0 else (op Op.print x; r) ⟫

def cat : Files ⨟ • ⊢ .mon (gr .open ∙ r ∙ gr .close) .nat := ⟪
  op Op.open; drain; op Op.close ⟫

#eval tree 8 [0, 2] cat

variable {w : List Op} {L : Op ⨟ • ⊢ .mon .nat}

theorem cat_safe (h : (w, L) ∈ Tr (I^n ⌊cat⌋)) : ∃ s, Handle.Runs .closed w s := by
  obtain ⟨_, -, -, ⟨v, hv, -⟩, -⟩ := (grade_soundness cat h).1
  exact ⟨_, v, hv⟩

theorem cat_finished (h : (w, L) ∈ Tr (I^n ⌊cat⌋)) (hL : L.Value) : (gr .open ∙ r ∙ gr .close).mem w := by
  obtain ⟨v, rfl, hle⟩ := (grade_soundness cat h).2 hL
  exact hle _ (Word.mem_gr v)

end Monadic

---------------------------------------- §8.2: λE ----------------------------------------

namespace Effectful

open EPCF VPCF

def drain {κ : File} : Files ⨟ • ⊢ (.nat ⇒[r] .nat) ! (1 : κ ⇝ κ) := ⟪
  fix f x. y ← op Op.read; ifz y then 0 else (op Op.print y; f x) ⟫

def withFile {κ κ' : File} {e : (.open : File) ⇝ .open} :
    Files ⨟ • ⊢ ((.nat ⇒[e] .nat) ⇒[(1 : κ' ⇝ κ')] (.nat ⇒[gr .open ∙ e ∙ gr .close] .nat)) ! (1 : κ ⇝ κ) := ⟪
  λ f. λ x. op Op.open; y ← f x; op Op.close; y ⟫

def cat : Files ⨟ • ⊢ .nat ! (gr .open ∙ r ∙ gr .close) := ⟪ withFile drain 0 ⟫

#eval tree 12 [0, 2] cat

end Effectful

end FileIO
