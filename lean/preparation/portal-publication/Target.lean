import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Minimal

/-- The nonnegative-base kth powers in the additive group of integers. -/
def Hooshmand324i.powers (k : ℕ) : Set ℤ :=
  Set.range fun n : ℕ => (n : ℤ) ^ k

/-- The translates A + b with b in B are pairwise disjoint. -/
def Hooshmand324i.packing (A B : Set ℤ) : Prop :=
  B.PairwiseDisjoint fun b => (fun a : ℤ => a + b) '' A

/-- In the additive group of integers, both sides have the same subfactor family. -/
def Hooshmand324i.indexStable (A : Set ℤ) : Prop :=
  ∀ ⦃B C : Set ℤ⦄, Maximal (Hooshmand324i.packing A) B →
    Maximal (Hooshmand324i.packing A) C → Nonempty (B ≃ C)

/-- The affirmative assertion for the exponents left by Lemma 3.23(b). -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 3 ≤ k → Hooshmand324i.indexStable (Hooshmand324i.powers k)
