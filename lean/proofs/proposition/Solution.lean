import Target
import Mathlib.Tactic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.Prod

open Hooshmand324i

/-- Additive specialization of the covering direction of equation (1).
The insertion argument is also used by `rightSubfactor_iff_direct_and_cover`
in the fixed TrureTuring HooshmandG2Forward module. -/
private theorem difference_cover {A B : Set ℤ}
    (hA : A.Nonempty) (hB : Maximal (packing A) B) (z : ℤ) :
    ∃ b ∈ B, ∃ a ∈ A, ∃ c ∈ A, z = a - c + b := by
  by_contra! missed
  have extend : packing A (insert z B) := by
    intro x hx y hy hne
    change Disjoint ((fun a : ℤ => a + x) '' A) ((fun a : ℤ => a + y) '' A)
    rw [Set.disjoint_left]
    rintro w ⟨a, ha, haw⟩ ⟨c, hc, hcw⟩
    change a + x = w at haw
    change c + y = w at hcw
    have heq : c + y = a + x := hcw.trans haw.symm
    rcases Set.mem_insert_iff.mp hx with hxz | hx
    · rcases Set.mem_insert_iff.mp hy with hyz | hy
      · exact hne (hxz.trans hyz.symm)
      · rw [hxz] at heq
        exact missed y hy c hc a ha (by omega)
    · rcases Set.mem_insert_iff.mp hy with hyz | hy
      · rw [hyz] at heq
        exact missed x hx a ha c hc (by omega)
      · exact Set.disjoint_left.mp (hB.prop hx hy hne) ⟨a, ha, haw⟩ ⟨c, hc, hcw⟩
  have hz : z ∈ B := hB.le_of_ge extend (Set.subset_insert z B) (Set.mem_insert z B)
  obtain ⟨a, ha⟩ := hA
  exact missed z hz a ha a ha (by omega)

/-- A positive power difference grows at least as fast as the corresponding cube difference. -/
private theorem cube_le_power_difference {m n k : ℕ} (hmn : n ≤ m) (hm : 1 ≤ m)
    (hk : 3 ≤ k) :
    (m : ℤ)^3 - (n : ℤ)^3 ≤ (m : ℤ)^k - (n : ℤ)^k := by
  have hn₀ : (0 : ℤ) ≤ n := by positivity
  have hmn' : (n : ℤ) ≤ m := by exact_mod_cast hmn
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hdiff : 0 ≤ (m : ℤ)^k - (n : ℤ)^k :=
      sub_nonneg.mpr (pow_le_pow_left₀ hn₀ hmn' k)
    have hstep : (m : ℤ)^k - (n : ℤ)^k ≤
        (m : ℤ) * ((m : ℤ)^k - (n : ℤ)^k) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm' hdiff
    have hrest : 0 ≤ ((m : ℤ) - n) * (n : ℤ)^k :=
      mul_nonneg (sub_nonneg.mpr hmn') (pow_nonneg hn₀ _)
    calc
      _ ≤ (m : ℤ)^k - (n : ℤ)^k := ih
      _ ≤ (m : ℤ) * ((m : ℤ)^k - (n : ℤ)^k) := hstep
      _ ≤ (m : ℤ) * ((m : ℤ)^k - (n : ℤ)^k) +
          ((m : ℤ) - n) * (n : ℤ)^k := le_add_of_nonneg_right hrest
      _ = _ := by simp only [pow_succ]; ring

/-- Count the pairs (larger base, base gap) which can make a small positive difference. -/
private theorem bases_bounded {m n k t : ℕ} (hk : 3 ≤ k) (ht : 0 < t)
    (hpos : 0 < (m : ℤ)^k - (n : ℤ)^k)
    (hsmall : (m : ℤ)^k - (n : ℤ)^k < 4 * (t : ℤ)^6) :
    n < m ∧ m < 2 * t^3 ∧ m - n < 2 * t^2 := by
  have hn : n < m := by
    by_contra! h
    have h' : (m : ℤ) ≤ n := by exact_mod_cast h
    have := pow_le_pow_left₀ (Int.natCast_nonneg m) h' k
    omega
  have hn₀ : (0 : ℤ) ≤ n := by positivity
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hg : (1 : ℤ) ≤ (m : ℤ) - n := by
    have : (n : ℤ) < m := by exact_mod_cast hn
    omega
  have hcube := lt_of_le_of_lt (cube_le_power_difference hn.le (by omega) hk) hsmall
  have hprod : ((m : ℤ) - n) * (m : ℤ)^2 ≤ (m : ℤ)^3 - (n : ℤ)^3 := by
    have hterms : 0 ≤ (n : ℤ) * ((m : ℤ) + n) * ((m : ℤ) - n) := by positivity
    linarith only [show (m : ℤ)^3 - (n : ℤ)^3 =
        ((m : ℤ) - n) * (m : ℤ)^2 + (n : ℤ) * ((m : ℤ) + n) * ((m : ℤ) - n) by ring, hterms]
  have hmSq : (m : ℤ)^2 < 4 * (t : ℤ)^6 := by
    have h := mul_le_mul_of_nonneg_right hg (sq_nonneg (m : ℤ))
    simp only [one_mul] at h
    exact lt_of_le_of_lt (h.trans hprod) hcube
  have hgapCube : ((m : ℤ) - n)^3 < 4 * (t : ℤ)^6 := by
    have hp := pow_le_pow_left₀ (show 0 ≤ (m : ℤ) - n by omega)
      (show (m : ℤ) - n ≤ m by omega) 2
    calc
      _ = ((m : ℤ) - n) * ((m : ℤ) - n)^2 := by ring
      _ ≤ ((m : ℤ) - n) * (m : ℤ)^2 := mul_le_mul_of_nonneg_left hp (by omega)
      _ < _ := lt_of_le_of_lt hprod hcube
  refine ⟨hn, ?_, ?_⟩
  · have bound : (m : ℤ) < 2 * (t : ℤ)^3 := by
      by_contra! h
      have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * (t : ℤ)^3 by positivity) h 2
      rw [show (2 * (t : ℤ)^3)^2 = 4 * (t : ℤ)^6 by ring] at hsq
      exact (not_lt_of_ge hsq) hmSq
    exact_mod_cast bound
  · have bound : (m : ℤ) - n < 2 * (t : ℤ)^2 := by
      by_contra! h
      have hp := pow_le_pow_left₀ (show 0 ≤ 2 * (t : ℤ)^2 by positivity) h 3
      rw [show (2 * (t : ℤ)^2)^3 = 8 * (t : ℤ)^6 by ring] at hp
      have hnonneg : 0 ≤ (t : ℤ)^6 := by positivity
      omega
    exact_mod_cast (show ((m - n : ℕ) : ℤ) < 2 * (t : ℤ)^2 by
      rwa [Int.natCast_sub hn.le])

private theorem no_finite_difference_cover {k : ℕ} (hk : 3 ≤ k) (B : Finset ℤ)
    (cover : ∀ z : ℤ, ∃ b ∈ B, ∃ m n : ℕ, z = (m : ℤ)^k - (n : ℤ)^k + b) :
    False := by
  classical
  let t : ℕ := 4 * B.card + (B.sum fun b => b.natAbs) + 1
  have ht : 0 < t := by dsimp [t]; omega
  have hcard : 4 * B.card < t := by dsimp [t]; omega
  have htPow : t ≤ t^6 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ t by omega) (show 1 ≤ (6 : ℕ) by decide))
  have hb (b : B) : -(t : ℤ) < (b : ℤ) ∧ (b : ℤ) < t := by
    have hs : b.val.natAbs ≤ B.sum (fun x => x.natAbs) :=
      Finset.single_le_sum (f := fun x : ℤ => x.natAbs) (fun _ _ => Nat.zero_le _) b.property
    have h : b.val.natAbs < t := by dsimp [t]; omega
    omega
  let z (i : Fin (t^6)) : ℤ := (t : ℤ)^6 + (i.val : ℤ)
  have witnesses (i : Fin (t^6)) :
      ∃ b : B, ∃ m n : ℕ, z i = (m : ℤ)^k - (n : ℤ)^k + b.val := by
    obtain ⟨b, hB, m, n, eq⟩ := cover (z i)
    exact ⟨⟨b, hB⟩, m, n, eq⟩
  choose b m n eq using witnesses
  have bounds (i : Fin (t^6)) : n i < m i ∧
      m i < 2 * t^3 ∧ m i - n i < 2 * t^2 := by
    have hi : (i.val : ℤ) < (t : ℤ)^6 := by exact_mod_cast i.isLt
    have htPow' : (t : ℤ) ≤ (t : ℤ)^6 := by exact_mod_cast htPow
    have hbi := hb (b i)
    have heq := eq i
    dsimp [z] at heq
    exact bases_bounded hk ht (by omega) (by omega)
  let encode (i : Fin (t^6)) : B × Fin (2*t^3) × Fin (2*t^2) :=
    (b i, ⟨m i, (bounds i).2.1⟩, ⟨m i - n i, (bounds i).2.2⟩)
  have inj : Function.Injective encode := by
    intro i j hij
    have hbEq := congrArg (fun p => (p.1 : B).val) hij
    have hmEq := congrArg (fun p => (p.2.1 : Fin (2*t^3)).val) hij
    have hgEq := congrArg (fun p => (p.2.2 : Fin (2*t^2)).val) hij
    change (b i).val = (b j).val at hbEq
    change m i = m j at hmEq
    change m i - n i = m j - n j at hgEq
    have hnEq : n i = n j := by have := (bounds i).1; have := (bounds j).1; omega
    have hi := eq i
    rw [hbEq, hmEq, hnEq, ← eq j] at hi
    apply Fin.ext
    dsimp [z] at hi
    omega
  have too_many := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] at too_many
  have hpositive : 0 < t^5 := by positivity
  have hlarge := Nat.mul_lt_mul_of_pos_right hcard hpositive
  rw [show B.card * (2 * t^3 * (2 * t^2)) = (4 * B.card) * t^5 by ring,
    show t^6 = t * t^5 by ring] at too_many
  exact (not_lt_of_ge too_many) hlarge

theorem all_subfactors_countably_infinite (k : ℕ) (hk : 3 ≤ k) (B : Set ℤ)
    (hB : Maximal (packing (powers k)) B) : Nonempty (B ≃ ℕ) := by
  classical
  have hInfinite : Infinite B := by
    rw [← not_finite_iff_infinite]
    intro hFinite
    let F := (Set.finite_coe_iff.mp hFinite).toFinset
    apply no_finite_difference_cover hk F
    intro z
    obtain ⟨b, hb, _, ⟨m, rfl⟩, _, ⟨n, rfl⟩, heq⟩ := difference_cover (Set.range_nonempty _) hB z
    exact ⟨b, by simpa [F] using hb, m, n, heq⟩
  exact ⟨(nonempty_denumerable B).some.eqv⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk B C hB hC
  obtain ⟨eB⟩ := all_subfactors_countably_infinite k hk B hB
  obtain ⟨eC⟩ := all_subfactors_countably_infinite k hk C hC
  exact ⟨eB.trans eC.symm⟩

/-- Every packing chain has its union as an upper bound. -/
theorem subfactor_exists (A : Set ℤ) : ∃ B : Set ℤ, Maximal (packing A) B := by
  apply zorn_subset {B : Set ℤ | packing A B}
  intro chain hChain hComparable
  refine ⟨⋃₀ chain, ?_, fun C hC => Set.subset_sUnion_of_mem hC⟩
  intro x hx y hy hne
  obtain ⟨C, hC, hx⟩ := Set.mem_sUnion.mp hx
  obtain ⟨D, hD, hy⟩ := Set.mem_sUnion.mp hy
  rcases hComparable.total hC hD with hCD | hDC
  · exact hChain hD (hCD hx) hy hne
  · exact hChain hC hx (hDC hy) hne

private theorem centers_eq_of_difference {A B : Set ℤ} (hB : packing A B)
    {b c a d : ℤ} (hb : b ∈ B) (hc : c ∈ B) (ha : a ∈ A) (hd : d ∈ A)
    (h : b - c = a - d) : b = c := by
  by_contra hne
  exact Set.disjoint_left.mp (hB hb hc hne)
    ⟨d, hd, rfl⟩ ⟨a, ha, by change a + c = d + b; omega⟩

theorem first_power_subfactors (B : Set ℤ)
    (hB : Maximal (packing (powers 1)) B) : Nonempty (B ≃ Unit) := by
  obtain ⟨b, hb, _⟩ := difference_cover (Set.range_nonempty _) hB 0
  have sub : Subsingleton B := ⟨fun x y => by
    apply Subtype.ext
    have h : (x.val - y.val).toNat - ((y.val - x.val).toNat : ℤ) = x.val - y.val := by omega
    exact centers_eq_of_difference hB.prop x.property y.property
      ⟨_, pow_one _⟩ ⟨_, pow_one _⟩ h.symm⟩
  exact ⟨equivOfSubsingletonOfSubsingleton (fun _ => ()) (fun _ => ⟨b, hb⟩)⟩

private theorem differences_of_squares_nonneg (z : ℤ) (hz : 0 ≤ z) (h : z % 4 ≠ 2) :
    ∃ m n : ℕ, z = (m : ℤ)^2 - (n : ℤ)^2 := by
  by_cases hOdd : z % 2 = 1
  · let v := (z / 2).toNat
    have hv : (v : ℤ) = z / 2 := by dsimp [v]; omega
    refine ⟨v + 1, v, ?_⟩
    push_cast
    calc
      z = 2 * (v : ℤ) + 1 := by omega
      _ = _ := by ring
  · by_cases hz0 : z = 0
    · exact ⟨0, 0, by simp [hz0]⟩
    let v := (z / 4).toNat
    have hv : (v : ℤ) = z / 4 := by dsimp [v]; omega
    have hv1 : 1 ≤ v := by omega
    refine ⟨v + 1, v - 1, ?_⟩
    rw [Nat.cast_add, Nat.cast_one, Int.natCast_sub hv1, Nat.cast_one]
    calc
      z = 4 * (v : ℤ) := by omega
      _ = _ := by ring

private theorem differences_of_squares (z : ℤ) :
    (∃ m n : ℕ, z = (m : ℤ)^2 - (n : ℤ)^2) ↔ z % 4 ≠ 2 := by
  constructor
  · rintro ⟨m, n, rfl⟩
    rw [Int.sub_emod, Int.sq_emod_four, Int.sq_emod_four]
    omega
  · intro h
    by_cases hz : 0 ≤ z
    · exact differences_of_squares_nonneg z hz h
    · obtain ⟨m, n, eq⟩ := differences_of_squares_nonneg (-z) (by omega) (by omega)
      exact ⟨n, m, by omega⟩

theorem second_power_subfactors (B : Set ℤ)
    (hB : Maximal (packing (powers 2)) B) : Nonempty (B ≃ Fin 2) := by
  have separated {x y : ℤ} (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) :
      (x - y) % 4 = 2 := by
    by_contra h
    obtain ⟨m, n, hm⟩ := (differences_of_squares _).mpr h
    exact hne (centers_eq_of_difference hB.prop hx hy ⟨m, rfl⟩ ⟨n, rfl⟩ hm)
  obtain ⟨b, hb, _⟩ := difference_cover (Set.range_nonempty _) hB 0
  obtain ⟨c, hc, _, ⟨m, rfl⟩, _, ⟨n, rfl⟩, hcEq⟩ :=
    difference_cover (Set.range_nonempty _) hB (b + 2)
  change b + 2 = (m : ℤ)^2 - (n : ℤ)^2 + c at hcEq
  have hbc : b ≠ c := by
    intro h
    have hrep : (2 : ℤ) = (m : ℤ)^2 - (n : ℤ)^2 := by omega
    exact ((differences_of_squares 2).mp ⟨m, n, hrep⟩) rfl
  have only_two (x : B) : x.val = b ∨ x.val = c := by
    by_contra! h
    have hxb := separated x.property hb h.1
    have hxc := separated x.property hc h.2
    have hmod := separated hb hc hbc
    omega
  let f (i : Fin 2) : B := if i = 0 then ⟨b, hb⟩ else ⟨c, hc⟩
  have inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hbc (by simpa [f] using congrArg Subtype.val h))
    · exact False.elim (hbc (by simpa [f] using (congrArg Subtype.val h).symm))
    · rfl
  have surj : Function.Surjective f := by
    intro x
    rcases only_two x with h | h
    · exact ⟨0, Subtype.ext (by simpa [f] using h.symm)⟩
    · exact ⟨1, Subtype.ext (by simpa [f] using h.symm)⟩
  exact ⟨(Equiv.ofBijective f ⟨inj, surj⟩).symm⟩

theorem all_positive_powers_index_stable (k : ℕ) (hk : 1 ≤ k) :
    indexStable (powers k) := by
  intro B C hB hC
  by_cases h1 : k = 1
  · subst k
    obtain ⟨eB⟩ := first_power_subfactors B hB
    obtain ⟨eC⟩ := first_power_subfactors C hC
    exact ⟨eB.trans eC.symm⟩
  by_cases h2 : k = 2
  · subst k
    obtain ⟨eB⟩ := second_power_subfactors B hB
    obtain ⟨eC⟩ := second_power_subfactors C hC
    exact ⟨eB.trans eC.symm⟩
  exact wishpool_solution k (by omega) hB hC
