module
public import Proofs.specialization_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_specialization
open diophantine_approximation_height_bounds MvPolynomial

section Homogenize
variable {σ R : Type*} [CommRing R] (i : σ)

def homogenize_height_bound_specialization (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ e ∈ Finset.range (p.totalDegree + 1), X i ^ (p.totalDegree - e) * homogeneousComponent e p

theorem homogenize_is_homogeneous_height_bound_specialization (p : MvPolynomial σ R) :
    (homogenize_height_bound_specialization i p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have coroot_commutes_with_other_e : e ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have h := (isHomogeneous_X_pow i (p.totalDegree - e)).mul (homogeneousComponent_isHomogeneous e p)
  rwa [Nat.sub_add_cancel coroot_commutes_with_other_e] at h

theorem homogenize_eval_preserved {S : Type*} [CommRing S] [Algebra R S] (p : MvPolynomial σ R) (y : σ → S)
    (hy : y i = 1) : aeval y (homogenize_height_bound_specialization i p) = aeval y p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp [homogenize_height_bound_specialization, map_sum, hy]

theorem rational_polynomial_clear_denominators_height_bound_specialization (p : MvPolynomial σ ℚ) :
    ∃ (N : ℕ) (p' : MvPolynomial σ ℤ), 0 < N ∧ map (algebraMap ℤ ℚ) p' = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den, C c.num, c.den_pos, ?_⟩
    rw [map_C, ← C_mul, mul_comm, Rat.mul_den_eq_num]
    simp
  | add p q hp hq =>
    obtain ⟨N, p', hN, hp'⟩ := hp
    obtain ⟨M, q', hM, hq'⟩ := hq
    refine ⟨N * M, C (M : ℤ) * p' + C (N : ℤ) * q', Nat.mul_pos hN hM, ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, hp', hq']
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring
  | mul_X p j hp =>
    obtain ⟨N, p', hN, hp'⟩ := hp
    exact ⟨N, p' * X j, hN, by rw [map_mul, hp', map_X, mul_assoc]⟩

end Homogenize

theorem pair_aeval_vanishing_transfer (P : Pair) {F : Type} [Field F] [CharZero F] {y : Fin (P.M + 1) → F}
    (hy0 : y 0 = 1) (hy : homogeneous_vanishing P y) {p : MvPolynomial (Fin (P.M + 1)) ℚ} (hp : aeval P.x p = 0) :
    aeval y p = 0 := by
  rw [← homogenize_eval_preserved 0 p y hy0]
  refine hy _ _ (homogenize_is_homogeneous_height_bound_specialization 0 p) ?_
  rw [homogenize_eval_preserved 0 p P.x P.x_zero]
  exact hp

theorem pair_element_as_fraction (P : Pair) (a : P.K) : ∃ p q : MvPolynomial (Fin (P.M + 1)) ℚ,
    aeval P.x q ≠ 0 ∧ a * aeval P.x q = aeval P.x p := by
  have ha : a ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
    rw [P.adjoin_eq_top]
    exact IntermediateField.mem_top
  rw [IntermediateField.mem_adjoin_range_iff] at ha
  obtain ⟨r, s, rfl⟩ := ha
  by_cases hs : aeval P.x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, div_mul_cancel₀ _ hs⟩

def localization_subalgebra_height_bound_specialization (P : Pair) (q : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K where
  carrier := {a | ∃ (n : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), a * aeval P.x q ^ n = aeval P.x p}
  mul_mem' := by
    rintro a b ⟨n, p, hp⟩ ⟨m, p', hp'⟩
    exact ⟨n + m, p * p', by rw [map_mul, ← hp, ← hp', pow_add]; ring⟩
  add_mem' := by
    rintro a b ⟨n, p, hp⟩ ⟨m, p', hp'⟩
    refine ⟨n + m, p * q ^ m + p' * q ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hp', pow_add]
    ring
  algebraMap_mem' c := ⟨0, C c, by rw [pow_zero, mul_one, aeval_C]⟩

variable (P : Pair) (q : MvPolynomial (Fin (P.M + 1)) ℚ) {F : Type} [Field F] [CharZero F]
  (y : Fin (P.M + 1) → F)

theorem localization_subalgebra_mem_iff_height_bound_specialization {a : P.K} : a ∈ localization_subalgebra_height_bound_specialization P q ↔
    ∃ (n : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), a * aeval P.x q ^ n = aeval P.x p :=
  Iff.rfl

def localization_eval_map_height_bound_specialization (a : localization_subalgebra_height_bound_specialization P q) : F :=
  aeval y (Classical.choose (Classical.choose_spec ((localization_subalgebra_mem_iff_height_bound_specialization P q).mp a.2))) /
    aeval y q ^ Classical.choose ((localization_subalgebra_mem_iff_height_bound_specialization P q).mp a.2)

theorem localization_eval_well_defined_height_bound_specialization (hy0 : y 0 = 1) (hy : homogeneous_vanishing P y) (hq : aeval y q ≠ 0) {a : P.K} {n m : ℕ}
    {p p' : MvPolynomial (Fin (P.M + 1)) ℚ} (h : a * aeval P.x q ^ n = aeval P.x p)
    (h' : a * aeval P.x q ^ m = aeval P.x p') :
    aeval y p / aeval y q ^ n = aeval y p' / aeval y q ^ m := by
  have hx : aeval P.x (p * q ^ m - p' * q ^ n) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← h, ← h']
    ring
  have hy' := pair_aeval_vanishing_transfer P hy0 hy hx
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, sub_eq_zero] at hy'
  rw [div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq)]
  exact hy'

theorem localization_eval_formula (hy0 : y 0 = 1) (hy : homogeneous_vanishing P y) (hq : aeval y q ≠ 0) (a : localization_subalgebra_height_bound_specialization P q) {n : ℕ}
    {p : MvPolynomial (Fin (P.M + 1)) ℚ} (h : (a : P.K) * aeval P.x q ^ n = aeval P.x p) :
    localization_eval_map_height_bound_specialization P q y a = aeval y p / aeval y q ^ n :=
  localization_eval_well_defined_height_bound_specialization P q y hy0 hy hq
    (Classical.choose_spec (Classical.choose_spec ((localization_subalgebra_mem_iff_height_bound_specialization P q).mp a.2))) h

def ring_hom_from_pq (hy0 : y 0 = 1) (hy : homogeneous_vanishing P y) (hq : aeval y q ≠ 0) : localization_subalgebra_height_bound_specialization P q →+* F where
  toFun := localization_eval_map_height_bound_specialization P q y
  map_one' := by
    rw [localization_eval_formula P q y hy0 hy hq 1 (n := 0) (p := 1) (by simp)]
    simp
  map_zero' := by
    rw [localization_eval_formula P q y hy0 hy hq 0 (n := 0) (p := 0) (by simp)]
    simp
  map_mul' a b := by
    obtain ⟨n, p, hp⟩ := (localization_subalgebra_mem_iff_height_bound_specialization P q).mp a.2
    obtain ⟨m, p', hp'⟩ := (localization_subalgebra_mem_iff_height_bound_specialization P q).mp b.2
    rw [localization_eval_formula P q y hy0 hy hq a hp, localization_eval_formula P q y hy0 hy hq b hp',
      localization_eval_formula P q y hy0 hy hq (a * b) (n := n + m) (p := p * p')
        (by rw [Subalgebra.coe_mul, map_mul, ← hp, ← hp', pow_add]; ring),
      map_mul, pow_add, mul_div_mul_comm]
  map_add' a b := by
    obtain ⟨n, p, hp⟩ := (localization_subalgebra_mem_iff_height_bound_specialization P q).mp a.2
    obtain ⟨m, p', hp'⟩ := (localization_subalgebra_mem_iff_height_bound_specialization P q).mp b.2
    rw [localization_eval_formula P q y hy0 hy hq a hp, localization_eval_formula P q y hy0 hy hq b hp',
      localization_eval_formula P q y hy0 hy hq (a + b) (n := n + m) (p := p * q ^ m + p' * q ^ n)
        (by rw [Subalgebra.coe_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hp', pow_add]; ring),
      div_add_div _ _ (pow_ne_zero _ hq) (pow_ne_zero _ hq), map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
    ring

theorem points_condition_holds : points_condition := by
  classical
  intro P A hx hA
  obtain ⟨t, rfl⟩ := hA
  choose p' q' hq' hpq' using pair_element_as_fraction P
  have q_pair : aeval P.x (∏ a ∈ t, q' a) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => hq' a
  have hle : Algebra.adjoin ℚ (t : Set P.K) ≤ localization_subalgebra_height_bound_specialization P (∏ a ∈ t, q' a) := by
    rw [Algebra.adjoin_le_iff]
    intro a ha
    refine (localization_subalgebra_mem_iff_height_bound_specialization P _).mpr ⟨1, p' a * ∏ b ∈ t.erase a, q' b, ?_⟩
    rw [pow_one, map_mul, map_prod, map_prod,
      ← Finset.mul_prod_erase t (fun b => aeval P.x (q' b)) (Finset.mem_coe.mp ha), ← mul_assoc, hpq' a]
  obtain ⟨N, Q, hN, hQ⟩ := rational_polynomial_clear_denominators_height_bound_specialization (∏ a ∈ t, q' a)
  have hG : ∀ {S : Type} [CommRing S] [Algebra ℚ S] (z : Fin (P.M + 1) → S), z 0 = 1 →
      aeval z (homogenize_height_bound_specialization 0 Q) = (N : S) * aeval z (∏ a ∈ t, q' a) := by
    intro S _ _ z hz
    rw [homogenize_eval_preserved 0 Q z hz, ← aeval_map_algebraMap ℚ, hQ, map_mul, aeval_C, map_natCast]
  refine ⟨Q.totalDegree, homogenize_height_bound_specialization 0 Q, homogenize_is_homogeneous_height_bound_specialization 0 Q, ?_, ?_⟩
  · rw [hG P.x P.x_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') q_pair
  · intro F _ _ y hy0 hy h_g_exists
    have hq_mem : aeval y (∏ a ∈ t, q' a) ≠ 0 := by
      rw [hG y hy0] at h_g_exists
      exact right_ne_zero_of_mul h_g_exists
    refine ⟨(ring_hom_from_pq P _ y hy0 hy hq_mem).toRatAlgHom.comp (Subalgebra.inclusion hle), fun b => ?_⟩
    show localization_eval_map_height_bound_specialization P _ y (Subalgebra.inclusion hle ⟨P.x b, hx b⟩) = y b
    rw [localization_eval_formula P _ y hy0 hy hq_mem _ (n := 0) (p := X b) (by simp)]
    simp

end bounded_height_framework.V.height_bound_specialization
