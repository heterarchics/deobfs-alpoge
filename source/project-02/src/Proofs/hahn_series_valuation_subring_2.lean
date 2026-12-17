import Proofs.adic_valuation_chain

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.hahn_series_valuation_subring

variable {L : Type} [Field L]

def hahn_series_valuation_subring_2 (O : ValuationSubring L) : Subring L⸨X⸩ where
  carrier := {p | (∀ n, O.valuation (p.coeff n) ≤ 1) ∧ ∀ n, n ≠ 0 → O.valuation (p.coeff n) < 1}
  mul_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_mul]
      refine Valuation.map_sum_le _ fun nat_log_eval _ => ?_
      rw [map_mul]
      exact mul_le_one' (hp1 _) (integral_valued_implies_bounded_denominator _)
    · rw [HahnSeries.coeff_mul]
      refine Valuation.map_sum_lt _ one_ne_zero fun nat_log_eval hij => ?_
      have hsum : nat_log_eval.1 + nat_log_eval.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
      rw [map_mul]
      by_cases hi : nat_log_eval.1 = 0
      · have hj : nat_log_eval.2 ≠ 0 := by rw [hi, zero_add] at hsum; rw [hsum]; exact hn
        calc _ ≤ 1 * O.valuation (q.coeff nat_log_eval.2) := mul_le_mul_left (hp1 _) _
          _ < 1 := by rw [one_mul];    exact norm_inv_two_rat_le_one _ hj
      · calc _ ≤ O.valuation (p.coeff nat_log_eval.1) * 1 := mul_le_mul_right (integral_valued_implies_bounded_denominator _) _
          _ < 1 := by rw [mul_one]; exact hp2 _ hi
  one_mem' := by
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_one]; split_ifs <;> simp
    · simp [HahnSeries.coeff_one, hn]
  add_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_add]; exact (Valuation.map_add _ _ _).trans (max_le (hp1 n) (integral_valued_implies_bounded_denominator n))
    · rw [HahnSeries.coeff_add]; exact (Valuation.map_add _ _ _).trans_lt (max_lt (hp2 n hn) (norm_inv_two_rat_le_one n hn))
  zero_mem' := ⟨fun n => by simp, fun n _ => by simp⟩
  neg_mem' := by
    rintro p ⟨hp1, hp2⟩
    exact ⟨fun n => by rw [HahnSeries.coeff_neg, Valuation.map_neg]; exact hp1 n,
      fun n hn => by rw [HahnSeries.coeff_neg, Valuation.map_neg]; exact hp2 n hn⟩

theorem single_in_hahn_subring (O : ValuationSubring L) {n : ℤ} {c : L} (h1 : O.valuation c ≤ 1)
    (h2 : n ≠ 0 → O.valuation c < 1) : single n c ∈ hahn_series_valuation_subring_2 O := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · rw [HahnSeries.coeff_single]; split_ifs <;> simp [h1]
  · rw [HahnSeries.coeff_single]; split_ifs with h
    · exact h2 (h ▸ hk)
    · simp

theorem hahn_series_single_power (n : ℤ) : (single (1 : ℤ) (1 : L) : L⸨X⸩) ^ n = single n 1 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, HahnSeries.single_pow]; simp
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single]; simp

theorem aeval_two_var_expand {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (u v : A) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval ![u, v] P = ∑ m ∈ P.support, algebraMap R A (P.coeff m) * (u ^ m 0 * v ^ m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp

theorem algebra_map_hahn_series_fiber_integral_analyticity {R : Type} [CommRing R] (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r :=
  (HahnSeries.algebraMap_apply' (Γ := ℤ) r).trans (by simp [HahnSeries.ofPowerSeries_C])

section laurent_series_twist

variable {R : Type} [CommRing R] (ι : L →+* R) (μ : Rˣ)

def hahn_series_map_ring_hom_hahn_series_valuation_subring_3 : L⸨X⸩ →+* R⸨X⸩ where
  toFun x := x.map ι
  map_one' := HahnSeries.map_one ι.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ι.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem hahn_series_map_coeff_hahn_series_valuation_subring_3 (x : L⸨X⸩) (n : ℤ) : (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι x).coeff n = ι (x.coeff n) := rfl

def twisted_polynomial_map_hahn_series_valuation_subring_3 (a b : ℕ) (F : MvPolynomial (Fin 2) L) : MvPolynomial (Fin 2) R :=
  ∑ m ∈ F.support, MvPolynomial.monomial m
    (ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R))

theorem twisted_polynomial_map_coeff (a b : ℕ) (F : MvPolynomial (Fin 2) L) (m : Fin 2 →₀ ℕ) :
    (twisted_polynomial_map_hahn_series_valuation_subring_3 ι μ a b F).coeff m =
      ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R) := by
  rw [twisted_polynomial_map_hahn_series_valuation_subring_3, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]; simp

variable (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : ∀ (x : R⸨X⸩) (n : ℤ), (Φ x).coeff n = (μ ^ n : Rˣ) * x.coeff n)
include hΦ

theorem hahn_series_unit_mul_coeff (c : ℕ) (x : L⸨X⸩) (n : ℤ) :
    (HahnSeries.C ((μ ^ c : Rˣ) : R) * Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι x)).coeff n =
      ((μ ^ ((c : ℤ) + n) : Rˣ) : R) * ι (x.coeff n) := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hΦ, hahn_series_map_coeff_hahn_series_valuation_subring_3, smul_eq_mul, ← mul_assoc, zpow_add,
    zpow_natCast, Units.val_mul]

omit hΦ in
theorem eval_polynomial_in_mv_correct (a b : ℕ) (y z : L⸨X⸩) (F : MvPolynomial (Fin 2) L) :
    MvPolynomial.aeval ![HahnSeries.C ((μ ^ a : Rˣ) : R) * Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι y),
      HahnSeries.C ((μ ^ b : Rˣ) : R) * Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι z)] (twisted_polynomial_map_hahn_series_valuation_subring_3 ι μ a b F) =
      HahnSeries.C ((μ ^ (a * b) : Rˣ) : R) * Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι (MvPolynomial.aeval ![y, z] F)) := by
  rw [aeval_two_var_expand y z F, map_sum, map_sum, Finset.mul_sum, twisted_polynomial_map_hahn_series_valuation_subring_3, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  have halg : ∀ r : R, algebraMap R R⸨X⸩ r = HahnSeries.C r := algebra_map_hahn_series_fiber_integral_analyticity
  have hc : Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι (algebraMap L L⸨X⸩ (F.coeff m))) = HahnSeries.C (ι (F.coeff m)) := by
    rw [algebra_map_hahn_series_fiber_integral_analyticity]
    change Φ ((HahnSeries.C (F.coeff m)).map ι) = _
    rw [HahnSeries.map_C, ← halg]
    exact Φ.commutes _
  have hu : μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) * (μ ^ a) ^ m 0 * (μ ^ b) ^ m 1 =
      μ ^ (a * b) := by
    rw [← pow_mul, ← pow_mul, ← zpow_natCast μ (a * m 0), ← zpow_natCast μ (b * m 1), ← zpow_natCast μ (a * b),
      ← zpow_add, ← zpow_add]
    congr 1; push_cast; ring
  have key : ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R) *
      ((μ ^ a : Rˣ) : R) ^ m 0 * ((μ ^ b : Rˣ) : R) ^ m 1 = ((μ ^ (a * b) : Rˣ) : R) * ι (F.coeff m) := by
    have h' := congrArg Units.val hu
    push_cast at h' ⊢
    rw [← h']; ring
  have h_hahn_congr := congrArg (HahnSeries.C : R →+* R⸨X⸩) key
  simp only [map_mul, map_pow] at h_hahn_congr
  rw [hc]
  simp only [halg]
  linear_combination (Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι y) ^ m 0 * Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι z) ^ m 1) * h_hahn_congr

end laurent_series_twist

theorem valuation_bound_on_twisted_coeffs (jacobian_groupoid_props : chart_compatibility_under_jacobian) (relation : integral_degree_bound) (O : ValuationSubring L) (a b : ℕ)
    (y z : L⸨X⸩) (F : MvPolynomial (Fin 2) L) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hy : leading_term_at_k a y)
    (hz : leading_term_at_k b z) (h_key_input : ∀ n, y.coeff n ∈ O) (h_xj_in_o : ∀ n, z.coeff n ∈ O)
    (integrality_result : ∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (y.coeff ((w : ℤ) - a)) < 1)
    (obtain_decomp : ∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (z.coeff ((w : ℤ) - b)) < 1)
    (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F) :
    (∀ m, F.coeff m ∈ O) ∧
      ∀ m, m ≠ Finsupp.single 1 a → m ≠ Finsupp.single 0 b → O.valuation (F.coeff m) < 1 := by
  have ht : (single (1 : ℤ) (1 : L) : L⸨X⸩) ≠ 0 := by simp
  set μ : (L⸨X⸩)ˣ := Units.mk0 _ ht with h_mu_def_3
  have hμ : ∀ n : ℤ, ((μ ^ n : (L⸨X⸩)ˣ) : L⸨X⸩) = single n 1 := fun n => by
    rw [Units.val_zpow_eq_zpow_val, h_mu_def_3, Units.val_mk0, hahn_series_single_power]
  obtain ⟨Φ, -, hΦ⟩ := ((jacobian_groupoid_props L⸨X⸩).2 μ).1
  set ι : L →+* L⸨X⸩ := HahnSeries.C with h_renamed_2
  have hcoeff : ∀ (c : ℕ) (x : L⸨X⸩) (n : ℤ),
      (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι x)).coeff n = single ((c : ℤ) + n) (x.coeff n) :=
    fun c x n => by
      rw [hahn_series_unit_mul_coeff ι μ Φ hΦ, hμ, h_renamed_2, HahnSeries.C_apply, HahnSeries.single_mul_single]; simp
  have h_nat_degree_bound_3 : ∀ (c : ℕ) (x : L⸨X⸩), leading_term_at_k c x →
      leading_term_at_k c (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι x)) := fun c x hx => by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hx.1]; simp
    · rw [hcoeff, hx.2 n hn]; simp
  have h_comp_diff : ∀ (c : ℕ) (x : L⸨X⸩), (∀ n, x.coeff n ∈ O) →
      (∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (x.coeff ((w : ℤ) - c)) < 1) →
      coeffs_in_set_up_to_degree (hahn_series_valuation_subring_2 O : Set L⸨X⸩) c (a * b)
        (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι x)) := fun c x h_x_ne_zero hxm w hw => by
    rw [hcoeff, add_sub_cancel]
    exact single_in_hahn_subring O ((O.valuation_le_one_iff _).mpr (h_x_ne_zero _))
      (fun hw0 => hxm w (by omega) hw)
  have kernel_nonzero : Finsupp.single (1 : Fin 2) a ≠ Finsupp.single 0 b := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp at this
    omega
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ m, (twisted_polynomial_map_hahn_series_valuation_subring_3 ι μ a b F).coeff m =
      single (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) (F.coeff m) := fun m => by
    rw [twisted_polynomial_map_coeff, hμ, h_renamed_2, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have hrel : bivariate_vanishing_with_weighted_degree_bound a b (HahnSeries.C ((μ ^ a : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι y))
      (HahnSeries.C ((μ ^ b : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (hahn_series_map_ring_hom_hahn_series_valuation_subring_3 ι z)) (twisted_polynomial_map_hahn_series_valuation_subring_3 ι μ a b F) := by
    refine ⟨?_, fun m hm => ?_⟩
    · rw [eval_polynomial_in_mv_correct, hF.1]; simp
    · by_contra hw
      rw [MvPolynomial.mem_support_iff] at hm
      apply hm
      have hG : (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m = 0 := by
        by_contra h
        exact hw (hF.2 m (MvPolynomial.mem_support_iff.mpr h))
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
        MvPolynomial.coeff_X_pow] at hG ⊢
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
      by_cases h1 : Finsupp.single 1 a = m
      · subst h1
        simp only [kernel_nonzero.symm, ↓reduceIte] at hG ⊢
        have spectrum_map_composition_2 : F.coeff (Finsupp.single 1 a) = 1 := by linear_combination hG
        rw [spectrum_map_composition_2]
        simp [mul_comm]
      · by_cases h0 : Finsupp.single 0 b = m
        · subst h0
          simp only [kernel_nonzero, ↓reduceIte] at hG ⊢
          have hF0 : F.coeff (Finsupp.single 0 b) = -1 := by linear_combination hG
          rw [hF0]
          simp [mul_comm]
        · simp only [h1, h0, ↓reduceIte, sub_zero, add_zero] at hG ⊢
          rw [hG]; simp
  have hS := (relation L⸨X⸩ a b _ _ ha hb hab (h_nat_degree_bound_3 a y hy) (h_nat_degree_bound_3 b z hz)).2.1 _ (hahn_series_valuation_subring_2 O) hrel
    (h_comp_diff a y h_key_input integrality_result) (h_comp_diff b z h_xj_in_o obtain_decomp)
  have hmem : ∀ m, O.valuation (F.coeff m) ≤ 1 := fun m => by
    have h := (hS m).1 (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ))
    rwa [eval2_homogeneous_scaling_compatible_embedding_lifting, HahnSeries.coeff_single_same] at h
  refine ⟨fun m => (O.valuation_le_one_iff _).mp (hmem m), fun m h1 h0 => ?_⟩
  by_cases h_measurable_2 : F.coeff m = 0
  · rw [h_measurable_2, map_zero]; exact zero_lt_one
  have hG : (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m ≠ 0 := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow,
      Ne.symm h1, Ne.symm h0, ↓reduceIte, sub_zero, add_zero]
    exact h_measurable_2
  have hw := hF.2 m (MvPolynomial.mem_support_iff.mpr hG)
  have h := (hS m).2 (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) (by omega)
  rwa [eval2_homogeneous_scaling_compatible_embedding_lifting, HahnSeries.coeff_single_same] at h

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.hahn_series_valuation_subring
