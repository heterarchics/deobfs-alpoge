module
public import Proofs.iterated_derivation_bound
public import Proofs.height_function_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

def iterated_totient_times_n (g : ℕ) : ℕ := gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four g) * gen_bound_four_g_plus_one_pow_four g * (g + 2)

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]

private lemma ht_nonneg_heights_valuations_kahler_3 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_zero_heights_valuations_kahler_2 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma height_one_heights_valuations_kahler : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private lemma height_neg_eq_height_growth_bounds_4 (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

private lemma ht_mul_le_add_integral_point_heights (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma ht_add_le_log2_add (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have level_weight : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [level_weight] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma ht_le_log_bound (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [ht_zero_heights_valuations_kahler_2]
  | succ n ih =>
    have h := ht_add_le_log2_add (n : F) 1
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [height_one_heights_valuations_kahler] at h
    push_cast
    linarith

private lemma coeff_height_le_bound (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ bounded_level_bound P := by
  have hnn : 0 ≤ bounded_level_bound P := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg_heights_valuations_kahler_3 _
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · unfold bounded_level_bound
      calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
              (fun j _ => ht_nonneg_heights_valuations_kahler_3 _) hj
        _ ≤ ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
              (fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg_heights_valuations_kahler_3 _) hi
    · rw [notMem_support_iff.mp hj, ht_zero_heights_valuations_kahler_2]
      exact hnn
  · rw [notMem_support_iff.mp hi, coeff_zero, ht_zero_heights_valuations_kahler_2]
    exact hnn

private lemma height_mul_nat_cast_le {x : F} {H : ℝ} (hx : ht x ≤ H) (k : ℕ) :
    ht (x * (k : F)) ≤ H + k :=
  (ht_mul_le_add_integral_point_heights _ _).trans (add_le_add hx (ht_le_log_bound k))

end measure_minkowski_constructions

section approximation_condition_weighted_triple_approximation
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma condition_monotone_in_parameters {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_remaining_5 i j).trans hH, fun j => (h_m_bound j).trans hH, he⟩

private lemma is_difference_neg {t y f : K} {g : ℕ} {H : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) : homogeneous_eval_membership_relation F t y g H (-f) := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  refine ⟨-A, B, hB, ⟨by rw [natDegree_neg]; exact hA.1, fun i => ?_⟩, h_l1_norm_height,
    fun i j => ?_, h_m_bound, ?_⟩
  · rw [coeff_neg, natDegree_neg]
    exact hA.2 i
  · rw [coeff_neg, coeff_neg, height_neg_eq_height_growth_bounds_4]
    exact h_remaining_5 i j
  · rw [eval₂_neg, mul_neg, he]

private lemma eval2_bivariate {t y : K} {A : F[X][X]} {g : ℕ} {H : ℝ} (hA : bounded_bivariate_polynomial A g)
    (h_remaining_5 : ∀ i j, ht ((A.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) :
    homogeneous_eval_membership_relation F t y g H (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) := by
  refine ⟨A, 1, one_ne_zero, hA, by simp, h_remaining_5, fun j => ?_, by simp⟩
  rw [coeff_one]
  split_ifs
  · rw [height_one_heights_valuations_kahler]; exact hH
  · rw [ht_zero_heights_valuations_kahler_2]; exact hH

end approximation_condition_weighted_triple_approximation

section Differentiation
variable {F : Type} [Field F]

private def coeffwise_derivative (P : F[X][X]) : F[X][X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (derivative (P.coeff i)) * X ^ i

private lemma derivation_mv_poly_coeff (P : F[X][X]) (i : ℕ) :
    (coeffwise_derivative P).coeff i = derivative (P.coeff i) := by
  unfold coeffwise_derivative
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), derivative_zero]

private lemma coeffwise_derivative_preserves_degree_bound {P : F[X][X]} {g : ℕ} (h : bounded_bivariate_polynomial P g) :
    bounded_bivariate_polynomial (coeffwise_derivative P) g := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun i => ?_⟩
  · rw [derivation_mv_poly_coeff, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hN), derivative_zero]
  · rw [derivation_mv_poly_coeff]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

private lemma derivative_degree_bound_coefficient {P : F[X][X]} {g : ℕ} (h : bounded_bivariate_polynomial P g) :
    bounded_bivariate_polynomial (derivative P) g := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

variable {K : Type} [Field K] [Algebra F K]

private lemma derivation_eval2_product_rule (D : Derivation F K K) {t : K} (y : K) (hD : D t = 1) (P : F[X][X]) :
    D (P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) =
      (coeffwise_derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
        (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  have hdP : derivative P = ∑ a ∈ Finset.range (P.natDegree + 1),
      C (P.coeff a * (a : F[X])) * X ^ (a - 1) := by
    rw [derivative_apply, sum_over_range]
    intro n
    simp
  rw [hdP, eval₂_eq_sum_range, coeffwise_derivative, eval₂_finsetSum, eval₂_finsetSum, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Derivation.leibniz, Derivation.leibniz_pow,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD, map_mul, map_natCast,
    eval₂_natCast,
    smul_eq_mul, nsmul_eq_mul]
  ring

end Differentiation

section Separable
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private lemma eval2_ne_zero_of_degree_lt {P Q : F[X][X]} {t y : K} (hP : entropy_axioms_full P t y)
    (hQ : Q ≠ 0) (total_coeff_degree : Q.natDegree < P.natDegree) :
    Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  intro h0
  let ψ : F[X] →+* F⟮t⟯ := (aeval (⟨t, mem_adjoin_simple_self F t⟩ : F⟮t⟯)).toRingHom
  have hcomp : (algebraMap F⟮t⟯ K).comp ψ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ψ]
    · simp [ψ]
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra kernel_nonzero
    apply hP.transcendental
    refine ⟨p, kernel_nonzero, ?_⟩
    have := congrArg (algebraMap F⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, hcomp] at this
    simpa using this
  have hQ' : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff hψ).mpr hQ
  have bounded_integral_power_and_root : aeval y (Q.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    exact h0
  have hpos : 0 < finrank F⟮t⟯ K := hP.natDegree_eq ▸ hP.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hP.adjoin_eq
  have hfin : finrank F⟮t⟯ K = (minpoly F⟮t⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have hle : (minpoly F⟮t⟯ y).natDegree ≤ (Q.map ψ).natDegree :=
    natDegree_le_of_dvd (minpoly.dvd F⟮t⟯ y bounded_integral_power_and_root) hQ'
  rw [natDegree_map_eq_of_injective hψ] at hle
  have := hP.natDegree_eq
  omega

end Separable

theorem derivation_bound_at_root (hinv : height_pred_closed_under_inverse) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}
    (hP : entropy_axioms_full P t y) (hD : D t = 1) (total_coeff_degree : bounded_bivariate_polynomial P g) (hH : bounded_level_bound P ≤ H) :
    homogeneous_eval_membership_relation F t y (iterated_totient_times_n g) (iterated_totient_times_n g * (1 + H)) (D y) := by
  have h_deg : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := fun i j =>
    (coeff_height_le_bound P i j).trans hH
  have h_alg_indep_apply : 0 ≤ H := (ht_nonneg_heights_valuations_kahler_3 _).trans (h_deg 0 0)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_coeff_height_2 : ∀ i j, ht (((coeffwise_derivative P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [derivation_mv_poly_coeff, coeff_derivative]
    by_cases hj : j + 1 ≤ g
    · have h := height_mul_nat_cast_le (h_deg i (j + 1)) (j + 1)
      push_cast at h
      have : ((j : ℝ) + 1) ≤ g := by exact_mod_cast hj
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt ((total_coeff_degree.2 i).trans_lt (by omega)), zero_mul, ht_zero_heights_valuations_kahler_2]
      linarith
  have deriv_coeff_bound : ∀ i j, ht (((derivative P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp, coeff_mul_C]
    by_cases hi : i + 1 ≤ g
    · have h := height_mul_nat_cast_le (h_deg (i + 1) j) (i + 1)
      push_cast at h
      have : ((i : ℝ) + 1) ≤ g := by exact_mod_cast hi
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (total_coeff_degree.1.trans_lt (by omega)), coeff_zero, zero_mul,
        ht_zero_heights_valuations_kahler_2]
      linarith
  have hT := eval2_bivariate (t := t) (y := y) (coeffwise_derivative_preserves_degree_bound total_coeff_degree) h_coeff_height_2 (by linarith)
  have hY := eval2_bivariate (t := t) (y := y) (derivative_degree_bound_coefficient total_coeff_degree) deriv_coeff_bound (by linarith)
  have hq_inv : P.natDegree ≠ 0 := hP.natDegree_pos.ne'
  have h_det_ne_zero_9 : derivative P ≠ 0 := fun h => hq_inv (derivative_eq_zero.mp h)
  have kernel_nonzero := eval2_ne_zero_of_degree_lt hP h_det_ne_zero_9 (natDegree_derivative_lt hq_inv)
  have h_d_eq_eval : D y = -((coeffwise_derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y *
      ((derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)⁻¹) := by
    have h0 := derivation_eval2_product_rule D y hD P
    rw [hP.root, D.map_zero] at h0
    field_simp
    linear_combination -h0
  have hs1 : 1 ≤ gen_bound_four_g_plus_one_pow_four g := Nat.one_le_iff_ne_zero.mpr (by unfold gen_bound_four_g_plus_one_pow_four; positivity)
  have hgs : g ≤ gen_bound_four_g_plus_one_pow_four g := by
    unfold gen_bound_four_g_plus_one_pow_four
    calc g ≤ 4 * (g + 1) := by omega
      _ = (4 * (g + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (4 * (g + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_inv_apply := hinv F K P t y g (H + g) _ hP total_coeff_degree (by linarith) hY
  have h_s1_ne_zero : (1 : ℝ) ≤ gen_bound_four_g_plus_one_pow_four g := by exact_mod_cast hs1
  have hT' := condition_monotone_in_parameters hT hgs (show H + g ≤ gen_bound_four_g_plus_one_pow_four g * (1 + (H + g)) by nlinarith)
  have H_product_rule := (height_pred_closed_under_add_mul_heights_valuations_kahler_2 F K t y _ _ _ _ hT' h_inv_apply).2
  rw [h_d_eq_eval]
  have hr1 : 1 ≤ gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four g) :=
    Nat.one_le_iff_ne_zero.mpr (by unfold gen_bound_four_g_plus_one_pow_four; positivity)
  refine condition_monotone_in_parameters (is_difference_neg H_product_rule) ?_ ?_
  · unfold iterated_totient_times_n
    calc gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four g) = gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four g) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hs1) (by omega)
  · unfold iterated_totient_times_n
    push_cast
    have h_rprime_le_card : (1 : ℝ) ≤ gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four g) := by exact_mod_cast hr1
    set r : ℝ := ((gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four g) : ℕ) : ℝ)
    set s : ℝ := ((gen_bound_four_g_plus_one_pow_four g : ℕ) : ℝ)
    have h_exp_bound_5 : 0 ≤ s * H := mul_nonneg (by linarith) h_alg_indep_apply
    have h_product_nonneg : 0 ≤ s * g * H := mul_nonneg (mul_nonneg (by linarith) hg0) h_alg_indep_apply
    have key : 1 + s * (1 + (H + g)) ≤ s * (g + 2) * (1 + H) := by nlinarith
    calc r * (1 + s * (1 + (H + g))) ≤ r * (s * (g + 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_left key (by linarith)
      _ = r * s * (g + 2) * (1 + H) := by ring

end valuation_height_bounds_4.heights_valuations_kahler
