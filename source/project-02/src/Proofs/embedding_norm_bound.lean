import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def product_over_embedding (t : Fin n → Fin (n + 1)) (p : lifting_data_valuation_ring_axioms n) : ℂ := ∏ l, (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l)

private lemma nonnegativity_of_norm_bound {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma sum_of_squared_norms_identity (p : lifting_data_valuation_ring_axioms n) :
    ∑ t : Fin n → Fin (n + 1), ‖product_over_embedding t p‖ ^ 2 = (1 + squared_norm_sum_main_multivariable_approximation p) ^ n := by
  have h1 : 1 + squared_norm_sum_main_multivariable_approximation p = ∑ i : Fin (n + 1), ‖(Fin.cons 1 p : Fin (n + 1) → ℂ) i‖ ^ 2 := by
    simp [Fin.sum_univ_succ, squared_norm_sum_main_multivariable_approximation]
  rw [h1, ← Fin.prod_const n, Fintype.prod_sum]
  simp [product_over_embedding, norm_prod, Finset.prod_pow]

private lemma squared_norm_upper_bound_valuation_dimension_and_covering_bounds (t : Fin n → Fin (n + 1)) (p : lifting_data_valuation_ring_axioms n) :
    ‖product_over_embedding t p‖ ^ 2 ≤ (1 + squared_norm_sum_main_multivariable_approximation p) ^ n := by
  rw [← sum_of_squared_norms_identity p]
  exact Finset.single_le_sum (f := fun t => ‖product_over_embedding t p‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ t)

private lemma analytic_on_mul {U : structure_with_polynomial_data X n} {f g : X → ℂ} (hf : U.monodromy_around_circle f) (hg : U.monodromy_around_circle g) :
    U.monodromy_around_circle fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma product_over_embedding_differentiable (t : Fin n → Fin (n + 1)) : Differentiable ℂ (product_over_embedding t) := by
  have h : product_over_embedding t = ∏ l, fun p : lifting_data_valuation_ring_axioms n => (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l) := by
    funext p; simp [product_over_embedding, Finset.prod_apply]
  rw [h]
  refine Finset.prod_induction _ (fun f => Differentiable ℂ f) (fun f g hf hg => hf.mul hg)
    (differentiable_const 1) fun l _ => ?_
  generalize t l = i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simpa using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin n => ℂ) j

private lemma composition_with_polynomial_bounded (U : structure_with_polynomial_data X n) (t : Fin n → Fin (n + 1)) : U.monodromy_around_circle fun x => product_over_embedding t (U.p x) :=
  fun _ _ hσ => (product_over_embedding_differentiable t).differentiableOn.congr fun ξ hξ => by
    simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

omit [TopologicalSpace X] in
private lemma exp_potential_identity (U : structure_with_polynomial_data X n) (x : X) (m : ℕ) :
    Real.exp (m * U.α x) = (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ m := by
  unfold structure_with_polynomial_data.α
  rw [Real.exp_nat_mul, Real.exp_log (by linarith [nonnegativity_of_norm_bound (U.p x)])]

omit [TopologicalSpace X] in
private lemma factorization_of_weighted_sum (U : structure_with_polynomial_data X n) {r : ℕ} (V : Fin r → X → ℂ) :
    ∃ (r' : ℕ) (W : Fin r' → X → ℂ), (∀ j, ∃ (t : Fin n → Fin (n + 1)) (i : Fin r),
      W j = fun x => product_over_embedding t (U.p x) * V i x) ∧ ∀ x, max_abs_value W x = (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ n * max_abs_value V x := by
  let e := Fintype.equivFin ((Fin n → Fin (n + 1)) × Fin r)
  refine ⟨_, fun j x => product_over_embedding (e.symm j).1 (U.p x) * V (e.symm j).2 x, fun j => ⟨_, _, rfl⟩, fun x => ?_⟩
  simp only [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
  calc ∑ j, ‖product_over_embedding (e.symm j).1 (U.p x) * V (e.symm j).2 x‖ ^ 2
      = ∑ q : (Fin n → Fin (n + 1)) × Fin r, ‖product_over_embedding q.1 (U.p x) * V q.2 x‖ ^ 2 :=
        e.symm.sum_comp fun q => ‖product_over_embedding q.1 (U.p x) * V q.2 x‖ ^ 2
    _ = ∑ t : Fin n → Fin (n + 1), ∑ i, ‖product_over_embedding t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2 := by
        rw [Fintype.sum_prod_type]; simp only [norm_mul, mul_pow]
    _ = (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ n * ∑ i, ‖V i x‖ ^ 2 := by
        rw [← Finset.sum_mul_sum, sum_of_squared_norms_identity]

private lemma pointwise_power_bound (hP : bump_function_estimate) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {φ : X → ℝ} {s k : ℝ}
    (hk : 0 < k) {σ : X → ℂ} (hσ : σ ∈ U.bounded_function_subalgebra (k • s • φ)) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ f ∈ U.submatrix_adjugate_row (s • φ + ((n : ℝ) + 1) • U.α), ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤
      (U.top_val fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))).toReal *
        max_abs_value W x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖σ x‖ ^ (2 / k) ≤ C * ((1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ n * max_abs_value W x) := by
  obtain ⟨h_sigma_map, -, C_map_sigma_commute, h_sigma_commute⟩ := hσ
  obtain ⟨C₀, hC₀⟩ := hP n
  have hk' : 0 < 1 / k := by positivity
  have hC' : 0 < max C_map_sigma_commute 1 := lt_max_of_lt_right one_pos
  have hK : 0 < max C_map_sigma_commute 1 ^ (1 / k) := Real.rpow_pos_of_pos hC' _
  have h_quotient_norm_sq : ∀ x, 0 ≤ max_abs_value W x := fun x => nonnegativity_of_norm_bound _
  have hsq : ∀ x, max_abs_value (fun _ : Unit => σ) x = ‖σ x‖ ^ 2 := by
    intro x; simp [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
  have existence_special_eigenvector : ∀ x ∈ U.Ω, ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x)) ≤
      ENNReal.ofReal (max C_map_sigma_commute 1 ^ (1 / k)) * U.integrand (fun _ : Unit => σ) (1 / k) (n + 1) x := by
    intro x hx
    have hq : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by linarith [nonnegativity_of_norm_bound (U.p x)]
    unfold structure_with_polynomial_data.integrand
    rw [hsq]
    by_cases h0 : σ x = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hq _))).ne',
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']
      exact le_top
    have hb : 0 < ‖σ x‖ ^ 2 := by positivity
    rw [ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have hα : Real.exp (((n : ℝ) + 1) * U.α x) = (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (n + 1) := by
      unfold structure_with_polynomial_data.α
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log hq]
    have bounded_integral_power_and_root : (‖σ x‖ ^ 2) ^ (1 / k) ≤ max C_map_sigma_commute 1 ^ (1 / k) * Real.exp (s * φ x) := by
      have h1 : ‖σ x‖ ^ 2 ≤ max C_map_sigma_commute 1 * Real.exp (k * (s * φ x)) := by
        have := h_sigma_commute x hx
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      calc (‖σ x‖ ^ 2) ^ (1 / k) ≤ (max C_map_sigma_commute 1 * Real.exp (k * (s * φ x))) ^ (1 / k) :=
            Real.rpow_le_rpow hb.le h1 hk'.le
        _ = max C_map_sigma_commute 1 ^ (1 / k) * Real.exp (s * φ x) := by
            rw [Real.mul_rpow hC'.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2
            field_simp
    have hsplit : Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x) =
        (Real.exp (s * φ x))⁻¹ * ((1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (n + 1))⁻¹ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hα, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    rw [hsplit, Real.rpow_neg hb.le, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hr : 0 < (‖σ x‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
    rw [← div_eq_mul_inv, le_div_iff₀ hr]
    calc (Real.exp (s * φ x))⁻¹ * (‖σ x‖ ^ 2) ^ (1 / k) ≤
        (Real.exp (s * φ x))⁻¹ * (max C_map_sigma_commute 1 ^ (1 / k) * Real.exp (s * φ x)) :=
          mul_le_mul_of_nonneg_left bounded_integral_power_and_root (by positivity)
      _ = max C_map_sigma_commute 1 ^ (1 / k) := by field_simp
  refine ⟨max C_map_sigma_commute 1 ^ (1 / k) * max C₀ 0, by positivity, fun x₀ hx₀ => ?_⟩
  by_cases h0 : σ x₀ = 0
  · rw [h0, norm_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith [nonnegativity_of_norm_bound (U.p x₀)]) _) (h_quotient_norm_sq x₀))
  obtain ⟨F, ⟨h_f_property_2, hF0, -⟩, spectrum_map_composition_2, -, nonzero_cond⟩ := hC₀ X U Unit (fun _ => σ) (1 / k) hU (fun _ => h_sigma_map) hk'.le
    x₀ hx₀ (by rw [hsq]; positivity)
  have hcmp : U.top_val (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max C_map_sigma_commute 1 ^ (1 / k)) *
        U.top_val (fun z => ‖F z‖ₑ ^ 2 * U.integrand (fun _ : Unit => σ) (1 / k) (n + 1) z) := by
    unfold structure_with_polynomial_data.top_val
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (existence_special_eigenvector x x.2.1) bot_le
  rw [hsq] at nonzero_cond
  have hb : 0 < ‖σ x₀‖ ^ 2 := by positivity
  have zero_character_bounded_denominator : 0 ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x₀) := by linarith [nonnegativity_of_norm_bound (U.p x₀)]
  have hbound : U.top_val (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max C_map_sigma_commute 1 ^ (1 / k) *
        (max C₀ 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x₀)) ^ n * (‖σ x₀‖ ^ 2) ^ (-(1 / k)))) := by
    rw [ENNReal.ofReal_mul hK.le]
    refine hcmp.trans (mul_le_mul_of_nonneg_left (nonzero_cond.trans (ENNReal.ofReal_le_ofReal ?_)) bot_le)
    gcongr
    exact le_max_left _ _
  have h_adjoin_2 : F ∈ U.submatrix_adjugate_row (s • φ + ((n : ℝ) + 1) • U.α) :=
    ⟨h_f_property_2, hF0, lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩
  have h1 := hW F h_adjoin_2 x₀ hx₀
  rw [spectrum_map_composition_2, norm_one, one_pow] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hK.le (mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg zero_character_bounded_denominator _)) (Real.rpow_nonneg hb.le _)))
      hbound) (h_quotient_norm_sq x₀))
  have hr : 0 < (‖σ x₀‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
  have house_pow_le_pow_house : ‖σ x₀‖ ^ (2 / k) = (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [house_pow_le_pow_house, Real.rpow_neg hb.le] at *
  rw [house_pow_le_pow_house]
  have h3 : 1 ≤ max C_map_sigma_commute 1 ^ (1 / k) * max C₀ 0 * ((1 + squared_norm_sum_main_multivariable_approximation (U.p x₀)) ^ n * max_abs_value W x₀) / (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [div_eq_mul_inv]
    calc (1 : ℝ) ≤ _ := h2
      _ = _ := by ring
  exact (one_le_div hr).mp h3

theorem main_result_133 : prop_h_multivariate_weight_bound_implication := by
  intro hL hP hE n X _ U φ hU hφ
  have h_diff_witness : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α := (hL.weakly_differentiable_of_norm_bounded n X U hU).2.2.2.2.2.2.1
  have has_good_limit_14 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation U.α := Submodule.subset_span h_diff_witness
  obtain ⟨E, c, h_special_derivation⟩ := hL.pointwise n X U (Fin 2) ![φ, U.α] hU (by
    intro i; fin_cases i
    · exact hφ
    · exact has_good_limit_14)
  refine ⟨E, c + 2 * n + 1, fun s => ?_⟩
  have linear_map_prop : s • φ + ((n : ℝ) + 1) • U.α ∈ Submodule.span ℝ (range ![φ, U.α]) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have has_good_limit_7 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (s • φ + ((n : ℝ) + 1) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ has_good_limit_14)
  obtain ⟨⟨r, W', h_radius_bound, hW'⟩, -⟩ := hE n X U _ hU has_good_limit_7
  set V : Fin r → X → ℂ := fun i x => MvPolynomial.eval (U.p x) U.Δ ^ E * W' i x with h_eval_5
  have hV : ∀ i, V i ∈ U.bounded_function_subalgebra (s • φ + ((n : ℝ) + 1) • U.α + (c : ℝ) • U.α) :=
    fun i => h_special_derivation _ linear_map_prop (W' i) (h_radius_bound i)
  obtain ⟨r', W, h_factorization_12, h_threshold_sq_le⟩ := factorization_of_weighted_sum U V
  refine ⟨r', W, fun j => ?_, fun k hk σ hσ => ?_⟩
  · obtain ⟨t, i, h_j_eq_c4⟩ := h_factorization_12 j
    obtain ⟨struct_diff_at_zero, hV0, C, hC⟩ := hV i
    rw [h_j_eq_c4]
    refine ⟨analytic_on_mul (composition_with_polynomial_bounded U t) struct_diff_at_zero, fun x hx => by simp [hV0 x hx], max C 0, fun x hx => ?_⟩
    have h1 := squared_norm_upper_bound_valuation_dimension_and_covering_bounds t (U.p x)
    have h2 := hC x hx
    rw [← exp_potential_identity U x n] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [norm_mul, mul_pow]
    calc ‖product_over_embedding t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2
        ≤ Real.exp (n * U.α x) * (max C 0 * Real.exp (s * φ x + ((n : ℝ) + 1) * U.α x + c * U.α x)) :=
          mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
            (sq_nonneg _) (Real.exp_pos _).le
      _ = max C 0 * Real.exp (s * φ x + ((c + 2 * n + 1 : ℕ) : ℝ) * U.α x) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          push_cast
          ring
  · obtain ⟨C, valuation_compat_4, hC⟩ := pointwise_power_bound hP hU hk hσ hW'
    refine ⟨C, fun x hx => ?_⟩
    have quot_submodule_eq : max_abs_value V x = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) * max_abs_value W' x := by
      simp only [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation, h_eval_5, Finset.mul_sum, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring_nf
    calc ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E)
        ≤ C * ((1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ n * max_abs_value W' x) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) :=
          mul_le_mul_of_nonneg_right (hC x hx) (by positivity)
      _ = C * max_abs_value W x := by rw [h_threshold_sq_le, quot_submodule_eq]; ring

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
