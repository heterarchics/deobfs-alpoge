import Proofs.order_weight_cocycle_props

noncomputable section

open Set Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {E : Type}

private def delta_times_linear_factors (Δ : MvPolynomial (Fin 1) ℂ) (F : Finset ℂ) : MvPolynomial (Fin 1) ℂ :=
  Δ * ∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b)

private def restricted_cover (C : structure_with_polynomial_data E 1) (F : Finset ℂ) : structure_with_polynomial_data E 1 :=
  ⟨{x ∈ C.Ω | C.p x 0 ∉ (F : Set ℂ)}, C.p, delta_times_linear_factors C.Δ F⟩

private theorem eval_delta_times_factors (Δ : MvPolynomial (Fin 1) ℂ) (F : Finset ℂ) (s : lifting_data_valuation_ring_axioms 1) :
    MvPolynomial.eval s (delta_times_linear_factors Δ F) = MvPolynomial.eval s Δ * ∏ b ∈ F, (s 0 - b) := by
  simp [delta_times_linear_factors, map_prod]

private theorem eval_nonzero_iff {Δ : MvPolynomial (Fin 1) ℂ} {F : Finset ℂ} {s : lifting_data_valuation_ring_axioms 1} :
    MvPolynomial.eval s (delta_times_linear_factors Δ F) ≠ 0 ↔ MvPolynomial.eval s Δ ≠ 0 ∧ s 0 ∉ (F : Set ℂ) := by
  rw [eval_delta_times_factors, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp [sub_eq_zero]

private theorem linear_factor_nonzero_order_weight_and_properties (b : ℂ) :
    (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => b + 1) h
  simp at this

private theorem linear_factor_degree_at_least_one (b : ℂ) :
    1 ≤ (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) ℂ).totalDegree := by
  by_contra h
  have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp (not_le.mp h))
  have h1 := congrArg (MvPolynomial.eval fun _ => b) h0
  have h2 := congrArg (MvPolynomial.eval fun _ => b + 1) h0
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self] at h1 h2
  rw [← h1] at h2
  simp at h2

private theorem product_of_linear_factors_degree_and_nonzero (F : Finset ℂ) :
    F.card ≤ (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ).totalDegree ∧
      (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert b F hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb,
      MvPolynomial.totalDegree_mul_of_isDomain (linear_factor_nonzero_order_weight_and_properties b) ih.2]
    exact ⟨by have := linear_factor_degree_at_least_one b; omega, mul_ne_zero (linear_factor_nonzero_order_weight_and_properties b) ih.2⟩

private def restricted_cover_homeomorphism (C : structure_with_polynomial_data E 1) (F : Finset ℂ) [TopologicalSpace E] :
    (restricted_cover C F).Ω ≃ₜ (C.Ω.domRestrict C.p ⁻¹' {ξ : lifting_data_valuation_ring_axioms 1 | ξ 0 ∉ (F : Set ℂ)}) where
  toFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  invFun y := ⟨y.1.1, y.1.2, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem restricted_cover_eval_agrees (C : structure_with_polynomial_data E 1) (F : Finset ℂ) {s : lifting_data_valuation_ring_axioms 1} (hs : s 0 ∉ (F : Set ℂ)) :
    (restricted_cover C F).fiber_of_p s = C.fiber_of_p s := by
  ext x
  simp only [structure_with_polynomial_data.fiber_of_p, restricted_cover, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, -⟩, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨hx, hs⟩, rfl⟩

private theorem restriction_preserves_order_condition (C : structure_with_polynomial_data E 1) (F : Finset ℂ) (φ : E → ℝ) (δ : ℝ) :
    (restricted_cover C F).log_asymptotic_bound φ δ ↔ C.log_asymptotic_bound φ δ := by
  constructor
  · rintro ⟨a, c, h⟩
    let v : lifting_data_valuation_ring_axioms 1 → ℝ := fun s => |∑ᶠ x ∈ C.fiber_of_p s, φ x -
      (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + squared_norm_sum_main_multivariable_approximation s)|
    have frame_derivative_formula : 0 ≤ ∑ b ∈ F, v fun _ => b := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨a, |c| + ∑ b ∈ F, v fun _ => b, fun s hs hsa => ?_⟩
    by_cases hsF : s 0 ∈ (F : Set ℂ)
    · have hs' : s = fun _ => s 0 := funext fun i => by rw [Subsingleton.elim i 0]
      have : v s ≤ ∑ b ∈ F, v fun _ => b := by
        rw [hs']
        exact Finset.single_le_sum (f := fun b => v fun _ => b) (fun _ _ => abs_nonneg _) hsF
      have hc := abs_nonneg c
      exact (le_add_of_nonneg_left hc).trans' this
    · have := h s (eval_nonzero_iff.mpr ⟨hs, hsF⟩) hsa
      rw [restricted_cover_eval_agrees C F hsF] at this
      linarith [le_abs_self c]
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, fun s hs hsa => ?_⟩
    obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := eval_nonzero_iff.mp hs
    rw [restricted_cover_eval_agrees C F pfaffian_as_determinant_of_submatrix]
    exact h s hs1 hsa

variable [TopologicalSpace E]

private theorem restriction_preserves_property_order_weight_and_properties {C : structure_with_polynomial_data E 1} (hC : C.valid_branch_chart) (F : Finset ℂ) :
    (restricted_cover C F).valid_branch_chart := by
  obtain ⟨hΔ, homogeneous_form_eval_diophantine_approximation_main_2, hcov, hfin⟩ := hC
  refine ⟨mul_ne_zero hΔ (product_of_linear_factors_degree_and_nonzero F).2, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hxF⟩
    exact eval_nonzero_iff.mpr ⟨homogeneous_form_eval_diophantine_approximation_main_2 x hx, hxF⟩
  · intro ξ hξ
    obtain ⟨h1, h2⟩ := eval_nonzero_iff.mp hξ
    have hW : IsOpen {ξ : lifting_data_valuation_ring_axioms 1 | ξ 0 ∉ (F : Set ℂ)} :=
      (F.finite_toSet.isClosed.preimage (continuous_apply (0 : Fin 1) :
        Continuous fun ξ : lifting_data_valuation_ring_axioms 1 => ξ 0)).isOpen_compl
    exact ((((hcov ξ h1).restrictPreimage _ h2).subtypeVal_comp _ hW).comp_homeomorph
      (restricted_cover_homeomorphism C F)).to_isEvenlyCovered_preimage
  · intro ξ
    exact (hfin ξ).subset fun x hx => ⟨hx.1.1, hx.2⟩

private theorem norm_difference_bound_order_weight_and_properties (t b : ℂ) : ‖t - b‖ ≤ (1 + ‖b‖) * (1 + ‖t‖ ^ 2) := by
  have h1 := norm_sub_le t b
  have h2 : ‖t‖ ≤ 1 + ‖t‖ ^ 2 := by nlinarith [sq_nonneg (‖t‖ - 1), norm_nonneg t]
  nlinarith [norm_nonneg b, norm_nonneg t, sq_nonneg ‖t‖]

private theorem restriction_preserves_analyticity {C : structure_with_polynomial_data E 1} (hΔ : C.Δ ≠ 0) (F : Finset ℂ) {f : E → ℂ}
    (hf : C.polynomial_growth_holomorphic f) : (restricted_cover C F).polynomial_growth_holomorphic f := by
  obtain ⟨V_smoothness_transfer, a, K, hK⟩ := hf
  refine ⟨fun O σ hσ => V_smoothness_transfer O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1.1, (hσ.2.2 ξ hξ).2⟩⟩, a,
    K * (∏ b ∈ F, (1 + ‖b‖)) ^ a, fun x hx => ?_⟩
  have hN : squared_norm_sum_main_multivariable_approximation (C.p x) = ‖C.p x 0‖ ^ 2 := by simp [squared_norm_sum_main_multivariable_approximation]
  have hP : 0 ≤ ∏ b ∈ F, (1 + ‖b‖) := Finset.prod_nonneg fun b _ => by positivity
  have H_product_rule : ∏ b ∈ F, ‖C.p x 0 - b‖ ≤ (∏ b ∈ F, (1 + ‖b‖)) * (1 + squared_norm_sum_main_multivariable_approximation (C.p x)) ^ F.card := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => hN ▸ norm_difference_bound_order_weight_and_properties _ _
  have total_coeff_degree : a * (C.Δ.totalDegree + 1) + a * F.card ≤ a * ((restricted_cover C F).Δ.totalDegree + 1) := by
    have : (restricted_cover C F).Δ.totalDegree = C.Δ.totalDegree +
        (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ).totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hΔ (product_of_linear_factors_degree_and_nonzero F).2
    rw [← mul_add, this]
    exact Nat.mul_le_mul_left a (by have := (product_of_linear_factors_degree_and_nonzero F).1; omega)
  have h1 := hK x hx.1
  have hpos : 0 < 1 + squared_norm_sum_main_multivariable_approximation (C.p x) := by rw [hN]; positivity
  have hK0 : 0 ≤ K := by
    have := (mul_nonneg (pow_nonneg (norm_nonneg _) a) (norm_nonneg (f x))).trans h1
    exact nonneg_of_mul_nonneg_left this (pow_pos hpos _)
  calc ‖MvPolynomial.eval ((restricted_cover C F).p x) (restricted_cover C F).Δ‖ ^ a * ‖f x‖
      = (‖MvPolynomial.eval (C.p x) C.Δ‖ ^ a * ‖f x‖) * (∏ b ∈ F, ‖C.p x 0 - b‖) ^ a := by
        change ‖MvPolynomial.eval (C.p x) (delta_times_linear_factors C.Δ F)‖ ^ a * ‖f x‖ = _
        rw [eval_delta_times_factors, norm_mul, norm_prod, mul_pow]
        ring
    _ ≤ (K * (1 + squared_norm_sum_main_multivariable_approximation (C.p x)) ^ (a * (C.Δ.totalDegree + 1))) *
          ((∏ b ∈ F, (1 + ‖b‖)) * (1 + squared_norm_sum_main_multivariable_approximation (C.p x)) ^ F.card) ^ a :=
        mul_le_mul h1 (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) H_product_rule a)
          (pow_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) a) (mul_nonneg hK0 (pow_nonneg hpos.le _))
    _ = K * (∏ b ∈ F, (1 + ‖b‖)) ^ a * (1 + squared_norm_sum_main_multivariable_approximation (C.p x)) ^ (a * (C.Δ.totalDegree + 1) + a * F.card) := by
        rw [mul_pow, ← pow_mul, pow_add]
        ring
    _ ≤ K * (∏ b ∈ F, (1 + ‖b‖)) ^ a * (1 + squared_norm_sum_main_multivariable_approximation (C.p x)) ^ (a * ((restricted_cover C F).Δ.totalDegree + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
          (le_add_of_nonneg_right (by rw [hN]; positivity)) total_coeff_degree) (mul_nonneg hK0 (pow_nonneg hP a))

private theorem restriction_preserves_real_function_property {C : structure_with_polynomial_data E 1} (hΔ : C.Δ ≠ 0) (F : Finset ℂ) {φ : E → ℝ}
    (hφ : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) : (restricted_cover C F).finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ :=
  Submodule.span_mono (fun _ hB => by
    obtain ⟨r, W, hW, hpos⟩ := hB
    exact ⟨r, W, fun i => restriction_preserves_analyticity hΔ F (hW i), fun x hx => hpos x hx.1⟩) hφ

theorem order_prop_nine : relation_preserves_property_i := by
  intro _ X _ C B hC hB
  obtain ⟨F, rfl⟩ := hB.exists_finset_coe
  exact ⟨delta_times_linear_factors C.Δ F, restriction_preserves_property_order_weight_and_properties hC F, fun f hf => restriction_preserves_analyticity hC.1 F hf,
    fun φ hφ => ⟨restriction_preserves_real_function_property hC.1 F hφ, congrArg sSup (Set.ext fun δ => restriction_preserves_order_condition C F φ δ)⟩⟩

end bounded_height_framework.height_bound_conjectures_2.Order
