module

public import Proofs.submodule_morphism_bounds
public import Proofs.weight_shift_construction
import Proofs.integral_approximation_scaling

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K)
theorem step_preserves_triangle_inequality {V : weight_support_and_adic_conditions M} (h : inner_product_form V (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, inner_product_form V (z v)) (a : ℝ) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (V.step a)) (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (V.step a)) (z v) :=
  step_function_structure_entropy_decomposition_determinant.step_weighted_sum_inequality N (fun _ => integral_scaling_and_lax_approximation.lax_weight_bound p N z s _) (agg_component_eq_sum p N z s) h a
theorem linear_combination_distributes_over (C : M.filtration_x)
    (h : ∀ j, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (C.c j)) (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (C.c j)) (z v)) :
    C.step_chart_map (limit_of_frobenius_twists p N z s) = limit_of_frobenius_twists p N (fun v => C.step_chart_map (z v)) s := by
  obtain ⟨ρ, hρ⟩ := exists_retraction_characterization C
  refine step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_2 (integral_scaling_and_lax_approximation.lax_morphism_inequality p N z s _ ρ _ hρ (fun j => h _) _ fun _ _ => rfl) ?_
  have mean : ∀ x, (C.step_chart_map x).step_mean = x.step_mean := fun x => step_function_structure_entropy_decomposition_determinant.map_mean_preserved _ _ _ x
  simp only [agg_component_eq_sum, mean, le_refl]
theorem continuity_of_finite_product_map {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : matrix_over_unit M, finite_strict_complete_distance.log_cubed_bound O ≤ δ →
    dist (limit_of_frobenius_twists p N (fun v => step_projection ⊤ O le_top (z v)) s) (step_projection ⊤ O le_top (limit_of_frobenius_twists p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := integral_scaling_and_lax_approximation.approximate_scaled_projection N z (show 0 < ε / 4 by positivity)
  obtain ⟨w, hw⟩ : ∃ w : OnePoint K → weight_support_and_adic_conditions M, w = fun v => (z v).is_unit_dilation A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (N.card * A) * (2 * ∑ v ∈ N, poly_resultant (w v)) := ⟨_, rfl⟩
  have e_base_sequence : 0 ≤ B := hB ▸ mul_nonneg (by positivity) (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => norm_nonneg_normed_cone_structure_2 _))
  refine ⟨((ε / 2) ^ 2 / (B + 1)) ^ 2, by positivity, fun O hO => ?_⟩
  have tail : ∑ v ∈ N, dist (z v) (w v) < ε / 4 := hw ▸ hA
  have h₁ := (dist_agg_le_sum_dist p N (fun v => step_projection ⊤ O le_top (z v)) (fun v => step_projection ⊤ O le_top (w v)) s).trans
    (Finset.sum_le_sum fun v _ => step_projection_lipschitz _ _ _ _ _)
  have h₂ := (step_projection_lipschitz ⊤ O le_top _ _).trans (dist_agg_le_sum_dist p N z w s)
  have h₃ : dist (step_projection ⊤ O le_top (limit_of_frobenius_twists p N w s)) (limit_of_frobenius_twists p N (fun v => step_projection ⊤ O le_top (w v)) s) ≤ ε / 2 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((integral_scaling_and_lax_approximation.lax_distance_squared_bound p N w s A.coe_nonneg (fun v _ => hw ▸ step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support _ _) O).trans ?_)
    have root : √(finite_strict_complete_distance.log_cubed_bound O) ≤ (ε / 2) ^ 2 / (B + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hO⟩
    rw [le_div_iff₀ (by positivity)] at root
    rw [← hB]
    nlinarith [Real.sqrt_nonneg (finite_strict_complete_distance.log_cubed_bound O)]
  have h₄ := dist_triangle4 (limit_of_frobenius_twists p N (fun v => step_projection ⊤ O le_top (z v)) s)
    (limit_of_frobenius_twists p N (fun v => step_projection ⊤ O le_top (w v)) s) (step_projection ⊤ O le_top (limit_of_frobenius_twists p N w s)) (step_projection ⊤ O le_top (limit_of_frobenius_twists p N z s))
  rw [dist_comm] at h₂ h₃
  linarith
theorem product_map_truncation_bound (A : ℝ≥0) : dist (limit_of_frobenius_twists p N z s) ((limit_of_frobenius_twists p N z s).is_unit_dilation (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).is_unit_dilation A) := by
  have exists_bounded : (limit_of_frobenius_twists p N (fun v => (z v).is_unit_dilation A) s).bounded_support_step (N.card * A : ℝ≥0) := by
    simpa using integral_scaling_and_lax_approximation.lax_bounded_by_scaled_radius p N (fun v => (z v).is_unit_dilation A) s fun v _ => step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support (z v) A
  exact (step_function_structure_entropy_decomposition_determinant.dist_to_truncation_bound_orthogonal_pair_lattice_steps_2 exists_bounded).trans (mul_le_mul_of_nonneg_left (dist_agg_le_sum_dist p N z _ s) two_pos.le)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{0} K} {M' : finite_strict_complete_distance.{0} K} (U : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).top_val ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem product_map_preserves_measurable (hx : ∀ v ∈ N, ultrafilter_approximable 𝒰 (x v)) : ultrafilter_approximable 𝒰 fun i => limit_of_frobenius_twists p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := finite_family_approximation_matrix_step_filtration_foundations_2 N hx (show 0 < ε / (2 * N.card + 1) by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (product_map_truncation_bound p N _ s A).trans ?_⟩
  have sum := Finset.sum_le_card_nsmul N _ _ hi
  have e : ε / (2 * N.card + 1) * (2 * N.card + 1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [nsmul_eq_mul] at sum
  nlinarith [show 0 < ε / (2 * N.card + 1) by positivity]
theorem product_map_respects_approximation (hx : ∀ v ∈ N, ultrafilter_approximable 𝒰 (x v)) (y : OnePoint K → weight_support_and_adic_conditions M') (hy : ∀ v ∈ N, limit_structure U (x v) (y v)) :
    limit_structure U (fun i => limit_of_frobenius_twists p N (fun v => x v i) s) (limit_of_frobenius_twists p N y s) := by
  obtain ⟨H, hH⟩ := (product_map_preserves_measurable p N s hC x hx).exists_limit_point U hC
  suffices h : ∀ ε > 0, dist H (limit_of_frobenius_twists p N y s) ≤ 2 * N.card * ε by
    have lim : Tendsto (fun ε : ℝ => 2 * N.card * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 * N.card : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)) ▸ hH
  intro ε hε
  obtain ⟨e, R, w, hw, of_target⟩ := integral_scaling_and_lax_approximation.exists_approximating_sequence_for_embedding p N hC hx hε
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, Q = ((p : ℝ≥0) ^ e)⁻¹ := ⟨_, rfl⟩
  have vandermonde_and_nonvanishing : Q ≠ 0 := hQ ▸ inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  choose W hW using fun v => (bounded_implies_ultracoherent fun i => integral_scaling_and_lax_approximation.support_bound_low (hw v i)).exists_limit_point U hC
  have lim := integral_scaling_and_lax_approximation.integral_preserves_scaled_approximation p N s (fun v _ => hw v) (fun v _ => hW v) e
  rw [← hQ] at of_target lim
  have membership_implies_cauchy : ∀ v, ultrafilter_approximable 𝒰 fun i => Q • w v i := fun v =>
    bounded_implies_ultracoherent (R := Q * R) fun i => (integral_scaling_and_lax_approximation.support_bound_low (hw v i)).smul Q
  have h₁ : dist H (limit_of_frobenius_twists p N (fun v => Q • W v) s) ≤ N.card * ε :=
    hH.tree_dist_le_step_dist hC (product_map_preserves_measurable p N s hC x hx) (product_map_preserves_measurable p N s hC _ fun v _ => membership_implies_cauchy v) lim <| of_target.mono fun i hi =>
      (dist_agg_le_sum_dist p N _ _ s).trans ((Finset.sum_le_card_nsmul N _ _ hi).trans_eq (nsmul_eq_mul _ _))
  have h₂ : dist (limit_of_frobenius_twists p N y s) (limit_of_frobenius_twists p N (fun v => Q • W v) s) ≤ N.card * ε :=
    (dist_agg_le_sum_dist p N _ _ s).trans <| (Finset.sum_le_card_nsmul N _ _ fun v boolean_component_weight =>
      (hy v boolean_component_weight).tree_dist_le_step_dist hC (hx v boolean_component_weight) (membership_implies_cauchy v) ((hW v).smul vandermonde_and_nonvanishing) (of_target.mono fun i hi => hi v boolean_component_weight)).trans_eq
      (nsmul_eq_mul _ _)
  linarith [dist_triangle_right H (limit_of_frobenius_twists p N y s) (limit_of_frobenius_twists p N (fun v => Q • W v) s)]
omit hC [Infinite K] in
theorem _root_.entropy_decomposition_determinant.matrix_step_filtration_foundations.ultrafilter_map_eq_image {x : ∀ i, (M i).F} (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (y : M'.F) : limit_structure U x y ↔ y = U.limit_of_bounded_antitone x := by
  have key : ∀ A : ℝ → (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2).Sub Unit,
      (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
      ∀ b, U.hom.app Unit (A b) = U.mk_word fun i => (x i).step b := fun A hA b => by
    rw [show A b = matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule fun i => (x i).step b from matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun w => (hA b w).trans matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_membership_algebraic_endomorphism_submodule.symm]; rfl
  constructor
  · intro h
    refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
    rw [h (fun b => matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule fun i => (x i).step b) (fun _ _ => matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_membership_algebraic_endomorphism_submodule) a, (U.limit_submodule_lattice_hom Unit).ultrafilter_limit_step_eq_iInf hx]
    rfl
  · rintro rfl A hA a
    rw [(U.limit_submodule_lattice_hom Unit).ultrafilter_limit_step_eq_iInf hx]
    simp only [key A hA, finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation.limit_submodule_cls_apply]
theorem product_map_commutes_with_ultrafilter_map (hx : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (x v)) :
    limit_of_frobenius_twists p N (fun v => U.limit_of_bounded_antitone (x v)) s = U.limit_of_bounded_antitone fun i => limit_of_frobenius_twists p N (fun v => x v i) s :=
  (ultrafilter_map_eq_image U (product_map_preserves_measurable p N s hC x hx) _).1
    (product_map_respects_approximation p N s U hC x hx _ fun v boolean_component_weight => (ultrafilter_map_eq_image U (hx v boolean_component_weight) _).2 rfl)
end Ultra
theorem product_map_commutes_with_valuation {I : Type} {𝒰 : Ultrafilter I} (C : I → M.filtration_x) {M' : finite_strict_complete_distance.{0} K}
    (U : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 (fun i => (C i).full_step_window_sub) M') {V : weight_support_and_adic_conditions M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : inner_product_form V (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, inner_product_form V (z v)) :
    (U.map_gen_x fun i => (C i).map_gen_x).to_module_map (limit_of_frobenius_twists p N z s) =
      limit_of_frobenius_twists p N (fun v => (U.map_gen_x fun i => (C i).map_gen_x).to_module_map (z v)) s := by
  simp only [U.to_submodule_morphism_coe]
  rw [product_map_commutes_with_ultrafilter_map p N s U (fun i => (C i).map_gen_x.top_val.le) (fun v i => (C i).map_gen_x.to_module_map (z v))
    fun v _ => finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded _ _]
  congr 1
  funext i
  refine linear_combination_distributes_over p N z s (C i) fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  · simp only [step_function_structure_entropy_decomposition_determinant.step_fun_top_equals_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul, agg_component_eq_sum, le_refl]
  · simp only [step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2, Finset.sum_const_zero, le_refl]
  · exact step_preserves_triangle_inequality p N z s h t
end entropy_decomposition_determinant.probabilistic_independence_bounds
