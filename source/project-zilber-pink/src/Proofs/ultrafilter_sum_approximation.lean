module
public import Proofs.module_map_filtration_bounds
public import Proofs.monotone_frobenius_valuation
import Proofs.integral_approximation_scaling

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → filtration_structure_filtration_weight_decomposition M) (s : OnePoint K)

private theorem scaled_fraction_inequality {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 2 * (n * (ε / (2 * (n + 1)))) ≤ ε := by
  have h : (0 : ℝ) < 2 * (n + 1) := by positivity
  have e := div_mul_cancel₀ ε h.ne'
  nlinarith [div_pos hε h]

theorem step_preserves_triangle_inequality {V : filtration_structure_filtration_weight_decomposition M} (h : fin_sum_inclusion V (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, fin_sum_inclusion V (z v)) (a : ℝ) :
    fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (V.step a)) (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (V.step a)) (z v) :=
  step_function_structure_entropy_decomposition_determinant.step_preserves_subadditivity N (fun _ => integral_scaling_and_lax_approximation.lax_energy_bound p N z s _) (sum_component p N z s) h a
theorem linear_map_sum_commutes (C : M.filtration_x)
    (h : ∀ j, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (C.c j)) (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (C.c j)) (z v)) :
    C.chain_module_map (limit_of_frobenius_twists p N z s) = limit_of_frobenius_twists p N (fun v => C.chain_module_map (z v)) s := by
  obtain ⟨ρ, hρ⟩ := existence_of_retraction_family C
  have hm : ∀ x : M.F, (C.chain_module_map x).step_mean = x.step_mean := fun x => step_function_structure_entropy_decomposition_determinant.map_preserves_mean _ _ _ x
  refine step_function_structure_entropy_decomposition_determinant.antisymmetry_with (fun a => integral_scaling_and_lax_approximation.lax_monotone_transfer p N z s (fun j : Fin C.n => C.c j.castSucc) ρ
    (C.chain_order_hom Unit) hρ (fun j => h j.castSucc) _ (fun _ _ => rfl) a) ?_
  simp only [hm, sum_component, le_refl]
theorem continuous_sum_approximation {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : lattice_relation_data M, finite_strict_complete_distance.theta_log_map O ≤ δ →
    dist (limit_of_frobenius_twists p N (fun v => step_projection ⊤ O le_top (z v)) s) (step_projection ⊤ O le_top (limit_of_frobenius_twists p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := integral_scaling_and_lax_approximation.approximation_existence_step_refinement_convolution_3 N z (ε := ε / 4) (by positivity)
  set B := 2 * (N.card * (A : ℝ)) * (2 * ∑ v ∈ N, p_adic_norm_formula ((z v).is_rat_trunc A))
  have hB : 0 ≤ B := by have := Finset.sum_nonneg fun v (_ : v ∈ N) => norm_nonneg_normed_cone_structure_3 ((z v).is_rat_trunc A); positivity
  refine ⟨(ε ^ 2 / (4 * (B + 1))) ^ 2, by positivity, fun O hO => ?_⟩
  have hr : √(finite_strict_complete_distance.theta_log_map O) ≤ ε ^ 2 / (4 * (B + 1)) :=
    (Real.sqrt_le_sqrt hO).trans_eq (Real.sqrt_sq (by positivity))
  have hq : B * (ε ^ 2 / (4 * (B + 1))) ≤ (ε / 2) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
  have hmid := (integral_scaling_and_lax_approximation.squared_distance_bound_integral_scaling_and_lax_approximation p N (fun v => (z v).is_rat_trunc A) s A.coe_nonneg
    (fun v _ => step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps (z v) A) O).trans ((mul_le_mul_of_nonneg_left hr hB).trans hq)
  rw [pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero] at hmid
  have h1 := (sum_dist_le_sum_dist p N (fun v => step_projection ⊤ O le_top (z v)) (fun v => step_projection ⊤ O le_top ((z v).is_rat_trunc A)) s).trans
    (Finset.sum_le_sum fun v _ => step_projection_lipschitz ⊤ O le_top (z v) ((z v).is_rat_trunc A))
  have h3 := (step_projection_lipschitz ⊤ O le_top _ _).trans (sum_dist_le_sum_dist p N (fun v => (z v).is_rat_trunc A) z s)
  simp only [dist_comm ((z _).is_rat_trunc A)] at h3
  linarith [dist_triangle4 (limit_of_frobenius_twists p N (fun v => step_projection ⊤ O le_top (z v)) s)
    (limit_of_frobenius_twists p N (fun v => step_projection ⊤ O le_top ((z v).is_rat_trunc A)) s) (step_projection ⊤ O le_top (limit_of_frobenius_twists p N (fun v => (z v).is_rat_trunc A) s))
    (step_projection ⊤ O le_top (limit_of_frobenius_twists p N z s)), dist_comm (limit_of_frobenius_twists p N (fun v => step_projection ⊤ O le_top ((z v).is_rat_trunc A)) s)
    (step_projection ⊤ O le_top (limit_of_frobenius_twists p N (fun v => (z v).is_rat_trunc A) s))]
theorem dist_truncation_bound_probabilistic_independence_bounds (A : ℝ≥0) : dist (limit_of_frobenius_twists p N z s) ((limit_of_frobenius_twists p N z s).is_rat_trunc (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).is_rat_trunc A) := by
  have hw : (limit_of_frobenius_twists p N (fun v => (z v).is_rat_trunc A) s).bounded_support_step ((N.card * A : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    exact integral_scaling_and_lax_approximation.combined_bound_scales_linearly p N _ s fun v _ => step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps (z v) A
  exact (step_function_structure_entropy_decomposition_determinant.dist_to_truncation_bound_orthogonal_pair_lattice_steps_3 hw).trans (by gcongr; exact sum_dist_le_sum_dist p N z _ s)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{0} K} {M' : finite_strict_complete_distance.{0} K} (U : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).lift_sum_formula ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem ultrafilter_membership_preserved (hx : ∀ v ∈ N, ultrafilter_approximable 𝒰 (x v)) : ultrafilter_approximable 𝒰 fun i => limit_of_frobenius_twists p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := finite_family_approximation_matrix_step_filtration_foundations_3 N hx (ε := ε / (2 * (N.card + 1))) (by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (dist_truncation_bound_probabilistic_independence_bounds p N _ s A).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) zero_le_two).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact scaled_fraction_inequality hε _
theorem neighborhood_preserved_under_sum (hx : ∀ v ∈ N, ultrafilter_approximable 𝒰 (x v)) (y : OnePoint K → filtration_structure_filtration_weight_decomposition M') (hy : ∀ v ∈ N, limit_structure U (x v) (y v)) :
    limit_structure U (fun i => limit_of_frobenius_twists p N (fun v => x v i) s) (limit_of_frobenius_twists p N y s) := by
  obtain ⟨L, hL⟩ := ultrafilter_approximable.convergent_has_limit U hC (ultrafilter_membership_preserved p N s hC x hx)
  suffices e : L = limit_of_frobenius_twists p N y s from e ▸ hL
  refine eq_of_forall_dist_le fun ε hε => ?_
  set δ := ε / (2 * (N.card + 1))
  obtain ⟨e, R, w, hw, box_extension_bound⟩ := integral_scaling_and_lax_approximation.field_large_sieve_bound_2 p N hC hx (ε := δ) (by positivity)
  have hc : ((p : ℝ≥0) ^ e)⁻¹ ≠ 0 := inv_ne_zero
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have ultrafilter_approximable_2 : ∀ v, ultrafilter_approximable 𝒰 (w v) := fun v => bounded_implies_convergent fun i => integral_scaling_and_lax_approximation.bounded_implies_integral_scaling_and_lax_approximation (hw v i)
  have ultrafilter_approx : ∀ v, ultrafilter_approximable 𝒰 fun i => ((p : ℝ≥0) ^ e)⁻¹ • w v i := fun v =>
    bounded_implies_convergent (R := ((p : ℝ≥0) ^ e)⁻¹ * R) fun i => by
      rw [NNReal.coe_mul]; exact (integral_scaling_and_lax_approximation.bounded_implies_integral_scaling_and_lax_approximation (hw v i)).smul _
  choose y' hy' using fun v => ultrafilter_approximable.convergent_has_limit U hC (ultrafilter_approximable_2 v)
  have d1 : dist L (limit_of_frobenius_twists p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) ≤ N.card * δ := by
    refine limit_structure.limit_is_lipschitz hC (ultrafilter_membership_preserved p N s hC x hx) (ultrafilter_membership_preserved p N s hC _ fun v _ => ultrafilter_approx v) hL
      (integral_scaling_and_lax_approximation.scaled_sum_approximation p N s (fun v _ i => hw v i) (fun v _ => hy' v) e) (box_extension_bound.mono fun i hi => ?_)
    refine (sum_dist_le_sum_dist p N _ _ s).trans ((Finset.sum_le_sum hi).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have d2 : dist (limit_of_frobenius_twists p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (limit_of_frobenius_twists p N y s) ≤ N.card * δ := by
    refine (sum_dist_le_sum_dist p N _ _ s).trans
      ((Finset.sum_le_sum fun v boolean_component_weight => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [dist_comm]
    exact limit_structure.limit_is_lipschitz hC (hx v boolean_component_weight) (ultrafilter_approx v) (hy v boolean_component_weight) ((hy' v).smul hc) (box_extension_bound.mono fun i hi => hi v boolean_component_weight)
  linarith [dist_triangle L (limit_of_frobenius_twists p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (limit_of_frobenius_twists p N y s),
    scaled_fraction_inequality hε N.card]
omit hC [Infinite K] in
theorem _root_.entropy_decomposition_determinant.matrix_step_filtration_foundations.neighborhood_iff_image_eq {x : ∀ i, (M i).F} (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (y : M'.F) : limit_structure U x y ↔ y = U.ultralimit x := by
  have h : limit_structure U x (U.ultralimit x) := step_infimum_characterization.2 fun a => (U.ultraproduct_submodule_lattice_hom Unit).ultralimit_step_eq hx a
  exact ⟨fun h' => h'.lift_ae_eq_implies_eq h, fun e => e ▸ h⟩
theorem product_map_commutes_with_ultrafilter_map (hx : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (x v)) :
    limit_of_frobenius_twists p N (fun v => U.ultralimit (x v)) s = U.ultralimit fun i => limit_of_frobenius_twists p N (fun v => x v i) s :=
  (neighborhood_iff_image_eq U (ultrafilter_membership_preserved p N s hC x hx) _).1
    (neighborhood_preserved_under_sum p N s U hC x hx _ fun v boolean_component_weight => (neighborhood_iff_image_eq U (hx v boolean_component_weight) _).2 rfl)
end Ultra
theorem ultrafilter_limit_sum_commutes {I : Type} {𝒰 : Ultrafilter I} (C : I → M.filtration_x) {M' : finite_strict_complete_distance.{0} K}
    (U : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 (fun i => (C i).to_onnf_abbrev) M') {V : filtration_structure_filtration_weight_decomposition M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : fin_sum_inclusion V (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, fin_sum_inclusion V (z v)) :
    (U.map_gen_x fun i => (C i).map_gen_x).to_module_map (limit_of_frobenius_twists p N z s) =
      limit_of_frobenius_twists p N (fun v => (U.map_gen_x fun i => (C i).map_gen_x).to_module_map (z v)) s := by
  have hgr : ∀ i, (C i).map_gen_x.to_module_map (limit_of_frobenius_twists p N z s) = limit_of_frobenius_twists p N (fun v => (C i).map_gen_x.to_module_map (z v)) s := fun i =>
    linear_map_sum_commutes p N z s (C i) fun j => by
      rcases hC i j with hj | hj | ⟨t, hj⟩ <;> rw [hj]
      · simp only [step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, sum_component, le_refl]
      · simp only [step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties, Finset.sum_const_zero, le_refl]
      · exact step_preserves_triangle_inequality p N z s h t
  have top_val_eq : ∀ i, (C i).to_onnf_abbrev.lift_sum_formula ≤ M.lift_sum_formula := fun i => by
    have hlg := (C i).map_gen_x.length_preserved_by_graded Unit ⊤; rw [(C i).map_gen_x.quotient_top_decomposition Unit] at hlg; exact hlg.le
  rw [finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation.cone_map_eq_cofinite_map U _ (limit_of_frobenius_twists p N z s), funext hgr, ← product_map_commutes_with_ultrafilter_map p N s U top_val_eq (fun v i => (C i).map_gen_x.to_module_map (z v))
    fun v _ => finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation.ultrafilter_limit_of_morphism_images (𝒰 := 𝒰) (fun i => (C i).map_gen_x) (z v)]
  exact sum_congr_probabilistic_independence_bounds p N _ _ s fun v _ => (finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation.cone_map_eq_cofinite_map U _ (z v)).symm
end entropy_decomposition_determinant.probabilistic_independence_bounds
