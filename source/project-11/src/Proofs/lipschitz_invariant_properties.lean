import Proofs.group_action_approx_independence
import Proofs.normed_cone_structure_laws
import Proofs.sup_convolution_lattice
import Proofs.convolution_step_bounds
import Proofs.submodule_vanishing_filter
import Proofs.admissible_group_action
import Proofs.lattice_approximation_conjunction

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.group_action_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private theorem comp_commutes_with_map {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure φ) (hc : Continuous φ) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_structure_entropy_decomposition_determinant.ball_map f boolean_component_weight ht (step_function_structure_entropy_decomposition_determinant.comp φ h x) = step_function_structure_entropy_decomposition_determinant.comp φ h (step_function_structure_entropy_decomposition_determinant.ball_map f boolean_component_weight ht x) := by
  ext a
  rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_top h _ h1, step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_top h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_bot h _ h2,
      step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_bot h _ h2, step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps f boolean_component_weight]
  push Not at h1 h2
  obtain ⟨b₀, hb₀⟩ := h1
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b₀, fun b hb =>
    le_of_not_gt fun hlt => (hb.trans (h.mono hlt.le)).not_gt hb₀⟩
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) :=
    (isClosed_le continuous_const hc).csInf_mem h2 hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_iff_eq h _ hiff, step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_iff_eq h _ hiff]
  rfl

theorem surjective_lift_from_main_hypothesis (hV : main_hypothesis_conjunction_multivariate_polynomial_homogeneous) : surjective_lift_prop := by
  intro A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP theta_in_nonunits E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  rw [Finset.mem_union, not_or] at theta_in_nonunits
  obtain ⟨hs, hc⟩ := hM P hP theta_in_nonunits.2
  have h_k_exists := hH _ F E p Z (Φ P) hE hs hc
  refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP theta_in_nonunits.1 _ h_k_exists⟩
  rw [hw P hP _ g h_k_exists.1]
  congr 1
  funext β ω
  exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem additivity_from_main_conjunction (hR : lattice_approximation.main_conjunction_of_thirty_three_properties) : additivity_prop := by
  intro A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP theta_in_nonunits E hE => ?_⟩
  · calc ((B ∪ B' ∪ C).card : ℝ) ≤ B.card + B'.card + C.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ m + m' + S.alpha_real_definition := by gcongr
  simp only [Finset.mem_union, not_or] at theta_in_nonunits
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := theta_in_nonunits
  obtain ⟨u, hu, d₁⟩ := hw P hP hP₁ E hE
  obtain ⟨u', hu', d₂⟩ := hw' P hP hP₂ E hE
  refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
  · change (A.res P).map_scalar_mult g (u ⊞₂ u') = u ⊞₂ u'
    rw [admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]
    exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
  · have t := (hc P hP hP₃).2.1
    have bounded_function_finset := entropy_decomposition_determinant.normed_smul_metric_space.shift_isometry (A.res_functorial_map P y) (A.res_functorial_map P y') u u'
    have triangular_map := dist_triangle (A.res_functorial_map P (y ⊞₂ y')) (A.res_functorial_map P y ⊞₂ A.res_functorial_map P y') (u ⊞₂ u')
    linarith

theorem scaling_property_proof : scaling_prop := by
  intro A d n S σ _ _ F y e p m ξ ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP theta_in_nonunits E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · change (A.res P).map_scalar_mult g (ξ • u) = ξ • u
    rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [adelic_structure.proj_smul_x, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    exact mul_le_mul_of_nonneg_left hd ξ.coe_nonneg

theorem perturbation_property_proof : perturbation_prop := by
  intro A d n S σ _ _ F y y' e e' p m ⟨B, hB, hw⟩ hd
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hw P hP theta_in_nonunits E hE
  refine ⟨u, hu, ?_⟩
  have realized_L_lipschitz : dist (A.res_functorial_map P y') (A.res_functorial_map P y) ≤ dist y' y := by
    simpa using (entropy_decomposition_determinant.adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.res_functorial_map P y') (A.res_functorial_map P y) u]

theorem proves_invariant_under_lipschitz_composition : invariant_under_lipschitz_composition := by
  intro A d n S σ _ _ F y e p m φ hφ hL ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP theta_in_nonunits E hE
  refine ⟨step_function_structure_entropy_decomposition_determinant.comp φ hφ u, fun g hg => ?_, ?_⟩
  · exact (comp_commutes_with_map ⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩
      ((A.res P).log_bound_invariant g Unit) (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous
      u).trans (congrArg (step_function_structure_entropy_decomposition_determinant.comp φ hφ) (hu g hg))
  · have h_main_bound_2 : A.res_functorial_map P (step_function_structure_entropy_decomposition_determinant.comp φ hφ y) = step_function_structure_entropy_decomposition_determinant.comp φ hφ (A.res_functorial_map P y) :=
      comp_commutes_with_map (A.red P (ι := Unit)) (A.preserves_lattice_configuration_box_element P) (A.red_preserves_top_submodule_elimination_and_entropy_2 P) hφ hL.continuous y
    rw [h_main_bound_2]
    simpa using ((step_function_structure_entropy_decomposition_determinant.comp_lipschitz hφ hL).dist_le_mul _ _).trans (by simpa using hd)

end multivariate_polynomial_homogeneous.group_action_approximation
