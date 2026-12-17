import Proofs.orbit_symmetry_extension
import Proofs.normed_cone_structure_laws
import Proofs.sup_convolution_lattice
import Proofs.convolution_step_bounds
import Proofs.submodule_vanishing_filter
import Proofs.admissible_group_action

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.row_op_closed_property
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.ultraproduct_transfer_framework

theorem comp_commutes_with_transform {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure φ) (hc : Continuous φ) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_structure_entropy_decomposition_determinant.ball_map f boolean_component_weight ht (step_function_structure_entropy_decomposition_determinant.comp φ h x) = step_function_structure_entropy_decomposition_determinant.comp φ h (step_function_structure_entropy_decomposition_determinant.ball_map f boolean_component_weight ht x) := by
  ext a
  rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_top h _ h1, step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_top h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_bot h _ h2, step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_bot h _ h2,
      step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps f boolean_component_weight]
  push_neg at h1 h2
  obtain ⟨index_three, corollary_Q⟩ := h1
  obtain ⟨exponential_size_bound, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨index_three, fun b hb => by
    by_contra hlt
    push_neg at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 corollary_Q)⟩
  have kernel_nonzero : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨exponential_size_bound, hb1⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.csInf_mem kernel_nonzero hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_iff_eq h _ hiff, step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_step_iff_eq h _ hiff]
  all_goals exact rfl

theorem implication_chain_to_additive_approximation : axioms_hypotheses_master_imply_additive_approximation := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP theta_in_nonunits E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at theta_in_nonunits
    obtain ⟨hs, hc⟩ := hM P hP theta_in_nonunits.2
    have h_k_exists_2 := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP theta_in_nonunits.1 _ h_k_exists_2⟩
    rw [hw P hP _ g h_k_exists_2.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem implication_chain_to_subadditivity_approximation : axioms_hypotheses_master_imply_subadditivity_approximation := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP theta_in_nonunits E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at theta_in_nonunits
    obtain ⟨⟨hP1, hP2⟩, h_theta_2⟩ := theta_in_nonunits
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · show (A.res P).map_scalar_mult g (u ⊞₂ u') = u ⊞₂ u'
      rw [admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have t := (hc P hP h_theta_2).2.1
      have bounded_function_finset := entropy_decomposition_determinant.normed_smul_metric_space.shift_isometry (A.res_functorial_map P y) (A.res_functorial_map P y') u u'
      have triangular_map := dist_triangle (A.res_functorial_map P (y ⊞₂ y')) (A.res_functorial_map P y ⊞₂ A.res_functorial_map P y') (u ⊞₂ u')
      linarith

theorem implication_chain_to_scalar_mul_approximation : axioms_hypotheses_imply_scalar_mul_approximation := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP theta_in_nonunits E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).map_scalar_mult g (ξ • u) = ξ • u
    rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [adelic_structure.proj_smul_x, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg

theorem main_implication_a_implies_b_implies_m : axioms_hypotheses_imply_perturbation_approximation := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP theta_in_nonunits E hE
  refine ⟨u, hu, ?_⟩
  have realized_L_lipschitz : dist (A.res_functorial_map P y') (A.res_functorial_map P y) ≤ dist y' y := by
    simpa using (entropy_decomposition_determinant.adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element (A := A) P).dist_le_mul y' y
  have triangular_map := dist_triangle (A.res_functorial_map P y') (A.res_functorial_map P y) u
  linarith

theorem main_implication_chain_two_approximation_implication_chains : axioms_hypotheses_imply_lipschitz_composition_approximation := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP theta_in_nonunits E hE
  refine ⟨step_function_structure_entropy_decomposition_determinant.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := comp_commutes_with_transform (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
        (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).log_bound_invariant g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (step_function_structure_entropy_decomposition_determinant.comp φ hφ) (hu g hg))
  · have e1 : A.res_functorial_map P (step_function_structure_entropy_decomposition_determinant.comp φ hφ y) = step_function_structure_entropy_decomposition_determinant.comp φ hφ (A.res_functorial_map P y) :=
      comp_commutes_with_transform (A.red P (ι := Unit)) (A.preserves_lattice_configuration_box_element P) (A.red_preserves_top_submodule_elimination_and_entropy_2 P) hφ hL.continuous y
    rw [e1]
    refine ((step_function_structure_entropy_decomposition_determinant.comp_lipschitz hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1

end bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.row_op_closed_property
