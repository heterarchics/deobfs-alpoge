import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ}

private theorem add_one_x {m : ℕ} (E₁ E₂ : product_finite_type → ZMod m) : span_scaled_element E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [span_scaled_element]

private theorem zero_lattice_approximation_construction {m : ℕ} (E₁ E₂ : product_finite_type → ZMod m) : span_scaled_element E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [span_scaled_element]

private theorem digit_projections_independent {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) :
    uniform_random_variable (zmod_digit_extraction p 0 ∘ L) ∧ uniform_random_variable (zmod_divide_by_p p j ∘ L) ∧ Indep (zmod_digit_extraction p 0 ∘ L) (zmod_divide_by_p p j ∘ L) :=
  indep_pair_iff_probabilistic_independence_bounds_2.1 (bijective_image_preserves_property hL (digit_carry_pair_bijective j))

private theorem pre_preserves_property_lattice_approximation_construction_2 {c : ℝ≥0} {x : reduction_structure_residue_map_module_structure W j} (hx : eqv_and_measurable_structure x) : eqv_and_measurable_structure (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := digit_projections_independent hL
  · simp only [pre]
    rw [smul_add_2, smul_comm, group_action_on g e.1, hx.eqv g _ L₁]
    rfl
  · exact (norm_and_null_independent_shift ind ((loc_implies_of_map e.1).smul c) ((config_range_nonempty_closed _).1.smul c _ (satisfies_probabilistic_independence_bounds_2 e.1)) (hx.eqv.holds_operator_norm_indicator_properties L₁)).2
      (hx.phi_satisfies_property _ L₁)

omit [W.IsDense] in
private theorem scalar_mul_preserves_property_lattice_approximation_construction (c : ℝ≥0) : eqv_and_measurable_structure fun E : product_finite_type → ZMod (p ^ j) => c • kernel_quotient_path_construction W E :=
  ⟨fun g E hE => by rw [smul_comm, group_action_on g hE.1], fun _ hE => (loc_implies_of_map hE.1).smul c⟩

omit [W.IsDense] in
private theorem pre_commutes_with_smul (c : ℝ≥0) {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) :
    pre c (fun E : product_finite_type → ZMod (p ^ j) => c • kernel_quotient_path_construction W E) L = c • kernel_quotient_path_construction W L := by
  have split : kernel_quotient_path_construction W L = kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L) ⊞₂ kernel_quotient_path_construction W (zmod_divide_by_p p j ∘ L) :=
    (invariant_under_mutual_refinement (fun _ _ e => (digit_carry_pair_bijective j).1 e) (relation_composition_right (fun y => (zmod_digit_extraction p 0 y, zmod_divide_by_p p j y)) L)).trans
      (independent_gaussian_additivity (digit_projections_independent hL).2.2).1
  simp only [pre]
  rw [split, smul_sup_x]

private theorem pre_monotone_lattice_approximation_construction_2 (mid_bound : pre_composition_identity_lattice_approximation_construction_2) {c : ℝ≥0} {x x' : reduction_structure_residue_map_module_structure W j} (hx : eqv_and_measurable_structure x) (hF : Le x fun E => c • kernel_quotient_path_construction W E)
    (hx' : eqv_and_measurable_structure x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := mid_bound hx hF hx' L L' hL 1
  have zero := mid_bound hx hF hx' L L' hL 0
  rw [add_one_x, add_one_x, h _ _ (independent_pair_map_preservation hL (carry_map_injective j) (carry_map_injective j))] at one
  rw [zero_lattice_approximation_construction, zero_lattice_approximation_construction] at zero
  rw [one, zero]

theorem pre_image_preserves_validity_and_bounds (pre_comp_identity : pre_composition_identity_lattice_approximation_construction_2) : pre_image_preserves_properties := by
  intro p _ _ W _ j c x hx hF
  refine ⟨pre_preserves_property_lattice_approximation_construction_2 hx, fun L L' hL => ?_, fun x' hx' h => pre_monotone_lattice_approximation_construction_2 pre_comp_identity hx hF hx' h⟩
  have := pre_monotone_lattice_approximation_construction_2 pre_comp_identity hx hF (scalar_mul_preserves_property_lattice_approximation_construction c) hF L L' hL
  rwa [pre_commutes_with_smul c (indep_pair_iff_probabilistic_independence_bounds_2.1 hL).2.1] at this

end bounded_height_framework.E.lattice_approximation_construction
