import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ}

private theorem add_one_x {m : ℕ} (E₁ E₂ : saturation_set → ZMod m) : height_inv_real_le_two E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [height_inv_real_le_two]

private theorem zero_lattice_approximation_construction {m : ℕ} (E₁ E₂ : saturation_set → ZMod m) : height_inv_real_le_two E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [height_inv_real_le_two]

private theorem digit_projections_independent {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    proper_analytic_action_data (distribution_concentration_property p 0 ∘ L) ∧ proper_analytic_action_data (divide_to_zmod_p_pow_j p j ∘ L) ∧ Indep (distribution_concentration_property p 0 ∘ L) (divide_to_zmod_p_pow_j p j ∘ L) :=
  indep_pair_iff_probabilistic_independence_bounds_3.1 (bijective_map_preserves_independent hL (digit_trunc_bijective j))

private theorem pre_preserves_property_lattice_approximation_construction_2 {c : ℝ≥0} {x : divisibility_structure W j} (hx : eqv_and_measurable_structure x) : eqv_and_measurable_structure (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := digit_projections_independent hL
  · simp only [pre]
    rw [smul_add_distributive, smul_comm, W_equivariance g e.1, hx.eqv g _ L₁]
    rfl
  · exact (indep_box_projection_eq ind ((loc_implies_of_construction e.1).smul c) ((fixed_set_of_cocycle_nonempty_closed _).1.smul c _ (W_Z_satisfies_predicate e.1)) (hx.eqv.span_implies L₁)).2
      (hx.valid_implies_well_formed _ L₁)

omit [W.IsDense] in
private theorem scaled_function_is (c : ℝ≥0) : eqv_and_measurable_structure fun E : saturation_set → ZMod (p ^ j) => c • gamma_condition W E :=
  ⟨fun g E hE => by rw [smul_comm, W_equivariance g hE.1], fun _ hE => (loc_implies_of_construction hE.1).smul c⟩

omit [W.IsDense] in
private theorem pre_commutes_with_smul (c : ℝ≥0) {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    pre c (fun E : saturation_set → ZMod (p ^ j) => c • gamma_condition W E) L = c • gamma_condition W L := by
  have split : gamma_condition W L = gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ gamma_condition W (divide_to_zmod_p_pow_j p j ∘ L) :=
    (W_eq_of_mutual_equiv (fun _ _ e => (digit_trunc_bijective j).1 e) (measurable_function_is_renaming (fun y => (distribution_concentration_property p 0 y, divide_to_zmod_p_pow_j p j y)) L)).trans
      (indep_pair_map_add_and_orthogonal (digit_projections_independent hL).2.2).1
  simp only [pre]
  rw [split, box_equivariant]

private theorem pre_monotone_lattice_approximation_construction_2 (mid_bound : pre_composition_identity_lattice_approximation_construction_2) {c : ℝ≥0} {x x' : divisibility_structure W j} (hx : eqv_and_measurable_structure x) (hF : Le x fun E => c • gamma_condition W E)
    (hx' : eqv_and_measurable_structure x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := mid_bound hx hF hx' L L' hL 1
  have zero := mid_bound hx hF hx' L L' hL 0
  rw [add_one_x, add_one_x, h _ _ (approximation_mapsto_under_morphisms hL (lift_of_lift_eq_self j) (lift_of_lift_eq_self j))] at one
  rw [zero_lattice_approximation_construction, zero_lattice_approximation_construction] at zero
  rw [one, zero]

theorem pre_image_preserves_validity_and_bounds (pre_comp_identity : pre_composition_identity_lattice_approximation_construction_2) : pre_image_preserves_properties := by
  intro p _ _ W _ j c x hx hF
  refine ⟨pre_preserves_property_lattice_approximation_construction_2 hx, fun L L' hL => ?_, fun x' hx' h => pre_monotone_lattice_approximation_construction_2 pre_comp_identity hx hF hx' h⟩
  have := pre_monotone_lattice_approximation_construction_2 pre_comp_identity hx hF (scaled_function_is c) hF L L' hL
  rwa [pre_commutes_with_smul c (indep_pair_iff_probabilistic_independence_bounds_3.1 hL).2.1] at this

end bounded_height_framework.E.lattice_approximation_construction
