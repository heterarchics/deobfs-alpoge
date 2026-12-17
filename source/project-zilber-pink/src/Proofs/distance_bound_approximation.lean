module

public import Proofs.equivariant_approximation_bound

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation (projection_coincidence_under_independence)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (energy_inequality_under_approximation quadratic_bound_via_local_section)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
open normed_smul_metric_space sieve_projection_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem distance_bound_via_parameters [Fintype Γ] [AddCommGroup Γ] {x : (saturation_set → Γ) → W.M.F} (hx : eqv_and_measurable_structure x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • gamma_condition W E) {E : saturation_set → Γ} (hE : proper_analytic_action_data E) {y : W.M.F} (hy : stabilizer_of_coloring E y)
    {β γ Q : ℝ} (low : approx_shift_invariance β x E id y) (high : approx_pair_shift_probabilistic_independence_bounds_2 β (transport_y_along_coloring E y) x)
    (hγ : p_adic_norm_formula (proj_onto_set y) + β ≤ γ) (hQ : p_adic_norm_formula (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := section_action_is_equiv_and_identity hE hy
  have hb := energy_inequality_under_approximation eqv hx high hE
  rw [base] at hb
  have ha := quadratic_bound_via_local_section hx h hE.1 (f := id) hE hy low
  rw [Function.id_comp, hermitian_trace_form_symmetric] at ha
  obtain ⟨E', h_k_exists_3, i'⟩ := integer_module_rank_bound Γ hE.1
  have hβ : 0 ≤ β := dist_nonneg.trans (low E' h_k_exists_3 i')
  have hd := dist_sq_expansion_normed_cone_structure y (x E)
  have h₀ := norm_nonneg_normed_cone_structure_3 (x E)
  have h₁ := norm_nonneg_normed_cone_structure_3 (proj_onto_set y)
  have sq := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 y) (hb.trans (by linarith : _ ≤ p_adic_norm_formula (x E) + γ)) 2
  rw [← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ γ)])

section admissible_sequence_structure
variable {lam η τ κ ℓ δ π : ℝ} {T : flat_sequence W n lam η} (ok : base_change_data (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p)
  {j : ℕ} (hj : j < n) {yh : (saturation_set → ZMod (p ^ n)) → W.M.F} (mid : approx_condition_D T j δ yh)
  {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {Y_sum_component : W.M.F}
  (unique_derivation_implies_homogeneous_irreducibility : Y_sum_component = weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η lam) fun v => yh (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : p_adic_norm_formula (proj_onto_set Y_sum_component) ≤ π)
include mid hE
omit [W.IsDense] in
theorem swap_preserves_relation_weighted_triple_approximation (v : ℤ) : stabilizer_of_coloring (pair_height_add E₁ E₂) (yh (height_inv_real_le_two E₁ E₂ v)) :=
  (mid.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE v)).1).mono
    (scaled_difference_preserves_property (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _) v)

include ok hp hj unique_derivation_implies_homogeneous_irreducibility hπ
theorem lower_bound_for_combined_parameter (hτ : 0 ≤ τ) :
    approx_shift_invariance (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (height_inv_real_le_two E₁ E₂ 6) id
      (preserves_truncation (height_inv_real_le_two E₁ E₂ 6) Y_sum_component) := by
  refine main_counting_estimate_with_move ok hp hj (.inr rfl) hE.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1 (Z_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _)
    (c := fun v => yh (height_inv_real_le_two E₁ E₂ (degree_triple v))) (fun v => swap_preserves_relation_weighted_triple_approximation mid hE _) (fun v L hL iL => ?_) unique_derivation_implies_homogeneous_irreducibility hπ
    (scaled_difference_preserves_property (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _) 6) ((prob_of_false fun _ h => h rfl).trans_le hτ)
  have lv := scaled_difference_preserves_property (array_satisfies_property_with_shift E₁ E₂) (Z_satisfies_property_with_shift E₁ E₂) (degree_triple v)
  exact mid.low L _ (lin_indep_pair_nonzero hL (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE (degree_triple v))).1 (indep_of_measurable_left iL lv))

theorem upper_bound_for_combined_parameter :
    approx_pair_shift_probabilistic_independence_bounds_2 (3 * δ + 2 * √(20 * lam * ℓ * π)) (transport_y_along_coloring (height_inv_real_le_two E₁ E₂ 6) (preserves_truncation (height_inv_real_le_two E₁ E₂ 6) Y_sum_component))
      (T.q j) := by
  have hG := T.G_satisfies_property j hj.le
  have hq := T.h_eqv_measurable j hj
  obtain ⟨A, hA, hi⟩ := integer_module_rank_bound (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : saturation_set → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : saturation_set → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : proper_analytic_action_data (pair_height_add A₁ A₂) := hA
  replace hi : Indep (pair_height_add E₁ E₂) (pair_height_add A₁ A₂) := hi.symm
  obtain ⟨σ, σ₁, σ₂, σA⟩ := exists_simultaneous_shift_two hE hi (array_satisfies_property_with_shift A₁ A₂) (Z_satisfies_property_with_shift A₁ A₂)
  have lE := scaled_difference_preserves_property (array_satisfies_property_with_shift E₁ E₂) (Z_satisfies_property_with_shift E₁ E₂)
  have lambda_slope := scaled_difference_preserves_property (array_satisfies_property_with_shift A₁ A₂) (Z_satisfies_property_with_shift A₁ A₂)
  have sub_zero_one := fun s => (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE s)).1
  have pi_pow_mem_A := fun s => (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA s)).1
  have h_proper_analytic_data := fun s => lin_indep_pair_nonzero (sub_zero_one s) (pi_pow_mem_A s) (indep_of_measurable_left (indep_of_measurable_right hi (lE s)) (lambda_slope s))
  have h_indep_bound_6 := (indep_pair_iff_probabilistic_independence_bounds_3.1 hA).2.1
  have h_indep_pair_bound_3 := (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1
  have shift_property : ∀ s, loc_action σ (height_inv_real_le_two E₁ E₂ s) = fun ω => height_inv_real_le_two E₁ E₂ s ω + height_inv_real_le_two A₁ A₂ s ω := fun s => by
    rw [shift_commutes_with_group_action, σ₁, σ₂, shift_additive_decomposition_weighted_triple_approximation_3]
  have stabilizer_fixed_points : ∀ s, loc_action σ (height_inv_real_le_two A₁ A₂ s) = height_inv_real_le_two A₁ A₂ s := fun s => stabilizer_preserves_compatible σA (lambda_slope s)
  have main := dist_bound_under_move_and_flat_conditions ok hp hj (.inl rfl) hA hi.symm h_indep_pair_bound_3 (Z_satisfies_property_with_shift _ _)
    (c := fun v => yh (height_inv_real_le_two E₁ E₂ (degree_triple v))) (fun v => swap_preserves_relation_weighted_triple_approximation mid hE _) σ (δ := δ) ?_ (fun v => ?_)
    unique_derivation_implies_homogeneous_irreducibility hπ
  rotate_left
  · rw [smul_add_distributive, hG.eqv σ _ h_indep_bound_6, hG.eqv σ _ h_indep_pair_bound_3, stabilizer_preserves_compatible σA (Z_satisfies_property_with_shift _ _), σ₂, op_commutativity,
      T.h_le_refl j hj.le _ _ (lin_indep_pair_nonzero h_indep_pair_bound_3 h_indep_bound_6 (indep_of_measurable_left (indep_of_measurable_right hi (Z_satisfies_property_with_shift _ _))
        (Z_satisfies_property_with_shift _ _))), op_commutativity]
  · rw [smul_add_distributive, smul_comm σ, (T.transform_G_has_property j hj).eqv σ _ (pi_pow_mem_A _), stabilizer_fixed_points, mid.eqv σ _ (sub_zero_one _), shift_property]
    simpa only [op_commutativity] using mid.high _ _ (h_proper_analytic_data (degree_triple v))
  have h_stabilizer_mem : stabilizer_of_coloring (pair_height_add E₁ E₂) Y_sum_component := unique_derivation_implies_homogeneous_irreducibility ▸ scaled_family_satisfies_condition hp hE.1
    (fun v => predicate_closed_under_addition_sieve_projection_bounds (swap_preserves_relation_weighted_triple_approximation mid hE _) (measurable_smul_closed ((hG.eqv.span_implies h_indep_pair_bound_3).mono (Z_satisfies_property_with_shift _ _)) _)) _
  have scale_integer_matrix : σ • T.q j (height_inv_real_le_two A₁ A₂ 6) = T.q j (height_inv_real_le_two A₁ A₂ 6) := by rw [hq.eqv σ _ (pi_pow_mem_A 6), stabilizer_fixed_points]
  have part : loc_action σ (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6)) =
      pair_height_add (height_inv_real_le_two A₁ A₂ 6) (loc_action σ (height_inv_real_le_two E₁ E₂ 6)) := funext fun ω => Prod.ext (congrFun (stabilizer_fixed_points 6) ω) rfl
  have key : preserves_truncation (height_inv_real_le_two E₁ E₂ 6) Y_sum_component ⊞₂ T.q j (height_inv_real_le_two A₁ A₂ 6) = preserves_truncation (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6))
      ((T.q j (height_inv_real_le_two A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η lam • T.G j A₂) ⊞₂ Y_sum_component) := by
    rw [op_commutativity, indep_mixture_marginalization (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA 6)).2.2 (shift_preserves_independence_weighted_triple_approximation_3 hi.symm 6)
      (lE 6) (hq.valid_implies_well_formed _ (pi_pow_mem_A 6)) (hq.eqv.span_implies (pi_pow_mem_A 6)) ((hG.valid_implies_well_formed _ h_indep_bound_6).smul _)
      (measurable_smul_closed (hG.eqv.span_implies h_indep_bound_6) _) h_stabilizer_mem]
  obtain ⟨eqv, base⟩ := section_action_is_equiv_and_identity (sub_zero_one 6) (holds_for_shifted (height_inv_real_le_two E₁ E₂ 6) Y_sum_component)
  refine equiv_dist_bound_under_addition eqv hq.eqv (h_proper_analytic_data 6) ?_
  rw [← shift_property, section_action_gives_group_action (holds_for_shifted _ Y_sum_component), base, ← scale_integer_matrix, ← smul_add_distributive, scale_integer_matrix, key]
  refine (group_action_projection_contraction (part ▸ fun ω ω' e => ?_) (part ▸ fun ω ω' e => ?_) _).trans main
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (by rw [shift_property]; simp only [e₁, e₂])
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [shift_property] at e₂
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

end admissible_sequence_structure

variable {s : Sc} {T : flat_sequence W n s.lam s.inv_sq} {κ ℓ δ : ℝ}
  (ok : base_change_data (p ^ n) s.lam s.inv_sq (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : lifting_structure_weighted_triple_approximation s (p ^ n) q q')
  {yh : (saturation_set → ZMod (p ^ n)) → W.M.F} (mid : approx_condition_D T j δ yh)
include ok hj mid
omit hp in
theorem distance_bound_for_zmod_combinations {E₁ E₂ E₁' E₂' : saturation_set → ZMod (p ^ n)} {V₁ V₂ : saturation_set → ℤ} (h₁ : zmod_equidistribution_main s E₁ V₁)
    (h₂ : zmod_equidistribution_main s E₂ V₂) (h₁' : zmod_equidistribution_main s E₁' V₁) (h₂' : zmod_equidistribution_main s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.lam_eq • T.G j E₂) (yh E₁' ⊞₂ s.lam_eq • T.G j E₂') ≤
      2 * δ + 2 * (s.lam * κ) := by
  have a := ok.mutual_info_fano_fintype.Z_satisfies_relation mid.eqv mid.up h₁.1 h₁'.1 (two_approximations_agree_mostly h₁ h₁')
  have b := dist_scaled_g_bound (T := T) ok hj h₂ h₂'
  rw [ok.lam_toNNReal_coe_eq] at a
  linarith [shift_preserves_distance_orthogonal_shift_algebra (yh E₁) (s.lam_eq • T.G j E₂) (yh E₁') (s.lam_eq • T.G j E₂')]

include sz in
omit hp in
theorem exists_close_point_for_pair_of_subsets {E₁ E₂ : saturation_set → ZMod (p ^ n)} (h₁ : zmod_equidistribution_main s E₁ (inv_apply_2 B.X))
    (h₂ : zmod_equidistribution_main s E₂ (inv_apply_2 B.Y)) :
    ∃ z : W.M.F, stabilizer_of_coloring (pair_height_add B.X B.Y) z ∧ ∀ E₁' E₂', zmod_equidistribution_main s E₁' (inv_apply_2 B.X) → zmod_equidistribution_main s E₂' (inv_apply_2 B.Y) →
      dist z (yh E₁' ⊞₂ s.lam_eq • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have loc : Loc (pair_height_add B.X B.Y) := (B.equiv_extension_preserves_injectivity sz.two sz.exists_equiv_pair_condition).1
  set u := yh E₁ ⊞₂ s.lam_eq • T.G j E₂
  refine ⟨preserves_truncation (pair_height_add B.X B.Y) u, holds_for_shifted _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have Z_satisfies_relation : dist u (preserves_truncation (pair_height_add B.X B.Y) u) ≤ 2 * δ + 2 * (s.lam * κ) :=
    fixed_point_projection_bound_probabilistic_independence_bounds _ u fun g hg => by
      rw [smul_add_distributive, smul_comm g, mid.eqv g _ h₁.1, (T.G_satisfies_property j hj.le).eqv g _ h₂.1]
      exact distance_bound_for_zmod_combinations ok hj mid (group_action_preserves_lift h₁ loc (by main_implication_chain_3_holds_equivalence_block_matrix_properties) hg) (group_action_preserves_lift h₂ loc (by main_implication_chain_3_holds_equivalence_block_matrix_properties) hg)
        h₁ h₂
  linarith [distance_bound_for_zmod_combinations ok hj mid h₁ h₂ h₁' h₂', dist_triangle_left (preserves_truncation (pair_height_add B.X B.Y) u)
    (yh E₁' ⊞₂ s.lam_eq • T.G j E₂') u]

include hp sz
theorem exists_close_point_with_error_bound : ∃ z : W.M.F, stabilizer_of_coloring (pair_height_add B.X B.Y) z ∧
    (∀ E₁ E₂, zmod_equidistribution_main s E₁ (inv_apply_2 B.X) → zmod_equidistribution_main s E₂ (inv_apply_2 B.Y) →
      dist z (yh E₁ ⊞₂ s.lam_eq • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → p_adic_norm_formula (proj_onto_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z)) ≤ π →
      p_adic_norm_formula (proj_onto_set (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ →
      2 * s.lam * √(n + 1) ≤ Q → ∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Box_g6_eval) →
        dist (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z)) (T.q j E) ≤
          3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.equiv_extension_preserves_injectivity sz.two sz.exists_equiv_pair_condition
  obtain ⟨h_inv_pow6_lower, h_indep_8, h_prob_indep_10⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (sz.polynomial_y_is_valid B 6)
  have J₀ := sz.inverse_j_fifth_nonneg
  have J₁ := sz.share
  obtain ⟨F₀, h_equivariant_sub, equivariant_submodule⟩ := sz.nilpotent_vector_in_span _ h_inv_pow6_lower
  obtain ⟨F, block_determinant_construction, residue_field_alg_inst, F_j_maps_into_G⟩ := exists_uniform_disagreeing (V := real_span_lie _ (inv_apply_2 (def_height_bounds_and_constructions_4 B 6))) h_prob_indep_10
    (fun ω ω' e => by simp only [real_span_lie, inv_apply_2, e]) h_equivariant_sub
  obtain ⟨G₀, complement_exists, h_invariant_complement⟩ := sz.invariant_submodule_complement _ h_indep_8
  obtain ⟨E₂, h_indep_pair_bound_3, indep_shifted_pair_9, h_minimizing⟩ := exists_uniform_disagreeing (V := real_span_lie _ (inv_apply_2 B.Y)) residue_field_alg_inst.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properties) complement_exists
  replace F_j_maps_into_G := F_j_maps_into_G.trans equivariant_submodule
  replace h_minimizing := h_minimizing.trans h_invariant_complement
  have h_indep_shifted_3 : Indep E₂ (pair_height_add F B.Box_g6_eval) := indep_of_measurable_right indep_shifted_pair_9 (array_satisfies_property_with_shift _ _)
  set E₁ := height_inv_real_le_two F E₂ (-6)
  have hE : proper_analytic_action_data (pair_height_add E₁ E₂) :=
    uniformity_scaled_pair (lin_indep_pair_nonzero block_determinant_construction h_indep_pair_bound_3 (indep_of_measurable_left h_indep_shifted_3 (array_satisfies_property_with_shift _ _)).symm) _
  have L₆ : height_inv_real_le_two E₁ E₂ 6 = F := funext fun ω => by simp only [E₁, height_inv_real_le_two]; push_cast; ring
  have p₁ : probability_x (fun ω => E₁ ω ≠ real_span_lie _ (inv_apply_2 B.X) ω) ≤ 5 * s.J⁻¹ ^ 5 :=
    (sz.degree_six_exceptional_bound B F_j_maps_into_G h_minimizing).trans_eq (by ring)
  have h_equidistribution : zmod_equidistribution_main s E₁ (inv_apply_2 B.X) := ⟨(indep_pair_iff_probabilistic_independence_bounds_3.1 hE).1, by linarith⟩
  have h_equidistribution_2 : zmod_equidistribution_main s E₂ (inv_apply_2 B.Y) := ⟨h_indep_pair_bound_3, by linarith⟩
  have zmod_equidist_all_2 : ∀ v : Fin 3, zmod_equidistribution_main s (height_inv_real_le_two E₁ E₂ (degree_triple v)) (inv_apply_2 (def_height_bounds_and_constructions_4 B (degree_triple v))) := fun v =>
    ⟨(indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE _)).1, by linarith [sz.combined_exceptional_bound B p₁ h_minimizing (fin_three_bounded_by_six v)]⟩
  obtain ⟨z, frobenius_lift_degree_bound_result, Z_satisfies_relation⟩ := exists_close_point_for_pair_of_subsets ok hj B sz mid h_equidistribution h_equidistribution_2
  refine ⟨z, frobenius_lift_degree_bound_result, Z_satisfies_relation, fun π e γ Q he hπ h_refine hγ hQ E hat => ?_⟩
  set u := box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z
  set Y_sum_component := weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) fun v => yh (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ s.lam_eq • T.G j E₂ with unique_derivation_implies_homogeneous_irreducibility
  have fl : ∀ v : Fin 3, stabilizer_of_coloring (pair_height_add E₁ E₂) (yh (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ s.lam_eq • T.G j E₂) := fun v =>
    predicate_closed_under_addition_sieve_projection_bounds (swap_preserves_relation_weighted_triple_approximation mid hE _) (measurable_smul_closed (((T.G_satisfies_property j hj.le).eqv.span_implies h_indep_pair_bound_3).mono (Z_satisfies_property_with_shift _ _)) _)
  have reindex_valuation : ∀ v : Fin 3, dist (yh (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ s.lam_eq • T.G j E₂) (B.g (degree_triple v) • z) ≤ e :=
    fun v => by
      have d := (Z_satisfies_relation _ _ (sz.group_action_preserves_approximation_x B (zmod_equidist_all_2 v)) (sz.group_action_preserves_approximation_y B h_equidistribution_2 (degree_triple v))).trans he
      rw [← _root_.dist_smul (B.g (degree_triple v)), smul_add_distributive, smul_comm (B.g _), mid.eqv _ _ ((zmod_equidist_all_2 v).1.loc_action _),
        (T.G_satisfies_property j hj.le).eqv _ _ (h_indep_pair_bound_3.loc_action _), stabilizer_double_action_identity, stabilizer_double_action_identity, dist_comm] at d
      exact d
  have close : dist Y_sum_component u ≤ 3 * e := (scaled_family_lipschitz_bound hp hE.1 uXY.1 fl (fun v => group_action_stabilizer_invariance B frobenius_lift_degree_bound_result _) _).trans
    ((Finset.sum_le_sum fun v _ => reindex_valuation v).trans_eq (by simp))
  have proj := (conditional_expectation_is_contraction (pair_height_add F B.Box_g6_eval) Y_sum_component u).trans close
  rw [projection_coincidence_under_independence h_indep_shifted_3 (array_satisfies_property_with_shift _ _) ((scaled_family_satisfies_condition hp hE.1 fl _).mono
      (indep_pair_transitivity (scaled_difference_preserves_property (Z_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _) _) (array_satisfies_property_with_shift _ _))),
    projection_coincidence_under_independence (Z := pair_height_add F B.Box_g6_eval) (E := B.Box_g6_eval) (u := u) residue_field_alg_inst.symm (Z_satisfies_property_with_shift _ _)
      ((scaled_family_satisfies_condition hp uXY.1 (fun v => group_action_stabilizer_invariance B frobenius_lift_degree_bound_result _) _).mono (combined_family_relation B 6))] at proj
  have h_norm_le_add : p_adic_norm_formula (proj_onto_set Y_sum_component) ≤ π + 3 * e := (norm_triangle_inequality_via_projection _ _).trans (add_le_add hπ close)
  have low := lower_bound_for_combined_parameter ok hp hj mid hE unique_derivation_implies_homogeneous_irreducibility h_norm_le_add (by positivity)
  have high := upper_bound_for_combined_parameter ok hp hj mid hE unique_derivation_implies_homogeneous_irreducibility h_norm_le_add
  rw [L₆] at low high
  have score_function : 0 ≤ 2 * s.lam * κ := mul_nonneg (mul_nonneg zero_le_two ok.log_sum_nonneg) ok.kappa_is_nonnegative
  have main := distance_bound_via_parameters (γ := γ) (Q := Q) (T.h_eqv_measurable j hj) (T.Q_leq_hom_subgroup j hj) block_determinant_construction (holds_for_shifted F Y_sum_component)
    low (fun X X' h => (high X X' h).trans (le_add_of_nonneg_right score_function))
    (by linarith [norm_triangle_inequality_via_projection (preserves_truncation F Y_sum_component) (preserves_truncation B.Box_g6_eval u)]) ((T.cocycle_norm_bound j hj F block_determinant_construction).trans hQ)
  have last := (ok.mutual_info_fano_fintype.le_distance_bound_with_threshold (T.h_eqv_measurable j hj).eqv (T.Q_leq_hom_subgroup j hj) block_determinant_construction hat.1
    (two_approximations_agree_mostly ⟨block_determinant_construction, F_j_maps_into_G.trans (by linarith)⟩ hat)).trans
      (mul_le_mul_of_nonneg_right ok.upper_bound_epsilon_bound_formulas_2 ok.kappa_is_nonnegative)
  linarith [dist_triangle4 (preserves_truncation B.Box_g6_eval u) (preserves_truncation F Y_sum_component) (T.q j F) (T.q j E),
    dist_comm (preserves_truncation F Y_sum_component) (preserves_truncation B.Box_g6_eval u)]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
