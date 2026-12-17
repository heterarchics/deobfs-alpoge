module

public import Proofs.galois_descent_morphism
public import Proofs.extremal_on_restriction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
open normed_smul_metric_space katet_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} (B : hilbert_space_like_structure X)
def graph_edge_set : Set (M.F × M.F) :=
  {g | ∃ δ : bounded_measurable_function (p := p), (∃ s t, s ≠ t ∧ g = ((B.weighted_step_function δ).half_sum_def s, (B.weighted_step_function δ).half_sum_def t)) ∨
    (∃ s, g = ((B.weighted_step_function δ).F (one_point_to_sign_map s), (B.weighted_step_function δ).H (one_point_embedding s))) ∨
      g = ((B.weighted_step_function δ).V, (B.weighted_step_function δ).V')}
theorem distinct_pair_in_edge_set (δ) {s t} (h : s ≠ t) : ((B.weighted_step_function δ).half_sum_def s, (B.weighted_step_function δ).half_sum_def t) ∈ graph_edge_set B :=
  ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem fh_pair_in_set (δ s) : ((B.weighted_step_function δ).F (one_point_to_sign_map s), (B.weighted_step_function δ).H (one_point_embedding s)) ∈ graph_edge_set B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem vv_pair_in_set (δ) : ((B.weighted_step_function δ).V, (B.weighted_step_function δ).V') ∈ graph_edge_set B := ⟨δ, .inr (.inr rfl)⟩
theorem edge_set_implies_relation : ∀ g ∈ graph_edge_set B, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (B.weighted_step_function δ).distinct_index_orthogonality h
  · exact (B.weighted_step_function δ).F_H_compatibility (one_point_pairing_finite_support s) (one_point_embedding_nonvanishing s)
  · exact (B.weighted_step_function δ).V_V_prime_orthogonal
theorem fh_pair_relation (δ ψ s) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((B.weighted_step_function δ).F (one_point_to_sign_map s)) ((B.weighted_step_function δ).H (one_point_embedding s)) ((B.weighted_step_function ψ).F (one_point_to_finsupp s)) :=
  (B.sub_right_in ψ δ).equiv_relation_F_H_pairing (one_point_pairing_finite_support s) (one_point_embedding_nonvanishing s) (one_point_embedding_nonzero s)
    (.inl (first_coord_times_third_eq_zero s))
theorem all_edges_relation_to_V (ψ) : ∀ g ∈ graph_edge_set B, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate g.1 g.2 (B.weighted_step_function ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · have k := (B.sub_right_in δ ψ).equivalent_pair_V_orthogonality
    have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((B.weighted_step_function δ).half_sum_def s) ((B.weighted_step_function δ).half_sum_def t) := (B.weighted_step_function δ).distinct_index_orthogonality h
    refine (o.step_partition_characterization _).2 (le_antisymm (o.determinant_increases_distance _) ?_)
    linarith [o.determinant_increases_distance (B.weighted_step_function ψ).V', ((B.weighted_step_function ψ).V_V_prime_orthogonal.step_partition_characterization _).1 (k s).1,
      ((B.weighted_step_function ψ).V_V_prime_orthogonal.step_partition_characterization _).1 (k t).1, inner_symm_normed_cone_structure ((B.weighted_step_function δ).half_sum_def s) (B.weighted_step_function ψ).V,
      inner_symm_normed_cone_structure ((B.weighted_step_function δ).half_sum_def s) (B.weighted_step_function ψ).V', inner_symm_normed_cone_structure ((B.weighted_step_function δ).half_sum_def t) (B.weighted_step_function ψ).V,
      inner_symm_normed_cone_structure ((B.weighted_step_function δ).half_sum_def t) (B.weighted_step_function ψ).V']
  · rw [galois_descent_heights.V_decomposes_as_sum _ s]
    exact ((B.weighted_step_function δ).F_H_compatibility (one_point_pairing_finite_support s) (one_point_embedding_nonvanishing s)).between_add_closed
      (fh_pair_relation B δ ψ s)
      ((B.sub_right_in ψ δ).equiv_relation_F_H_pairing (one_point_pairing_finite_support s) (one_point_embedding_nonvanishing s) (nonzero_galois_descent_heights s)
        (.inr ⟨1, (one_smul _ _).symm⟩))
  · have k := (B.sub_right_in ψ δ).equivalent_pair_V_orthogonality
    exact (B.weighted_step_function δ).V_V_prime_orthogonal.between_add_closed (by simpa only [at_zero_is_e0] using (k (0 : ZMod p)).2.1)
      (k OnePoint.infty).2.1
def vanishing_on_fh (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, inner_product_form (z s) ((B.weighted_step_function δ).F (one_point_to_sign_map s)) = 0 ∧ inner_product_form (z s) ((B.weighted_step_function δ).H (one_point_embedding s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem vanishing_on_fh.transitive_via (hz : vanishing_on_fh B z) (δ s) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((B.weighted_step_function δ).F (one_point_to_sign_map s)) ((B.weighted_step_function δ).H (one_point_embedding s)) (z s) :=
  (((B.weighted_step_function δ).F_H_compatibility (one_point_pairing_finite_support s) (one_point_embedding_nonvanishing s)).step_partition_characterization _).2
    (by rw [(hz δ s).1, (hz δ s).2, add_zero])
private theorem vanishing_on_fh.z_s_orthogonal_to_fh (hz : vanishing_on_fh B z) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (δ s) :
    inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map ((B.weighted_step_function δ).F (one_point_to_sign_map s))) = 0 ∧
      inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map ((B.weighted_step_function δ).H (one_point_embedding s))) = 0 := by
  obtain ⟨-, h₁, h₂⟩ := relation_triple_preserved_under_embedding σ.d (σ.top_relation (_, _) (fh_pair_in_set B δ s)) (hz.transitive_via δ s)
  exact ⟨h₁.trans (hz δ s).1, h₂.trans (hz δ s).2⟩
theorem vanishing_on_fh.weight_additive_on_sum (hz : vanishing_on_fh B z) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (ψ s) :
    inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.weighted_step_function ψ).V) =
      inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map ((B.weighted_step_function ψ).F (one_point_to_finsupp s))) := by
  have hg := fh_pair_in_set B ψ s
  have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (σ.d.to_module_map ((B.weighted_step_function ψ).F (one_point_to_sign_map s))) (σ.d.to_module_map ((B.weighted_step_function ψ).H (one_point_embedding s))) :=
    σ.top_relation (_, _) hg
  rw [galois_descent_heights.V_decomposes_as_sum _ s, (σ.equivariant_map_additive hg (fh_pair_relation B ψ ψ s)).1,
    valid_params_probabilistic_independence_bounds.additive_pairing o ((o.step_partition_characterization _).1 (relation_triple_preserved_under_embedding σ.d o (fh_pair_relation B ψ ψ s)).1)
      ((o.step_partition_characterization _).1 (relation_triple_preserved_under_embedding σ.d o (hz.transitive_via ψ s)).1), (hz.z_s_orthogonal_to_fh σ ψ s).1, add_zero]
theorem vanishing_on_fh.z_s_V_distance_bound (hz : vanishing_on_fh B z) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (ψ s) :
    inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.weighted_step_function ψ).V) / 2 ≤
      inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map ((B.weighted_step_function ψ).half_sum_def s)) := by
  have hg := fh_pair_in_set B ψ s
  have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (σ.d.to_module_map ((B.weighted_step_function ψ).F (one_point_to_sign_map s))) (σ.d.to_module_map ((B.weighted_step_function ψ).H (one_point_embedding s))) :=
    σ.top_relation (_, _) hg
  have scalar_coefficient_map := (o.step_partition_characterization _).1 (relation_triple_preserved_under_embedding σ.d o (fh_pair_relation B ψ ψ s)).1
  have val_D_L := (o.step_partition_characterization _).1 (relation_triple_preserved_under_embedding σ.d o (hz.transitive_via ψ s)).1
  have e := valid_params_probabilistic_independence_bounds.additive_pairing (x := σ.d.to_module_map ((B.weighted_step_function ψ).F (one_point_to_finsupp s))) (z := σ.d.to_module_map (z s)) o.symm
    (by unfold valid_params_probabilistic_independence_bounds; linarith) (by unfold valid_params_probabilistic_independence_bounds; linarith)
  rw [hz.weight_additive_on_sum σ ψ s, full_equivalence_data.half_sum_def, inverse_isometry_preserves_smul, inner_smul_right_normed_cone_structure,
    (σ.equivariant_map_additive hg (fh_pair_relation B ψ ψ s)).2, e, (hz.z_s_orthogonal_to_fh σ ψ s).2]
  push_cast; linarith
def max_power_def (z : OnePoint (ZMod p) → M.F) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (ψ : bounded_measurable_function (p := p)) : ℝ :=
  ∑ s, inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.weighted_step_function ψ).V)
theorem three_elements_card : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  exact_mod_cast Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem cross_term_vanishes_galois_descent_heights [IsAlgClosed K] (hM : M.top_val = 1) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) {u}
    (hu : (B.weighted_step_function u).is_extremal_condition) :
    norm_at_infty (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.to_module_map ((B.weighted_step_function u).half_sum_def s)) = 0 := by
  refine height_vanishing_after_scaling ((isometry_preserves_probabilistic_independence_bounds_2 σ.d).trans hM) (fun s => σ.d.to_module_map ((B.weighted_step_function u).half_sum_def s))
    (fun s t h => σ.top_relation (_, _) (distinct_pair_in_edge_set B u h)) (n := norm_from_origin ((B.weighted_step_function u).half_sum_def OnePoint.infty))
    (fun s => by
      rw [inverse_isometry_preserves_norm, ← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _), norm_squared_half_of_f_zero, norm_squared_half_of_f_zero]) ?_
  have hS : (B.weighted_step_function u).S = (p - 1) * norm_from_origin ((B.weighted_step_function u).half_sum_def OnePoint.infty) := hu
  rw [← hS, S_formula]
  exact height_monotone_under_map_probabilistic_independence_bounds hM σ.d _
theorem vanishing_on_fh.quadratic_bound_with_sigma [IsAlgClosed K] (hM : M.top_val = 1) (hz : vanishing_on_fh B z) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B))
    {u} (hu : (B.weighted_step_function u).is_extremal_condition) :
    norm_at_infty z ^ 2 ≤ (p + 1) * ∑ s, norm_from_origin (z s) ^ 2 - 2 * max_power_def z σ u + 2 * norm_from_origin ((B.weighted_step_function u).f 0) ^ 2 := by
  have h₂ := height_triangle_inequality_probabilistic_independence_bounds ((isometry_preserves_probabilistic_independence_bounds_2 σ.d).trans hM) (fun s => σ.d.to_module_map (z s))
    (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.to_module_map ((B.weighted_step_function u).half_sum_def s))
  rw [cross_term_vanishes_galois_descent_heights hM σ hu, zero_add] at h₂
  set c : ℝ≥0 := 2 / ((p : ℝ≥0) + 1) with hc
  have hk : ((p : ℝ) + 1) * c = 2 := by rw [hc]; push_cast; field_simp
  have hd (s) : dist (σ.d.to_module_map (z s)) (c • σ.d.to_module_map ((B.weighted_step_function u).half_sum_def s)) ^ 2 ≤ norm_from_origin (z s) ^ 2 +
      c ^ 2 * (norm_from_origin ((B.weighted_step_function u).f 0) ^ 2 / 2) - c * inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.weighted_step_function u).V) := by
    rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inverse_isometry_preserves_norm, inverse_isometry_preserves_norm, inner_smul_right_normed_cone_structure, mul_pow, norm_squared_half_of_f_zero]
    linarith [mul_le_mul_of_nonneg_left (hz.z_s_V_distance_bound σ u s) c.coe_nonneg]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun s => dist (σ.d.to_module_map (z s)) (c • σ.d.to_module_map ((B.weighted_step_function u).half_sum_def s)))
  rw [Finset.card_univ, three_elements_card] at hcs
  calc norm_at_infty z ^ 2 ≤ (∑ s, dist (σ.d.to_module_map (z s)) (c • σ.d.to_module_map ((B.weighted_step_function u).half_sum_def s))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) ((height_monotone_under_map_probabilistic_independence_bounds hM σ.d z).trans h₂) 2
    _ ≤ (p + 1) * ∑ s, (norm_from_origin (z s) ^ 2 + c ^ 2 * (norm_from_origin ((B.weighted_step_function u).f 0) ^ 2 / 2) -
        c * inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.weighted_step_function u).V)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hd s) (by positivity))
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, three_elements_card, ← Finset.mul_sum, max_power_def]
      linear_combination (norm_from_origin ((B.weighted_step_function u).f 0) ^ 2 / 2 * ((p + 1) * c + 2) -
        ∑ s, inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.weighted_step_function u).V)) * hk
def def_energy_form (z : OnePoint (ZMod p) → M.F) (c : bounded_measurable_function (p := p)) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B))
    (ψ : bounded_measurable_function (p := p)) : ℝ :=
  max_power_def z σ ψ - (p + 1) * f_zero_distance (B.weighted_step_function ψ) (B.weighted_step_function c)
variable {c : bounded_measurable_function (p := p)}
theorem energy_form_smul_linearity (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (t : ℝ≥0) (ψ) : def_energy_form z c σ (ψ.smul t) = t * def_energy_form z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  have hV : (B.weighted_step_function (ψ.smul t)).V = t • (B.weighted_step_function ψ).V := (equivalent_objects_have_equal_V h).trans (V_smul_scalar t _)
  have hf : (B.weighted_step_function (ψ.smul t)).f 0 = t • (B.weighted_step_function ψ).f 0 := h.1
  simp only [def_energy_form, max_power_def, full_equivalence_data.f_zero_distance, hV, hf, inverse_isometry_preserves_smul, inner_smul_right_normed_cone_structure, inner_smul_left_nnreal, ← Finset.mul_sum]
  ring
def minimizer_stability (B : hilbert_space_like_structure X) (z : OnePoint (ZMod p) → M.F) (c : bounded_measurable_function (p := p)) : ℝ :=
  2 * ∑ s, norm_from_origin (z s) + (p + 1) * norm_from_origin ((B.weighted_step_function c).f 0)
theorem energy_constant_nonneg : 0 ≤ minimizer_stability B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun s _ => norm_nonneg_normed_cone_structure_3 _))
    (mul_nonneg (by positivity) (norm_nonneg_normed_cone_structure_3 _))
theorem energy_lipschitz_bound (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (ψ ψ') :
    def_energy_form z c σ ψ ≤ def_energy_form z c σ ψ' + minimizer_stability B z c * dist ((B.weighted_step_function ψ).f 0) ((B.weighted_step_function ψ').f 0) := by
  have hV := dist_bound_via_f_zero (B.sub_right_in ψ ψ')
  have hs : max_power_def z σ ψ ≤
      max_power_def z σ ψ' + 2 * (∑ s, norm_from_origin (z s)) * dist ((B.weighted_step_function ψ).f 0) ((B.weighted_step_function ψ').f 0) := by
    rw [Finset.mul_sum, Finset.sum_mul, max_power_def, max_power_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h₁ := cross_inner_product_approx (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.weighted_step_function ψ).V) (σ.d.to_module_map (B.weighted_step_function ψ').V)
    have h₂ : dist (σ.d.to_module_map (B.weighted_step_function ψ).V) (σ.d.to_module_map (B.weighted_step_function ψ').V) ≤
        dist (B.weighted_step_function ψ).V (B.weighted_step_function ψ').V := by
      simpa using (inverse_isometry_lipschitz_one σ.d).dist_le_mul (B.weighted_step_function ψ).V (B.weighted_step_function ψ').V
    rw [inverse_isometry_preserves_norm] at h₁
    linarith [(abs_le.1 h₁).2, mul_le_mul_of_nonneg_left (h₂.trans hV) (norm_nonneg_normed_cone_structure_3 (z s))]
  have hc := cross_inner_product_approx ((B.weighted_step_function c).f 0) ((B.weighted_step_function ψ).f 0) ((B.weighted_step_function ψ').f 0)
  simp only [def_energy_form, minimizer_stability, full_equivalence_data.f_zero_distance]
  rw [inner_symm_normed_cone_structure ((B.weighted_step_function ψ).f 0), inner_symm_normed_cone_structure ((B.weighted_step_function ψ').f 0)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hc).1 (by positivity : (0 : ℝ) ≤ p + 1)]
def height_bounded_by (B : hilbert_space_like_structure X) (z : OnePoint (ZMod p) → M.F) (c ψ : bounded_measurable_function (p := p)) (C : ℝ) : Prop :=
  ∀ σ : galois_descent_data_galois_descent_heights (graph_edge_set B), def_energy_form z c σ ψ ≤ C
theorem height_bounded_by.le_additivity {h_iso_2 ψ₁ ψ C} (h : height_bounded_by B z c h_iso_2 C)
    (hs : structured_height_bound (B.weighted_step_function h_iso_2) (B.weighted_step_function ψ₁) (B.weighted_step_function ψ)) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) :
    def_energy_form z c σ ψ ≤ C + def_energy_form z c σ ψ₁ := by
  obtain ⟨τ, hle, hV, hsplit⟩ := σ.existence_of_extended_morphism_with_distance (all_edges_relation_to_V B ψ₁)
  have hg := vv_pair_in_set B ψ₁
  have height_product_bound_height_invariance_and_dependence := (τ.equivariant_map_additive hg (all_edges_relation_to_V B h_iso_2 (_, _) hg)).1
  have hN : max_power_def z σ ψ ≤ max_power_def z τ h_iso_2 + max_power_def z σ ψ₁ := by
    rw [max_power_def, max_power_def, max_power_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← hV (z s), ← hsplit (z s) (B.weighted_step_function h_iso_2).V, ← height_product_bound_height_invariance_and_dependence, ← galois_descent_heights.triple_relation_V_is_sup hs]
    exact hle _ _
  have h₀ := h τ
  simp only [def_energy_form, hs.f_zero_distance (B.sub_right_in h_iso_2 c) (B.sub_right_in ψ₁ c)] at h₀ ⊢
  linarith
theorem height_bounded_by.add {h_iso_2 ψ₁ ψ C₀ C₁} (h₀ : height_bounded_by B z c h_iso_2 C₀) (h₁ : height_bounded_by B z c ψ₁ C₁)
    (hs : structured_height_bound (B.weighted_step_function h_iso_2) (B.weighted_step_function ψ₁) (B.weighted_step_function ψ)) : height_bounded_by B z c ψ (C₀ + C₁) := fun σ =>
  (h₀.le_additivity hs σ).trans (by linarith [h₁ σ])
theorem height_bounded_by.perturbation {ψ ψ' C ρ} (h : height_bounded_by B z c ψ' C)
    (hρ : dist ((B.weighted_step_function ψ).f 0) ((B.weighted_step_function ψ').f 0) ≤ ρ) :
    height_bounded_by B z c ψ (C + minimizer_stability B z c * ρ) := fun σ =>
  (energy_lipschitz_bound σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ energy_constant_nonneg))

end entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
