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
  {g | ∃ δ : bounded_measurable_function (p := p), (∃ s t, s ≠ t ∧ g = ((B.is_orthogonal_to_span_generalized δ).half_sum_def s, (B.is_orthogonal_to_span_generalized δ).half_sum_def t)) ∨
    (∃ s, g = ((B.is_orthogonal_to_span_generalized δ).F (one_point_to_sign_map s), (B.is_orthogonal_to_span_generalized δ).H (one_point_embedding s))) ∨
      g = ((B.is_orthogonal_to_span_generalized δ).V, (B.is_orthogonal_to_span_generalized δ).V')}
theorem distinct_pair_in_edge_set (δ) {s t} (h : s ≠ t) : ((B.is_orthogonal_to_span_generalized δ).half_sum_def s, (B.is_orthogonal_to_span_generalized δ).half_sum_def t) ∈ graph_edge_set B :=
  ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem fh_pair_in_set (δ s) : ((B.is_orthogonal_to_span_generalized δ).F (one_point_to_sign_map s), (B.is_orthogonal_to_span_generalized δ).H (one_point_embedding s)) ∈ graph_edge_set B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem vv_pair_in_set (δ) : ((B.is_orthogonal_to_span_generalized δ).V, (B.is_orthogonal_to_span_generalized δ).V') ∈ graph_edge_set B := ⟨δ, .inr (.inr rfl)⟩
theorem edge_set_implies_relation : ∀ g ∈ graph_edge_set B, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (B.is_orthogonal_to_span_generalized δ).distinct_index_orthogonality h
  · exact (B.is_orthogonal_to_span_generalized δ).F_H_compatibility (one_point_pairing_finite_support s) (one_point_embedding_nonvanishing s)
  · exact (B.is_orthogonal_to_span_generalized δ).V_V_prime_orthogonal
theorem fh_pair_relation (δ ψ s) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((B.is_orthogonal_to_span_generalized δ).F (one_point_to_sign_map s)) ((B.is_orthogonal_to_span_generalized δ).H (one_point_embedding s)) ((B.is_orthogonal_to_span_generalized ψ).F (one_point_to_finsupp s)) :=
  (B.sub_right_in ψ δ).equiv_relation_F_H_pairing (one_point_pairing_finite_support s) (one_point_embedding_nonvanishing s) (one_point_embedding_nonzero s)
    (.inl (first_coord_times_third_eq_zero s))
theorem all_edges_relation_to_V (ψ) : ∀ g ∈ graph_edge_set B, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate g.1 g.2 (B.is_orthogonal_to_span_generalized ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · have k := (B.sub_right_in δ ψ).equivalent_pair_V_orthogonality
    have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((B.is_orthogonal_to_span_generalized δ).half_sum_def s) ((B.is_orthogonal_to_span_generalized δ).half_sum_def t) := (B.is_orthogonal_to_span_generalized δ).distinct_index_orthogonality h
    refine (o.bilinear_form_tau_equivalence _).2 (le_antisymm (o.determinant_increases_distance _) ?_)
    linarith [o.determinant_increases_distance (B.is_orthogonal_to_span_generalized ψ).V', ((B.is_orthogonal_to_span_generalized ψ).V_V_prime_orthogonal.bilinear_form_tau_equivalence _).1 (k s).1,
      ((B.is_orthogonal_to_span_generalized ψ).V_V_prime_orthogonal.bilinear_form_tau_equivalence _).1 (k t).1, hermitian_trace_form_symmetric ((B.is_orthogonal_to_span_generalized δ).half_sum_def s) (B.is_orthogonal_to_span_generalized ψ).V,
      hermitian_trace_form_symmetric ((B.is_orthogonal_to_span_generalized δ).half_sum_def s) (B.is_orthogonal_to_span_generalized ψ).V', hermitian_trace_form_symmetric ((B.is_orthogonal_to_span_generalized δ).half_sum_def t) (B.is_orthogonal_to_span_generalized ψ).V,
      hermitian_trace_form_symmetric ((B.is_orthogonal_to_span_generalized δ).half_sum_def t) (B.is_orthogonal_to_span_generalized ψ).V']
  · rw [galois_descent_heights.V_explicit_formula _ s]
    exact ((B.is_orthogonal_to_span_generalized δ).F_H_compatibility (one_point_pairing_finite_support s) (one_point_embedding_nonvanishing s)).between_add_closed
      (fh_pair_relation B δ ψ s)
      ((B.sub_right_in ψ δ).equiv_relation_F_H_pairing (one_point_pairing_finite_support s) (one_point_embedding_nonvanishing s) (nonzero_galois_descent_heights s)
        (.inr ⟨1, (one_smul _ _).symm⟩))
  · have k := (B.sub_right_in ψ δ).equivalent_pair_V_orthogonality
    exact (B.is_orthogonal_to_span_generalized δ).V_V_prime_orthogonal.between_add_closed (by simpa only [at_zero_is_e0] using (k (0 : ZMod p)).2.1)
      (k OnePoint.infty).2.1
def admissible_sequence_structure (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, fin_sum_inclusion (z s) ((B.is_orthogonal_to_span_generalized δ).F (one_point_to_sign_map s)) = 0 ∧ fin_sum_inclusion (z s) ((B.is_orthogonal_to_span_generalized δ).H (one_point_embedding s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem admissible_sequence_structure.transitive_via (hz : admissible_sequence_structure B z) (δ s) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((B.is_orthogonal_to_span_generalized δ).F (one_point_to_sign_map s)) ((B.is_orthogonal_to_span_generalized δ).H (one_point_embedding s)) (z s) :=
  (((B.is_orthogonal_to_span_generalized δ).F_H_compatibility (one_point_pairing_finite_support s) (one_point_embedding_nonvanishing s)).bilinear_form_tau_equivalence _).2
    (by rw [(hz δ s).1, (hz δ s).2, add_zero])
private theorem admissible_sequence_structure.z_s_orthogonal_to_fh (hz : admissible_sequence_structure B z) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (δ s) :
    fin_sum_inclusion (σ.d.to_module_map (z s)) (σ.d.to_module_map ((B.is_orthogonal_to_span_generalized δ).F (one_point_to_sign_map s))) = 0 ∧
      fin_sum_inclusion (σ.d.to_module_map (z s)) (σ.d.to_module_map ((B.is_orthogonal_to_span_generalized δ).H (one_point_embedding s))) = 0 := by
  obtain ⟨-, h₁, h₂⟩ := relation_triple_preserved_under_embedding σ.d (σ.weight_inverse_exists (_, _) (fh_pair_in_set B δ s)) (hz.transitive_via δ s)
  exact ⟨h₁.trans (hz δ s).1, h₂.trans (hz δ s).2⟩
theorem admissible_sequence_structure.weight_additive_on_sum (hz : admissible_sequence_structure B z) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (ψ s) :
    fin_sum_inclusion (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.is_orthogonal_to_span_generalized ψ).V) =
      fin_sum_inclusion (σ.d.to_module_map (z s)) (σ.d.to_module_map ((B.is_orthogonal_to_span_generalized ψ).F (one_point_to_finsupp s))) := by
  have hg := fh_pair_in_set B ψ s
  have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (σ.d.to_module_map ((B.is_orthogonal_to_span_generalized ψ).F (one_point_to_sign_map s))) (σ.d.to_module_map ((B.is_orthogonal_to_span_generalized ψ).H (one_point_embedding s))) :=
    σ.weight_inverse_exists (_, _) hg
  rw [galois_descent_heights.V_explicit_formula _ s, (σ.equivariant_map_additive hg (fh_pair_relation B ψ ψ s)).1,
    valid_params_probabilistic_independence_bounds.additive_pairing o ((o.bilinear_form_tau_equivalence _).1 (relation_triple_preserved_under_embedding σ.d o (fh_pair_relation B ψ ψ s)).1)
      ((o.bilinear_form_tau_equivalence _).1 (relation_triple_preserved_under_embedding σ.d o (hz.transitive_via ψ s)).1), (hz.z_s_orthogonal_to_fh σ ψ s).1, add_zero]
theorem admissible_sequence_structure.z_s_V_distance_bound (hz : admissible_sequence_structure B z) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (ψ s) :
    fin_sum_inclusion (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.is_orthogonal_to_span_generalized ψ).V) / 2 ≤
      fin_sum_inclusion (σ.d.to_module_map (z s)) (σ.d.to_module_map ((B.is_orthogonal_to_span_generalized ψ).half_sum_def s)) := by
  have hg := fh_pair_in_set B ψ s
  have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (σ.d.to_module_map ((B.is_orthogonal_to_span_generalized ψ).F (one_point_to_sign_map s))) (σ.d.to_module_map ((B.is_orthogonal_to_span_generalized ψ).H (one_point_embedding s))) :=
    σ.weight_inverse_exists (_, _) hg
  have scalar_coefficient_map := (o.bilinear_form_tau_equivalence _).1 (relation_triple_preserved_under_embedding σ.d o (fh_pair_relation B ψ ψ s)).1
  have val_D_L := (o.bilinear_form_tau_equivalence _).1 (relation_triple_preserved_under_embedding σ.d o (hz.transitive_via ψ s)).1
  have e := valid_params_probabilistic_independence_bounds.additive_pairing (x := σ.d.to_module_map ((B.is_orthogonal_to_span_generalized ψ).F (one_point_to_finsupp s))) (z := σ.d.to_module_map (z s)) o.symm
    (by unfold valid_params_probabilistic_independence_bounds; linarith) (by unfold valid_params_probabilistic_independence_bounds; linarith)
  rw [hz.weight_additive_on_sum σ ψ s, full_equivalence_data.half_sum_def, inverse_isometry_preserves_smul, inner_smul_right_normed_cone_structure,
    (σ.equivariant_map_additive hg (fh_pair_relation B ψ ψ s)).2, e, (hz.z_s_orthogonal_to_fh σ ψ s).2]
  push_cast; linarith
def cross_sum_definition (z : OnePoint (ZMod p) → M.F) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (ψ : bounded_measurable_function (p := p)) : ℝ :=
  ∑ s, fin_sum_inclusion (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.is_orthogonal_to_span_generalized ψ).V)
theorem onepoint_image_card_eq_k : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  exact_mod_cast Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem cross_term_vanishes_galois_descent_heights [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) {u}
    (hu : (B.is_orthogonal_to_span_generalized u).is_extremal_condition) :
    norm_at_infty (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.to_module_map ((B.is_orthogonal_to_span_generalized u).half_sum_def s)) = 0 := by
  refine height_vanishing_after_scaling ((isometry_preserves_probabilistic_independence_bounds_2 σ.d).trans hM) (fun s => σ.d.to_module_map ((B.is_orthogonal_to_span_generalized u).half_sum_def s))
    (fun s t h => σ.weight_inverse_exists (_, _) (distinct_pair_in_edge_set B u h)) (n := p_adic_norm_formula ((B.is_orthogonal_to_span_generalized u).half_sum_def OnePoint.infty))
    (fun s => by
      rw [inverse_isometry_preserves_norm, ← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _), norm_squared_half_of_f_zero, norm_squared_half_of_f_zero]) ?_
  have hS : (B.is_orthogonal_to_span_generalized u).S = (p - 1) * p_adic_norm_formula ((B.is_orthogonal_to_span_generalized u).half_sum_def OnePoint.infty) := hu
  rw [← hS, S_equals_height_of_underlying]
  exact height_monotone_under_map_probabilistic_independence_bounds hM σ.d _
theorem admissible_sequence_structure.quadratic_bound_with_sigma [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (hz : admissible_sequence_structure B z) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B))
    {u} (hu : (B.is_orthogonal_to_span_generalized u).is_extremal_condition) :
    norm_at_infty z ^ 2 ≤ (p + 1) * ∑ s, p_adic_norm_formula (z s) ^ 2 - 2 * cross_sum_definition z σ u + 2 * p_adic_norm_formula ((B.is_orthogonal_to_span_generalized u).f 0) ^ 2 := by
  have h₂ := height_triangle_inequality_probabilistic_independence_bounds ((isometry_preserves_probabilistic_independence_bounds_2 σ.d).trans hM) (fun s => σ.d.to_module_map (z s))
    (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.to_module_map ((B.is_orthogonal_to_span_generalized u).half_sum_def s))
  rw [cross_term_vanishes_galois_descent_heights hM σ hu, zero_add] at h₂
  set c : ℝ≥0 := 2 / ((p : ℝ≥0) + 1) with hc
  have hk : ((p : ℝ) + 1) * c = 2 := by rw [hc]; push_cast; field_simp
  have hd (s) : dist (σ.d.to_module_map (z s)) (c • σ.d.to_module_map ((B.is_orthogonal_to_span_generalized u).half_sum_def s)) ^ 2 ≤ p_adic_norm_formula (z s) ^ 2 +
      c ^ 2 * (p_adic_norm_formula ((B.is_orthogonal_to_span_generalized u).f 0) ^ 2 / 2) - c * fin_sum_inclusion (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.is_orthogonal_to_span_generalized u).V) := by
    rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inverse_isometry_preserves_norm, inverse_isometry_preserves_norm, inner_smul_right_normed_cone_structure, mul_pow, norm_squared_half_of_f_zero]
    linarith [mul_le_mul_of_nonneg_left (hz.z_s_V_distance_bound σ u s) c.coe_nonneg]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun s => dist (σ.d.to_module_map (z s)) (c • σ.d.to_module_map ((B.is_orthogonal_to_span_generalized u).half_sum_def s)))
  rw [Finset.card_univ, onepoint_image_card_eq_k] at hcs
  calc norm_at_infty z ^ 2 ≤ (∑ s, dist (σ.d.to_module_map (z s)) (c • σ.d.to_module_map ((B.is_orthogonal_to_span_generalized u).half_sum_def s))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) ((height_monotone_under_map_probabilistic_independence_bounds hM σ.d z).trans h₂) 2
    _ ≤ (p + 1) * ∑ s, (p_adic_norm_formula (z s) ^ 2 + c ^ 2 * (p_adic_norm_formula ((B.is_orthogonal_to_span_generalized u).f 0) ^ 2 / 2) -
        c * fin_sum_inclusion (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.is_orthogonal_to_span_generalized u).V)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hd s) (by positivity))
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, onepoint_image_card_eq_k, ← Finset.mul_sum, cross_sum_definition]
      linear_combination (p_adic_norm_formula ((B.is_orthogonal_to_span_generalized u).f 0) ^ 2 / 2 * ((p + 1) * c + 2) -
        ∑ s, fin_sum_inclusion (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.is_orthogonal_to_span_generalized u).V)) * hk
def def_energy_form (z : OnePoint (ZMod p) → M.F) (c : bounded_measurable_function (p := p)) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B))
    (ψ : bounded_measurable_function (p := p)) : ℝ :=
  cross_sum_definition z σ ψ - (p + 1) * f_zero_distance (B.is_orthogonal_to_span_generalized ψ) (B.is_orthogonal_to_span_generalized c)
variable {c : bounded_measurable_function (p := p)}
theorem energy_form_smul_linearity (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (t : ℝ≥0) (ψ) : def_energy_form z c σ (ψ.smul t) = t * def_energy_form z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  have hV : (B.is_orthogonal_to_span_generalized (ψ.smul t)).V = t • (B.is_orthogonal_to_span_generalized ψ).V := (equivalent_objects_have_equal_V h).trans (V_smul_scalar t _)
  have hf : (B.is_orthogonal_to_span_generalized (ψ.smul t)).f 0 = t • (B.is_orthogonal_to_span_generalized ψ).f 0 := h.1
  simp only [def_energy_form, cross_sum_definition, full_equivalence_data.f_zero_distance, hV, hf, inverse_isometry_preserves_smul, inner_smul_right_normed_cone_structure, inner_smul_left_nnreal, ← Finset.mul_sum]
  ring
def minimizer_stability (B : hilbert_space_like_structure X) (z : OnePoint (ZMod p) → M.F) (c : bounded_measurable_function (p := p)) : ℝ :=
  2 * ∑ s, p_adic_norm_formula (z s) + (p + 1) * p_adic_norm_formula ((B.is_orthogonal_to_span_generalized c).f 0)
theorem energy_constant_nonneg : 0 ≤ minimizer_stability B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun s _ => norm_nonneg_normed_cone_structure_3 _))
    (mul_nonneg (by positivity) (norm_nonneg_normed_cone_structure_3 _))
theorem energy_lipschitz_bound (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) (ψ ψ') :
    def_energy_form z c σ ψ ≤ def_energy_form z c σ ψ' + minimizer_stability B z c * dist ((B.is_orthogonal_to_span_generalized ψ).f 0) ((B.is_orthogonal_to_span_generalized ψ').f 0) := by
  have hV := dist_bound_via_f_zero (B.sub_right_in ψ ψ')
  have hs : cross_sum_definition z σ ψ ≤
      cross_sum_definition z σ ψ' + 2 * (∑ s, p_adic_norm_formula (z s)) * dist ((B.is_orthogonal_to_span_generalized ψ).f 0) ((B.is_orthogonal_to_span_generalized ψ').f 0) := by
    rw [Finset.mul_sum, Finset.sum_mul, cross_sum_definition, cross_sum_definition, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h₁ := cross_inner_product_approx (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.is_orthogonal_to_span_generalized ψ).V) (σ.d.to_module_map (B.is_orthogonal_to_span_generalized ψ').V)
    have h₂ : dist (σ.d.to_module_map (B.is_orthogonal_to_span_generalized ψ).V) (σ.d.to_module_map (B.is_orthogonal_to_span_generalized ψ').V) ≤
        dist (B.is_orthogonal_to_span_generalized ψ).V (B.is_orthogonal_to_span_generalized ψ').V := by
      simpa using (inverse_isometry_lipschitz_one σ.d).dist_le_mul (B.is_orthogonal_to_span_generalized ψ).V (B.is_orthogonal_to_span_generalized ψ').V
    rw [inverse_isometry_preserves_norm] at h₁
    linarith [(abs_le.1 h₁).2, mul_le_mul_of_nonneg_left (h₂.trans hV) (norm_nonneg_normed_cone_structure_3 (z s))]
  have hc := cross_inner_product_approx ((B.is_orthogonal_to_span_generalized c).f 0) ((B.is_orthogonal_to_span_generalized ψ).f 0) ((B.is_orthogonal_to_span_generalized ψ').f 0)
  simp only [def_energy_form, minimizer_stability, full_equivalence_data.f_zero_distance]
  rw [hermitian_trace_form_symmetric ((B.is_orthogonal_to_span_generalized ψ).f 0), hermitian_trace_form_symmetric ((B.is_orthogonal_to_span_generalized ψ').f 0)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hc).1 (by positivity : (0 : ℝ) ≤ p + 1)]
def height_bounded_by (B : hilbert_space_like_structure X) (z : OnePoint (ZMod p) → M.F) (c ψ : bounded_measurable_function (p := p)) (C : ℝ) : Prop :=
  ∀ σ : galois_descent_data_galois_descent_heights (graph_edge_set B), def_energy_form z c σ ψ ≤ C
theorem height_bounded_by.approximate_bound_transfer {h_iso_2 ψ₁ ψ C} (h : height_bounded_by B z c h_iso_2 C)
    (hs : structured_height_bound (B.is_orthogonal_to_span_generalized h_iso_2) (B.is_orthogonal_to_span_generalized ψ₁) (B.is_orthogonal_to_span_generalized ψ)) (σ : galois_descent_data_galois_descent_heights (graph_edge_set B)) :
    def_energy_form z c σ ψ ≤ C + def_energy_form z c σ ψ₁ := by
  obtain ⟨τ, hle, hV, hsplit⟩ := σ.existence_of_extended_morphism_with_distance (all_edges_relation_to_V B ψ₁)
  have hg := vv_pair_in_set B ψ₁
  have height_product_bound_height_invariance_and_dependence := (τ.equivariant_map_additive hg (all_edges_relation_to_V B h_iso_2 (_, _) hg)).1
  have hN : cross_sum_definition z σ ψ ≤ cross_sum_definition z τ h_iso_2 + cross_sum_definition z σ ψ₁ := by
    rw [cross_sum_definition, cross_sum_definition, cross_sum_definition, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← hV (z s), ← hsplit (z s) (B.is_orthogonal_to_span_generalized h_iso_2).V, ← height_product_bound_height_invariance_and_dependence, ← galois_descent_heights.triple_relation_V_is_sup hs]
    exact hle _ _
  have h₀ := h τ
  simp only [def_energy_form, hs.f_zero_distance (B.sub_right_in h_iso_2 c) (B.sub_right_in ψ₁ c)] at h₀ ⊢
  linarith
theorem height_bounded_by.add {h_iso_2 ψ₁ ψ C₀ C₁} (h₀ : height_bounded_by B z c h_iso_2 C₀) (h₁ : height_bounded_by B z c ψ₁ C₁)
    (hs : structured_height_bound (B.is_orthogonal_to_span_generalized h_iso_2) (B.is_orthogonal_to_span_generalized ψ₁) (B.is_orthogonal_to_span_generalized ψ)) : height_bounded_by B z c ψ (C₀ + C₁) := fun σ =>
  (h₀.approximate_bound_transfer hs σ).trans (by linarith [h₁ σ])
theorem height_bounded_by.perturbation {ψ ψ' C ρ} (h : height_bounded_by B z c ψ' C)
    (hρ : dist ((B.is_orthogonal_to_span_generalized ψ).f 0) ((B.is_orthogonal_to_span_generalized ψ').f 0) ≤ ρ) :
    height_bounded_by B z c ψ (C + minimizer_stability B z c * ρ) := fun σ =>
  (energy_lipschitz_bound σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ energy_constant_nonneg))

end entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
