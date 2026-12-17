module

public import Proofs.galois_descent_data
public import Proofs.extremal_measure_convergence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
open normed_smul_metric_space katet_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X)

def special_pair_set : Set (M.F × M.F) :=
  {g | ∃ δ : bounded_measurable_function (p := p), (∃ s t, s ≠ t ∧ g = ((B.invariant_extends_to_all_levels δ).midpoint_def s, (B.invariant_extends_to_all_levels δ).midpoint_def t)) ∨
    (∃ s, g = ((B.invariant_extends_to_all_levels δ).F (one_point_to_sign_map s), (B.invariant_extends_to_all_levels δ).H (one_point_to_dual s))) ∨ g = ((B.invariant_extends_to_all_levels δ).V, (B.invariant_extends_to_all_levels δ).V')}
theorem distinct_indexed_pair_in_set (δ) {s t} (h : s ≠ t) : ((B.invariant_extends_to_all_levels δ).midpoint_def s, (B.invariant_extends_to_all_levels δ).midpoint_def t) ∈ special_pair_set B := ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem fh_pair_in_set (δ s) : ((B.invariant_extends_to_all_levels δ).F (one_point_to_sign_map s), (B.invariant_extends_to_all_levels δ).H (one_point_to_dual s)) ∈ special_pair_set B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem vv_pair_in_set (δ) : ((B.invariant_extends_to_all_levels δ).V, (B.invariant_extends_to_all_levels δ).V') ∈ special_pair_set B := ⟨δ, .inr (.inr rfl)⟩
theorem special_pairs_are_orthogonal : ∀ g ∈ special_pair_set B, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  exacts [point_subspaces_orthogonal _ h, f_h_orthogonality_nonzero_coeff _ (bilinear_form_is_unit s) (first_coord_times_second_ne_zero s), v_and_v_prime_orthogonal _]
theorem fh_triple_relation_at_levels (δ ψ s) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels ((B.invariant_extends_to_all_levels δ).F (one_point_to_sign_map s)) ((B.invariant_extends_to_all_levels δ).H (one_point_to_dual s)) ((B.invariant_extends_to_all_levels ψ).F (one_point_to_finsupp s)) :=
  (B.Le_implies_mem ψ δ).equiv_f_v_orthogonality (bilinear_form_is_unit s) (first_coord_times_second_ne_zero s) (one_point_map_nonzero_probabilistic_independence_bounds s) (.inl (first_coord_times_third_eq_zero s))
theorem special_pair_V_relation (ψ) : ∀ g ∈ special_pair_set B, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels g.1 g.2 (B.invariant_extends_to_all_levels ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (symmetric_relation_transfer (point_subspaces_orthogonal _ h) (v_and_v_prime_orthogonal _) ((B.Le_implies_mem δ ψ).equiv_preserves_betweenness_with_vertices s).1 ((B.Le_implies_mem δ ψ).equiv_preserves_betweenness_with_vertices t).1).1
  · rw [V_decomposes_as_sum _ s]
    exact mirror_add (f_h_orthogonality_nonzero_coeff _ (bilinear_form_is_unit s) (first_coord_times_second_ne_zero s)) (fh_triple_relation_at_levels B δ ψ s)
      ((B.Le_implies_mem ψ δ).equiv_f_v_orthogonality (bilinear_form_is_unit s) (first_coord_times_second_ne_zero s) (second_coord_ne_zero s) (.inr ⟨1, by simp⟩))
  · have h₀ := ((B.Le_implies_mem ψ δ).equiv_preserves_betweenness_with_vertices ((0 : ZMod p) : OnePoint (ZMod p))).2.1
    rw [at_zero_is_e0] at h₀
    exact mirror_add (v_and_v_prime_orthogonal _) h₀ ((B.Le_implies_mem ψ δ).equiv_preserves_betweenness_with_vertices OnePoint.infty).2.1

def admissible_sequence_structure (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, inner_product_form (z s) ((B.invariant_extends_to_all_levels δ).F (one_point_to_sign_map s)) = 0 ∧ inner_product_form (z s) ((B.invariant_extends_to_all_levels δ).H (one_point_to_dual s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem admissible_sequence_structure.step_bound_transfer (hz : admissible_sequence_structure B z) (δ s) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels ((B.invariant_extends_to_all_levels δ).F (one_point_to_sign_map s)) ((B.invariant_extends_to_all_levels δ).H (one_point_to_dual s)) (z s) :=
  ((special_pairs_are_orthogonal B _ (fh_pair_in_set B δ s)).step_decomposition_iff _).2 (by rw [(hz δ s).1, (hz δ s).2, add_zero])
theorem admissible_sequence_structure.quadratic_form_and_relation (hz : admissible_sequence_structure B z) (σ : galois_descent_data_galois_descent_heights (special_pair_set B)) (ψ s) :
    inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.invariant_extends_to_all_levels ψ).V) = inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map ((B.invariant_extends_to_all_levels ψ).F (one_point_to_finsupp s))) := by
  have H_dominates_image := σ.H_dominates_image _ (fh_pair_in_set B ψ s)
  have h₁ := triple_relation_preservation σ.d H_dominates_image (hz.step_bound_transfer ψ s)
  have h₂ := triple_relation_preservation σ.d H_dominates_image (fh_triple_relation_at_levels B ψ ψ s)
  rw [V_decomposes_as_sum _ s, (σ.smul_preserves_sup (fh_pair_in_set B ψ s) (fh_triple_relation_at_levels B ψ ψ s)).1,
    sieve_parameter_conditions.inner_add_le_right H_dominates_image ((H_dominates_image.step_decomposition_iff _).1 h₂.1) ((H_dominates_image.step_decomposition_iff _).1 h₁.1), h₁.2.1, (hz ψ s).1, add_zero]
theorem admissible_sequence_structure.distance_lower_bound_galois_descent_heights (hz : admissible_sequence_structure B z) (σ : galois_descent_data_galois_descent_heights (special_pair_set B)) (ψ s) :
    inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.invariant_extends_to_all_levels ψ).V) / 2 ≤ inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map ((B.invariant_extends_to_all_levels ψ).midpoint_def s)) := by
  have h₁ := inner_add_le_right (σ.d.to_module_map (z s)) (σ.d.to_module_map ((B.invariant_extends_to_all_levels ψ).F (one_point_to_finsupp s))) (σ.d.to_module_map ((B.invariant_extends_to_all_levels ψ).H (one_point_to_dual s)))
  have h₂ := distance_increases_under_map_probabilistic_independence_bounds σ.d (z s) ((B.invariant_extends_to_all_levels ψ).H (one_point_to_dual s))
  rw [hz.quadratic_form_and_relation, midpoint_def, d_map_smul, (σ.smul_preserves_sup (fh_pair_in_set B ψ s) (fh_triple_relation_at_levels B ψ ψ s)).2, bregman_smul_right]
  rw [(hz ψ s).2] at h₂
  push_cast
  linarith

def cross_sum_definition (z : OnePoint (ZMod p) → M.F) (σ : galois_descent_data_galois_descent_heights (special_pair_set B)) (ψ : bounded_measurable_function (p := p)) : ℝ :=
  ∑ s, inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.invariant_extends_to_all_levels ψ).V)
theorem three_point_set_card : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  have h : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_option, ZMod.card, Nat.cast_succ]

theorem barycenter_vanishes [IsAlgClosed K] (hM : M.top_val = 1) (σ : galois_descent_data_galois_descent_heights (special_pair_set B)) {u} (hu : (B.invariant_extends_to_all_levels u).is_extremal_condition) :
    norm_at_infty (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.to_module_map ((B.invariant_extends_to_all_levels u).midpoint_def s)) = 0 := by
  have hn : ∀ s, norm_from_origin ((B.invariant_extends_to_all_levels u).midpoint_def s) = norm_from_origin ((B.invariant_extends_to_all_levels u).midpoint_def OnePoint.infty) := fun s => by
    rw [← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _), norm_at_s_squared_formula, norm_at_s_squared_formula]
  have h₁ : (p - 1) * norm_from_origin ((B.invariant_extends_to_all_levels u).midpoint_def OnePoint.infty) = norm_at_infty (B.invariant_extends_to_all_levels u).midpoint_def := by
    rw [← show norm_from_origin _ = _ from hu, full_equivalence_data.star, norm_at_infty]
    simp only [_root_.one_smul]
  exact vanishes_after_scaling ((submodule_invariant_field σ.d).trans hM) (fun s => σ.d.to_module_map ((B.invariant_extends_to_all_levels u).midpoint_def s))
    (fun s t h => σ.H_dominates_image ((B.invariant_extends_to_all_levels u).midpoint_def s, (B.invariant_extends_to_all_levels u).midpoint_def t) (distinct_indexed_pair_in_set B u h))
    (fun s => (map_preserves_norm_probabilistic_independence_bounds_3 σ.d _).trans (hn s)) (h₁.trans_le (monotone_under_map_probabilistic_independence_bounds hM σ.d (B.invariant_extends_to_all_levels u).midpoint_def))

theorem admissible_sequence_structure.main_quadratic_inequality [IsAlgClosed K] (hM : M.top_val = 1) (hz : admissible_sequence_structure B z) (σ : galois_descent_data_galois_descent_heights (special_pair_set B)) {u}
    (hu : (B.invariant_extends_to_all_levels u).is_extremal_condition) :
    norm_at_infty z ^ 2 ≤ (p + 1) * ∑ s, norm_from_origin (z s) ^ 2 - 2 * cross_sum_definition z σ u + 2 * norm_from_origin ((B.invariant_extends_to_all_levels u).f 0) ^ 2 := by
  have hk : (0 : ℝ) < p + 1 := by positivity
  set L : OnePoint (ZMod p) → σ.N.F := fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.to_module_map ((B.invariant_extends_to_all_levels u).midpoint_def s) with hL
  have h₁ : norm_at_infty z ≤ ∑ s, dist (σ.d.to_module_map (z s)) (L s) := by
    have h := triangle_inequality_probabilistic_independence_bounds ((submodule_invariant_field σ.d).trans hM) (fun s => σ.d.to_module_map (z s)) L
    rw [hL, barycenter_vanishes hM σ hu, zero_add] at h
    exact (monotone_under_map_probabilistic_independence_bounds hM σ.d z).trans h
  have h₂ : ∀ s, (p + 1) * dist (σ.d.to_module_map (z s)) (L s) ^ 2 ≤ (p + 1) * norm_from_origin (z s) ^ 2 -
      2 * inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.invariant_extends_to_all_levels u).V) + 2 * norm_from_origin ((B.invariant_extends_to_all_levels u).f 0) ^ 2 / (p + 1) := fun s => by
    have h := hz.distance_lower_bound_galois_descent_heights σ u s
    rw [dist_sq_formula_geodesic_square_embedding, hL, norm_smul_normed_cone_structure, bregman_smul_right, map_preserves_norm_probabilistic_independence_bounds_3, map_preserves_norm_probabilistic_independence_bounds_3, mul_pow, norm_at_s_squared_formula]
    push_cast
    have e : ∀ n f i : ℝ, (p + 1 : ℝ) * (n + (2 / (p + 1)) ^ 2 * (f / 2) - 2 * (2 / (p + 1) * i)) =
        (p + 1) * n - 4 * i + 2 * f / (p + 1) := fun n f i => by field_simp; ring
    rw [e]
    linarith
  have h₃ := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => dist (σ.d.to_module_map (z s)) (L s))
  rw [Finset.card_univ, three_point_set_card, Finset.mul_sum] at h₃
  have h₄ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₂ s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2 : ℝ), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, three_point_set_card, mul_div_cancel₀ _ hk.ne', ← Finset.mul_sum _ (fun s => norm_from_origin (z s) ^ 2)] at h₄
  exact ((pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) h₁ 2).trans h₃).trans h₄

def height_difference (z : OnePoint (ZMod p) → M.F) (c : bounded_measurable_function (p := p)) (σ : galois_descent_data_galois_descent_heights (special_pair_set B)) (ψ : bounded_measurable_function (p := p)) : ℝ :=
  cross_sum_definition z σ ψ - (p + 1) * f_zero_distance (B.invariant_extends_to_all_levels ψ) (B.invariant_extends_to_all_levels c)
variable {c : bounded_measurable_function (p := p)}
theorem height_difference_smul (σ : galois_descent_data_galois_descent_heights (special_pair_set B)) (t : ℝ≥0) (ψ) : height_difference z c σ (ψ.smul t) = t * height_difference z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  simp only [height_difference, cross_sum_definition, f_zero_distance, equiv_implies_same_V h, V_scales_linearly, d_map_smul, bregman_smul_right, h.1]
  rw [← Finset.mul_sum, f, smul_F_component, bregman_smul_left]
  ring
def realized_L_lipschitz (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (z : OnePoint (ZMod p) → M.F) (c : bounded_measurable_function (p := p)) : ℝ :=
  2 * ∑ s, norm_from_origin (z s) + (p + 1) * norm_from_origin ((B.invariant_extends_to_all_levels c).f 0)
theorem bounded_error_constant_nonnegative : 0 ≤ realized_L_lipschitz B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => norm_nonneg_normed_cone_structure_2 _))
    (mul_nonneg (by positivity) (norm_nonneg_normed_cone_structure_2 _))
theorem height_difference_lipschitz_galois_descent_heights (σ : galois_descent_data_galois_descent_heights (special_pair_set B)) (ψ ψ') :
    height_difference z c σ ψ ≤ height_difference z c σ ψ' + realized_L_lipschitz B z c * dist ((B.invariant_extends_to_all_levels ψ).f 0) ((B.invariant_extends_to_all_levels ψ').f 0) := by
  set ρ := dist ((B.invariant_extends_to_all_levels ψ).f 0) ((B.invariant_extends_to_all_levels ψ').f 0) with hρ
  have h₁ : ∀ s, inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.invariant_extends_to_all_levels ψ).V) ≤
      inner_product_form (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.invariant_extends_to_all_levels ψ').V) + norm_from_origin (z s) * (2 * ρ) := fun s => by
    have h := bregman_one_sided_lipschitz (σ.d.to_module_map (z s)) (σ.d.to_module_map (B.invariant_extends_to_all_levels ψ).V) (σ.d.to_module_map (B.invariant_extends_to_all_levels ψ').V)
    have h' := (map_is_lipschitz_one_probabilistic_independence_bounds σ.d).dist_le_mul (B.invariant_extends_to_all_levels ψ).V (B.invariant_extends_to_all_levels ψ').V
    rw [NNReal.coe_one, one_mul] at h'
    rw [map_preserves_norm_probabilistic_independence_bounds_3] at h
    linarith [mul_le_mul_of_nonneg_left (h'.trans (dist_bound_by_f_zero (B.Le_implies_mem ψ ψ'))) (norm_nonneg_normed_cone_structure_2 (z s))]
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₁ s
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h₂
  have h₃ := bregman_one_sided_lipschitz ((B.invariant_extends_to_all_levels c).f 0) ((B.invariant_extends_to_all_levels ψ').f 0) ((B.invariant_extends_to_all_levels ψ).f 0)
  rw [dist_comm, ← hρ, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure ((B.invariant_extends_to_all_levels c).f 0)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ p + 1 by positivity)
  simp only [height_difference, cross_sum_definition, realized_L_lipschitz, f_zero_distance]
  linarith

def height_bounded_by (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (z : OnePoint (ZMod p) → M.F) (c ψ : bounded_measurable_function (p := p)) (C : ℝ) : Prop :=
  ∀ σ : galois_descent_data_galois_descent_heights (special_pair_set B), height_difference z c σ ψ ≤ C
theorem height_bounded_by.between_preserves_le {h_iso_2 ψ₁ ψ C} (h : height_bounded_by B z c h_iso_2 C) (hs : good_tuple_structure_growth_sequence_moments (B.invariant_extends_to_all_levels h_iso_2) (B.invariant_extends_to_all_levels ψ₁) (B.invariant_extends_to_all_levels ψ))
    (σ : galois_descent_data_galois_descent_heights (special_pair_set B)) : height_difference z c σ ψ ≤ C + height_difference z c σ ψ₁ := by
  obtain ⟨τ, hle, heq, bound_add_diophantine_approximation_bounds_7⟩ := σ.galois_descent_data_valuation_split (special_pair_V_relation B ψ₁)
  have h₁ : cross_sum_definition z σ ψ ≤ cross_sum_definition z τ ψ := Finset.sum_le_sum fun s _ => hle (z s) (B.invariant_extends_to_all_levels ψ).V
  have h₂ : cross_sum_definition z τ ψ₁ = cross_sum_definition z σ ψ₁ := Finset.sum_congr rfl fun s _ => heq (z s)
  have h₃ : cross_sum_definition z τ ψ = cross_sum_definition z τ h_iso_2 + cross_sum_definition z τ ψ₁ := by
    have hk := special_pair_V_relation B h_iso_2 _ (vv_pair_in_set B ψ₁)
    dsimp only at hk
    rw [cross_sum_definition, cross_sum_definition, cross_sum_definition, ← Finset.sum_add_distrib, val_is_binary_sum hs, (τ.smul_preserves_sup (vv_pair_in_set B ψ₁) hk).1]
    exact Finset.sum_congr rfl fun s _ => bound_add_diophantine_approximation_bounds_7 (z s) (B.invariant_extends_to_all_levels h_iso_2).V
  have h₄ := h τ
  rw [height_difference] at h₄
  rw [height_difference, height_difference, hs.f_zero_distance (B.Le_implies_mem h_iso_2 c) (B.Le_implies_mem ψ₁ c)]
  linarith
theorem height_bounded_by.add {h_iso_2 ψ₁ ψ C₀ C₁} (h₀ : height_bounded_by B z c h_iso_2 C₀) (h₁ : height_bounded_by B z c ψ₁ C₁)
    (hs : good_tuple_structure_growth_sequence_moments (B.invariant_extends_to_all_levels h_iso_2) (B.invariant_extends_to_all_levels ψ₁) (B.invariant_extends_to_all_levels ψ)) : height_bounded_by B z c ψ (C₀ + C₁) :=
  fun σ => (h₀.between_preserves_le hs σ).trans (by linarith [h₁ σ])
theorem height_bounded_by.convergence_via_distance {ψ ψ' C ρ} (h : height_bounded_by B z c ψ' C) (hρ : dist ((B.invariant_extends_to_all_levels ψ).f 0) ((B.invariant_extends_to_all_levels ψ').f 0) ≤ ρ) :
    height_bounded_by B z c ψ (C + realized_L_lipschitz B z c * ρ) :=
  fun σ => (height_difference_lipschitz_galois_descent_heights σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ bounded_error_constant_nonnegative))

end entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
