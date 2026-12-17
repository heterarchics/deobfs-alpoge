module

public import Proofs.bilinear_form_finite_field

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {G B L Z : full_equivalence_data a} {w η : linear_recurrence_and_polynomial_bounds p M}

structure frame_condition_structure (L G : full_equivalence_data a) (η : linear_recurrence_and_polynomial_bounds p M) : Prop where
  fin : η.martingale_integrable
  rep_norm_squared : norm_from_origin η ^ 2 = f_zero_distance G G / 2
  full : ∀ s, transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (G.midpoint_def s) η = f_zero_distance G G / 2
  con : ∀ s, transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (L.midpoint_def s) η = f_zero_distance L G / 2
  dg : η.sup_value = f_zero_distance L G

namespace frame_condition_structure

theorem promoted_Z (h : frame_condition_structure L G η) {s t u} (hst : s ≠ t) (transcendence_basis_implies_intermediate_field_generation : s ≠ u) (htu : t ≠ u) :
    Frame η (onepoint_embedding_zmodp_to_k p s) (onepoint_embedding_zmodp_to_k p t) (onepoint_embedding_zmodp_to_k p u) (L.midpoint_def s) (L.midpoint_def t) (G.midpoint_def u) where
  index_map_fin2_to_fin7 := (onepoint_embedding_zmodp_to_k p).injective.ne hst
  ac := (onepoint_embedding_zmodp_to_k p).injective.ne transcendence_basis_implies_intermediate_field_generation
  span_2 := (onepoint_embedding_zmodp_to_k p).injective.ne htu
  H_dominates_image := L.point_subspaces_orthogonal hst
  fin := h.fin
  dg := by rw [h.con, h.con, h.dg, add_halves]
  full := by rw [norm_at_s_squared_formula, h.rep_norm_squared, h.full, two_mul]

theorem support_pair (h : frame_condition_structure L G η) (s) : η.support_pair (onepoint_embedding_zmodp_to_k p s) = G.midpoint_def s :=
  distance_equality_implies_projection (by rw [norm_at_s_squared_formula, h.rep_norm_squared, h.full, two_mul])

theorem frame_evaluation_at_Z (h : frame_condition_structure L G η) (morphism_evaluation_at_points : all_four_evals_vanish Z L) (s) :
    transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (Z.midpoint_def s) η = f_zero_distance L G / 2 - cross_ratio_def Z L G := by
  obtain ⟨t, u, hst, transcendence_basis_implies_intermediate_field_generation, htu⟩ := exists_two_distinct_points_from_one s
  rw [(h.promoted_Z hst transcendence_basis_implies_intermediate_field_generation htu).frame_evaluation_at_Z (triple_product_same_index_combined_element_construction morphism_evaluation_at_points hst), h.con, cross_ratio_independent_of_point Z L G hst transcendence_basis_implies_intermediate_field_generation htu]
  ring

theorem frame_sum_formula (h : frame_condition_structure L G η) (morphism_evaluation_at_points : all_four_evals_vanish Z L) :
    field_extension_degree Z η = (p - 1) * f_zero_distance L G / 2 - (p + 1) * cross_ratio_def Z L G := by
  simp only [adelic_transcendence_setup.frame_sum_formula, h.frame_evaluation_at_Z morphism_evaluation_at_points, sum_constant_over_one_points, h.dg]
  ring
end frame_condition_structure

theorem onepoint_sum_bound_equality {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n) (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have h₁ : ∀ s, x s = n := fun s => by
    obtain ⟨t, u, hst, transcendence_basis_implies_intermediate_field_generation, htu⟩ := exists_two_distinct_points_from_one s
    have h₂ : ∑ v ∈ {s, t, u}, (n - x v) ≤ ∑ v, (n - x v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hst, transcendence_basis_implies_intermediate_field_generation]), Finset.sum_pair htu, Finset.sum_sub_distrib, sum_constant_over_one_points] at h₂
    linarith [hD t u htu, hx s]
  obtain ⟨t, u, hst, -, -⟩ := exists_two_distinct_points_from_one (OnePoint.infty : OnePoint (ZMod p))
  have h₃ := hD _ _ hst
  simp only [h₁, sum_constant_over_one_points] at h h₃
  exact ⟨h₁, by linarith⟩

theorem exists_weighted_element (hL : L.is_extremal_condition) : ∃ w : linear_recurrence_and_polynomial_bounds p M, frame_condition_structure L L w ∧ ((p : ℝ≥0) - 1) • w = to_multilinear_map L := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hm : ((p : ℝ≥0) - 1) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hm' : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by rw [NNReal.coe_sub hp.le]; simp
  have hp' : (p : ℝ) - 1 ≠ 0 := by rw [← hm']; exact_mod_cast hm
  set w : linear_recurrence_and_polynomial_bounds p M := ((p : ℝ≥0) - 1)⁻¹ • to_multilinear_map L with hw
  have hS : L.S = (p - 1) * norm_from_origin (L.midpoint_def OnePoint.infty) := hL
  have hfin : w.martingale_integrable := (pairing_property_of_map L).fin.smul _
  have h_red : norm_from_origin w ^ 2 = f_zero_distance L L / 2 := by
    rw [hw, norm_smul_normed_cone_structure, lift_finset_norm_squared_formula, hS, NNReal.coe_inv, hm', inv_mul_cancel_left₀ hp', norm_at_s_squared_formula]
  have total_coeff_degree : field_extension_degree L w = (p - 1) * (f_zero_distance L L / 2) := by
    have h₁ : field_extension_degree L w = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * field_extension_degree L (to_multilinear_map L) := transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_homogeneity _ _ _ _
    rw [h₁, self_equals_S_squared_collinear_betweenness_and_frame_decomposition_2, hS, mul_pow, norm_at_s_squared_formula, NNReal.coe_inv, hm']
    field_simp
  rw [frame_sum_formula] at total_coeff_degree
  obtain ⟨h₁, h₂⟩ := onepoint_sum_bound_equality (x := fun s => transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (L.midpoint_def s) w) (n := f_zero_distance L L / 2) (D := w.sup_value)
    (fun s => by
      have := distance_cauchy_schwarz_bound (onepoint_embedding_zmodp_to_k p s) (L.midpoint_def s) w
      rw [norm_at_s_squared_formula, h_red] at this
      linarith)
    (fun s t hst => two_point_distance_upper_bound ((onepoint_embedding_zmodp_to_k p).injective.ne hst) (L.point_subspaces_orthogonal hst) hfin) total_coeff_degree.ge
  exact ⟨w, ⟨hfin, h_red, h₁, h₁, by linarith⟩, by rw [hw, ← mul_smul, mul_inv_cancel₀ hm, _root_.one_smul]⟩

section
variable (hw : frame_condition_structure L L w) (h : good_tuple_structure_growth_sequence_moments G B L)
include h

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem decomposition_collinear_betweenness_and_frame_decomposition : f_zero_distance L G = f_zero_distance G G + f_zero_distance B G ∧ f_zero_distance L B = f_zero_distance B G + f_zero_distance B B ∧ f_zero_distance L L = f_zero_distance L G + f_zero_distance L B := by
  have hG := h.f_zero_distance G.equiv_relation_reflexive h.1.symm
  have hB := h.f_zero_distance h.1 B.equiv_relation_reflexive
  have hL := h.f_zero_distance (h.Le_implies_mem G.equiv_relation_reflexive h.1.symm).symm (h.Le_implies_mem h.1 B.equiv_relation_reflexive).symm
  exact ⟨hG, by rw [hB, inner_product_symmetry_inner_product_convergence G], by rw [hL, inner_product_symmetry_inner_product_convergence G, inner_product_symmetry_inner_product_convergence B]⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem G_point_decomposition {c e} (hce : c ≠ e) : G.midpoint_def c = L.midpoint_def c ⊞₂ B.midpoint_def e := by
  rw [h.midpoint_def, sieve_parameter_conditions.relation_descend (B.point_subspaces_orthogonal hce) (triple_product_same_index_combined_element_construction h.1 hce)]

include hw

theorem of_shifted_point (e) : inner_product_form w (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) = -f_zero_distance L B / 2 := by
  have hB : all_four_evals_vanish L B := h.Le_implies_mem h.1 B.equiv_relation_reflexive
  obtain ⟨t, u, het, h_u_distinct, htu⟩ := exists_two_distinct_points_from_one e
  rw [(hw.promoted_Z het h_u_distinct htu).distance_equality (triple_product_same_index_combined_element_construction hB.symm het), cross_pairing_formula hB h_u_distinct.symm]

theorem squared_norm_of_shifted_point (e) : norm_from_origin (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) ^ 2 = f_zero_distance G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := decomposition_collinear_betweenness_and_frame_decomposition h
  rw [norm_add_sq_x, hw.rep_norm_squared, ← inner_self_eq_norm_sq_normed_cone_structure_2, transcendental_extension_transcendental_valuation_approximation_2.distance_equality, cross_eval_same_index B.equiv_relation_reflexive, of_shifted_point hw h]
  linarith

theorem frame_property_of_shifted_point {s e c} (orthogonal_bracket_yields_scalar : s ≠ e) (eval2_homogeneous_scaling_compatible_embedding_lifting : s ≠ c) (valued_unique_under_divisibility : e ≠ c) :
    Frame (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) (onepoint_embedding_zmodp_to_k p s) (onepoint_embedding_zmodp_to_k p e) (onepoint_embedding_zmodp_to_k p c) (L.midpoint_def s) (L.midpoint_def e) (G.midpoint_def c) := by
  obtain ⟨h₁, h₂, h₃⟩ := decomposition_collinear_betweenness_and_frame_decomposition h
  have hB : all_four_evals_vanish L B := h.Le_implies_mem h.1 B.equiv_relation_reflexive
  have hfin : transcendental_extension_transcendental_valuation_approximation_2.martingale_integrable (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) := hw.fin.box (triangle_inequality_distance_collinear_betweenness_and_frame_decomposition _)
  have total_coeff_degree := three_point_distance_bound ((onepoint_embedding_zmodp_to_k p).injective.ne orthogonal_bracket_yields_scalar) ((onepoint_embedding_zmodp_to_k p).injective.ne eval2_homogeneous_scaling_compatible_embedding_lifting) ((onepoint_embedding_zmodp_to_k p).injective.ne valued_unique_under_divisibility)
    (L.midpoint_def s) (L.midpoint_def e) (G.midpoint_def c) (B.midpoint_def e) hw.fin
  rw [hw.con, hw.con, hw.dg, cross_pairing_formula hB orthogonal_bracket_yields_scalar, cross_eval_same_index hB, cross_pairing_formula h.1 valued_unique_under_divisibility.symm, inner_product_symmetry_inner_product_convergence G B] at total_coeff_degree
  have hcon := transcendental_extension_transcendental_valuation_approximation_2.additive_inequality w (onepoint_embedding_zmodp_to_k p c) (L.midpoint_def c) (B.midpoint_def e)
  rw [← G_point_decomposition h valued_unique_under_divisibility.symm, hw.con, dist_symm_normed_cone_structure, of_shifted_point hw h] at hcon
  have htwo := two_point_distance_upper_bound ((onepoint_embedding_zmodp_to_k p).injective.ne orthogonal_bracket_yields_scalar) (L.point_subspaces_orthogonal orthogonal_bracket_yields_scalar) hfin
  have hle := distance_cauchy_schwarz_bound (onepoint_embedding_zmodp_to_k p c) (G.midpoint_def c) (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e))
  rw [norm_at_s_squared_formula, squared_norm_of_shifted_point hw h] at hle
  refine ⟨(onepoint_embedding_zmodp_to_k p).injective.ne orthogonal_bracket_yields_scalar, (onepoint_embedding_zmodp_to_k p).injective.ne eval2_homogeneous_scaling_compatible_embedding_lifting, (onepoint_embedding_zmodp_to_k p).injective.ne valued_unique_under_divisibility, L.point_subspaces_orthogonal orthogonal_bracket_yields_scalar, hfin, ?_, ?_⟩
  · linarith
  · rw [norm_at_s_squared_formula, squared_norm_of_shifted_point hw h]
    linarith

theorem lower_bound_collinear_betweenness_and_frame_decomposition (e) : f_zero_distance L G / 2 ≤ inner_product_form w (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) := by
  obtain ⟨-, -, h₃⟩ := decomposition_collinear_betweenness_and_frame_decomposition h
  have h₄ := inner_add_le_right w w (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e))
  rw [inner_self_eq_norm_sq_normed_cone_structure_2, hw.rep_norm_squared, of_shifted_point hw h] at h₄
  linarith

theorem shifted_point_independent_of_index (s e) : w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def s) = w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e) := by
  by_cases orthogonal_bracket_yields_scalar : s = e
  · rw [orthogonal_bracket_yields_scalar]
  obtain ⟨h₁, h₂, h₃⟩ := decomposition_collinear_betweenness_and_frame_decomposition h
  have hB : all_four_evals_vanish L B := h.Le_implies_mem h.1 B.equiv_relation_reflexive
  obtain ⟨c, eval2_homogeneous_scaling_compatible_embedding_lifting, valued_unique_under_divisibility⟩ := exists_third_distinct_point_collinear_betweenness_and_frame_decomposition_2 s e
  have h₄ := (frame_property_of_shifted_point hw h orthogonal_bracket_yields_scalar eval2_homogeneous_scaling_compatible_embedding_lifting valued_unique_under_divisibility).distance_equality (triple_product_same_index_combined_element_construction hB.symm orthogonal_bracket_yields_scalar)
  rw [cross_pairing_formula h.1 eval2_homogeneous_scaling_compatible_embedding_lifting.symm, inner_product_symmetry_inner_product_convergence G B] at h₄
  have h₅ := inner_add_le_right (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) w (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def s))
  have h₆ := lower_bound_collinear_betweenness_and_frame_decomposition hw h e
  rw [dist_symm_normed_cone_structure] at h₆
  refine (norm_eq_of_inequality ?_).symm
  rw [squared_norm_of_shifted_point hw h, squared_norm_of_shifted_point hw h]
  linarith

theorem L_G_shifted (e) : frame_condition_structure L G (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) := by
  have hG : all_four_evals_vanish L G := h.Le_implies_mem G.equiv_relation_reflexive h.1.symm
  have hfin : transcendental_extension_transcendental_valuation_approximation_2.martingale_integrable (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) := hw.fin.box (triangle_inequality_distance_collinear_betweenness_and_frame_decomposition _)
  have term_swgjgp : ∀ s, transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (G.midpoint_def s) (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) = f_zero_distance G G / 2 := fun s => by
    obtain ⟨t, u, hst, transcendence_basis_implies_intermediate_field_generation, htu⟩ := exists_two_distinct_points_from_one s
    have h₁ := (frame_property_of_shifted_point hw h htu hst.symm transcendence_basis_implies_intermediate_field_generation.symm).full
    have h₂ := distance_cauchy_schwarz_bound (onepoint_embedding_zmodp_to_k p s) (G.midpoint_def s) (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def u))
    rw [norm_at_s_squared_formula, squared_norm_of_shifted_point hw h, shifted_point_independent_of_index hw h u e] at h₁ h₂
    linarith
  have hcon : ∀ s, transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (L.midpoint_def s) (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) = f_zero_distance L G / 2 := fun s => by
    have h₁ := transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) (onepoint_embedding_zmodp_to_k p s) (L.midpoint_def s)
    rw [distance_equality_implies_projection (z := G.midpoint_def s) (by rw [norm_at_s_squared_formula, squared_norm_of_shifted_point hw h, term_swgjgp, two_mul]), cross_eval_same_index hG] at h₁
    have h₂ := transcendental_extension_transcendental_valuation_approximation_2.eval_triangle_inequality_martingale_evaluation_projection_properties w (w ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (B.midpoint_def e)) (onepoint_embedding_zmodp_to_k p s) 0 (L.midpoint_def s)
    have h₃ : dist (0 : M.F) (L.midpoint_def s) ^ 2 = f_zero_distance L L / 2 := by rw [dist_comm]; exact norm_at_s_squared_formula L s
    rw [h₃, hw.rep_norm_squared, hw.con, transcendental_extension_transcendental_valuation_approximation_2.zero_element_evaluation_continuity_lipschitz, transcendental_extension_transcendental_valuation_approximation_2.zero_element_evaluation_continuity_lipschitz] at h₂
    rw [show f_zero_distance L L / 2 + f_zero_distance L L / 2 - 2 * (f_zero_distance L L / 2 - 0) = 0 by ring, Real.sqrt_zero] at h₂
    linarith [lower_bound_collinear_betweenness_and_frame_decomposition hw h e]
  refine ⟨hfin, squared_norm_of_shifted_point hw h e, term_swgjgp, hcon, le_antisymm ?_ ?_⟩
  · obtain ⟨t, u, het, h_u_distinct, htu⟩ := exists_two_distinct_points_from_one e
    have h₁ := (frame_property_of_shifted_point hw h het.symm htu h_u_distinct).dg
    rw [hcon, hcon] at h₁
    linarith
  · obtain ⟨t, het, -⟩ := exists_third_distinct_point_collinear_betweenness_and_frame_decomposition_2 e e
    have h₁ := two_point_distance_upper_bound ((onepoint_embedding_zmodp_to_k p).injective.ne het) (L.point_subspaces_orthogonal het) hfin
    rw [hcon, hcon] at h₁
    linarith
end

end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
