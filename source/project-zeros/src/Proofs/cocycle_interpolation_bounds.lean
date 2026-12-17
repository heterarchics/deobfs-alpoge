module

public import Proofs.admissible_valuation_limit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : finite_strict_complete_distance.{0} K}

theorem eq_of_norm_sum_le_inner {X : Type*} [MetricSpace X] [normed_smul_metric_space X] {x y : X}
    (h : norm_from_origin x ^ 2 + norm_from_origin y ^ 2 ≤ 2 * inner_product_form x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_sq_expansion_normed_cone_structure x y])

theorem parallelogram_inequality_collinear_betweenness_and_frame_decomposition {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x y : X) :
    2 * inner_product_form x y ≤ norm_from_origin x ^ 2 + norm_from_origin y ^ 2 := by
  nlinarith [dist_sq_expansion_normed_cone_structure x y]

theorem module_element_is_in_span (u : weight_support_and_adic_conditions M) : (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv K p) u).martingale_integrable := by
  simp [martingale_type_via_monotone_linear_growth.martingale_integrable, martingale_type_via_monotone_linear_growth.principal_norm_zero]

private theorem interpolation_uniqueness {N : Finset (OnePoint K)} {y y' : OnePoint K → weight_support_and_adic_conditions M} {h h' : linear_recurrence_and_polynomial_bounds p M}
    (H : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N y h) (H' : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N y' h') (e : ∀ v ∈ N, y v = y' v) : h = h' :=
  dist_le_zero.1 ((H.limit_is_lipschitz H').trans (Finset.sum_nonpos fun v boolean_component_weight => by rw [e v boolean_component_weight, dist_self]))

private theorem three_point_cocycle_evaluation [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {n n' z : weight_support_and_adic_conditions M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hz : valid_params_probabilistic_independence_bounds n n' z)
    {y : OnePoint K → weight_support_and_adic_conditions M} (ha : y a = n) (hb : y b = n') (hc : y c = z) :
    complex_place_gaussian_factor p {a, b, c} y = martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z := by
  let w₀ : OnePoint K → weight_support_and_adic_conditions M := fun v => if v = c then z else 0
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  let β : OnePoint K → ℝ≥0 := fun v => if v = b then 1 else 0
  let w₁ : OnePoint K → weight_support_and_adic_conditions M := fun v => w₀ v ⊞₂ α v • n
  let w₂ : OnePoint K → weight_support_and_adic_conditions M := fun v => w₁ v ⊞₂ β v • n'
  have p₀ : ∀ v, valid_params_probabilistic_independence_bounds n n' (w₀ v) := fun v => by
    by_cases h : v = c <;> simp [w₀, h, hz, relation_at_zero]
  have p₁ : ∀ v, valid_params_probabilistic_independence_bounds n n' (w₁ v) := fun v => (p₀ v).box hn ((xor_zero_implies_opposite_elements hn).smul _)
  have H₀ : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure {a, b, c} w₀ (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv K p) z) := by
    refine ⟨module_element_is_in_span z, fun ξ hξ => ?_, ?_⟩
    · simpa [martingale_type_via_monotone_linear_growth.divisibility_relation, hab, hac, hbc, w₀, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz] using triangle_inequality_circumradius_bound p hbc 0 z hξ
    · rw [martingale_type_via_monotone_linear_growth.energy_of_embedded, ← norm_sq_eq_sq_norm, martingale_type_via_monotone_linear_growth.frame_distance_equality]
      simp [w₀, hab, hac, hbc, norm_sq_eq_sq_norm]
  have e₀ := interpolation_uniqueness (limit_satisfies_property p _ w₀) H₀ fun _ _ => rfl
  refine (interpolation_uniqueness (limit_satisfies_property p _ y) (limit_satisfies_property p _ w₂) fun v boolean_component_weight => ?_).trans
    (martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => ?_)
  · simp at boolean_component_weight
    rcases boolean_component_weight with rfl | rfl | rfl <;>
      simp [w₂, w₁, w₀, α, β, ha, hb, hc, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · rw [limit_component_identity, martingale_type_via_monotone_linear_growth.principal_projection_identity, sum_add_smul_eq p _ w₁ s hn.symm
      (fun v _ => (hn.symm.step_partition_characterization _).mpr (p₁ v).symm) β,
      sum_add_smul_eq p _ w₀ s hn (fun v _ => (hn.step_partition_characterization _).mpr (p₀ v)) α,
      ← limit_component_identity, e₀, martingale_type_via_monotone_linear_growth.principal_projection_identity]
    simpa [α, β, hab, hac, hbc] using hz.of_stab hn

theorem three_point_cocycle_projection [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {y : OnePoint K → weight_support_and_adic_conditions M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (y a) (y b))
    (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (y a) (y b) (y c)) (s : OnePoint K) :
    limit_of_frobenius_twists p {a, b, c} y s = y c := by
  rw [← limit_component_identity, three_point_cocycle_evaluation (p := p) hab hac hbc hn ((hn.step_partition_characterization _).mp hz) rfl rfl rfl, martingale_type_via_monotone_linear_growth.principal_projection_identity]

theorem exists_pow_two_bound [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x y z : weight_support_and_adic_conditions M) : ∃ l : OnePoint K → weight_support_and_adic_conditions M, l a = x ∧ l b = y ∧ l c = z ∧
      ∀ ξ : linear_recurrence_and_polynomial_bounds p M,
        martingale_type_via_monotone_linear_growth.divisibility_relation {a, b, c} l ξ = martingale_type_via_monotone_linear_growth.lipschitz_extension a x ξ + martingale_type_via_monotone_linear_growth.lipschitz_extension b y ξ + martingale_type_via_monotone_linear_growth.lipschitz_extension c z ξ - ξ.sup_value := by
  refine ⟨fun v => if v = a then x else if v = b then y else z, by simp, by simp [hab.symm],
    by simp [hac.symm, hbc.symm], fun ξ => ?_⟩
  simp [martingale_type_via_monotone_linear_growth.divisibility_relation, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc]

theorem three_point_cocycle_distance_bound {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : weight_support_and_adic_conditions M}
    (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hz : valid_params_probabilistic_independence_bounds n n' z) {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension a n ξ + martingale_type_via_monotone_linear_growth.lipschitz_extension b n' ξ + martingale_type_via_monotone_linear_growth.lipschitz_extension c z ξ - ξ.sup_value ≤ inner_product_form ξ (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z) := by
  classical
  obtain ⟨l, ha, hb, hc, hl⟩ := exists_pow_two_bound (p := p) hab hac hbc n n' z
  have h := (limit_satisfies_property p {a, b, c} l).le ξ hξ
  rwa [hl, three_point_cocycle_evaluation hab hac hbc hn hz ha hb hc] at h

theorem three_point_cocycle_shift_inequality {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : weight_support_and_adic_conditions M)
    {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension a x ξ + martingale_type_via_monotone_linear_growth.lipschitz_extension b y ξ + martingale_type_via_monotone_linear_growth.lipschitz_extension c z ξ - ξ.sup_value + (inner_product_form x u + inner_product_form y u + inner_product_form z u) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension a x (ξ ⊞₂ martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) + martingale_type_via_monotone_linear_growth.lipschitz_extension b y (ξ ⊞₂ martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) +
        martingale_type_via_monotone_linear_growth.lipschitz_extension c z (ξ ⊞₂ martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) - martingale_type_via_monotone_linear_growth.sup_value (ξ ⊞₂ martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := exists_pow_two_bound (p := p) hab hac hbc x y z
  have h := martingale_type_via_monotone_linear_growth.superadditive {a, b, c} l hξ (module_element_is_in_span (p := p) u)
  simp only [hl, martingale_type_via_monotone_linear_growth.eval_eq_integral_on_sub] at h
  linarith [show (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv K p) u).sup_value = 0 by simp [martingale_type_via_monotone_linear_growth.sup_value, martingale_type_via_monotone_linear_growth.principal_norm_zero]]

theorem subadditivity_of_pairing_bound {a b : OnePoint K} (hab : a ≠ b) {n n' : weight_support_and_adic_conditions M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) : martingale_type_via_monotone_linear_growth.lipschitz_extension a n ξ + martingale_type_via_monotone_linear_growth.lipschitz_extension b n' ξ ≤ ξ.sup_value := by
  have h := (triangle_inequality_circumradius_bound p hab n n' hξ).trans (martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation _ _ a)
  rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, show n ⊞₂ n' = 0 from hn, inner_zero_right_normed_cone_structure_3] at h
  linarith

theorem pairing_am_gm_inequality (s : OnePoint K) (z : weight_support_and_adic_conditions M) (ξ : linear_recurrence_and_polynomial_bounds p M) :
    2 * martingale_type_via_monotone_linear_growth.lipschitz_extension s z ξ ≤ norm_from_origin z ^ 2 + norm_from_origin ξ ^ 2 := by
  have h := parallelogram_inequality_collinear_betweenness_and_frame_decomposition z (ξ.support_pair s)
  rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3] at h
  linarith [martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (ξ := ξ) (s := s) (z := z)]

theorem norm_eq_under_scaling_bound {s : OnePoint K} {z : weight_support_and_adic_conditions M} {ξ : linear_recurrence_and_polynomial_bounds p M}
    (h : norm_from_origin z ^ 2 + norm_from_origin ξ ^ 2 ≤ 2 * martingale_type_via_monotone_linear_growth.lipschitz_extension s z ξ) : ξ.support_pair s = z :=
  (eq_of_norm_sum_le_inner (by rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]; linarith [martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (ξ := ξ) (s := s) (z := z)])).symm

structure Frame (η : linear_recurrence_and_polynomial_bounds p M) (a b c : OnePoint K) (n n' y : weight_support_and_adic_conditions M) : Prop where
  index_map_fin2_to_fin7 : a ≠ b
  ac : a ≠ c
  quarter_min : b ≠ c
  top_relation : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n'
  fin : η.martingale_integrable
  dg : η.sup_value ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension a n η + martingale_type_via_monotone_linear_growth.lipschitz_extension b n' η
  full : norm_from_origin y ^ 2 + norm_from_origin η ^ 2 ≤ 2 * martingale_type_via_monotone_linear_growth.lipschitz_extension c y η

namespace Frame
variable {η : linear_recurrence_and_polynomial_bounds p M} {a b c : OnePoint K} {n n' y z : weight_support_and_adic_conditions M}

theorem frame_approximation_bound (h : Frame η a b c n n' y) (hz : valid_params_probabilistic_independence_bounds n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    inner_product_form y z ≤ inner_product_form η (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z) + ε * norm_from_origin z ^ 2 / 2 := by
  have hy : norm_from_origin η = norm_from_origin y := by rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (s := c), norm_eq_under_scaling_bound h.full]
  have h₁ := three_point_cocycle_distance_bound h.index_map_fin2_to_fin7 h.ac h.quarter_min h.top_relation (hz.smul ε) h.fin
  have h₂ := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (ξ := η) (s := c) (z := y) (z' := ε • z)
  have h₃ := dist_sq_expansion_normed_cone_structure y (ε • z)
  have hf := h.full
  rw [martingale_type_via_monotone_linear_growth.principal_smul_compat, ← one_smul ℝ≥0 η, smul_invariant_dist, one_smul] at h₁
  rw [← one_smul ℝ≥0 y, smul_invariant_dist, one_smul, norm_smul_nnreal] at h₃
  rw [hy] at h₂ hf
  simp only [NNReal.coe_one, one_mul] at h₁ h₃
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ε from hε)
  nlinarith [sq_nonneg (norm_from_origin y - dist y (ε • z)), h.dg]

theorem frame_distance_equality (h : Frame η a b c n n' y) (hz : valid_params_probabilistic_independence_bounds n n' z) : inner_product_form η (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z) = inner_product_form y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun e he => ?_)
  · simpa [martingale_type_via_monotone_linear_growth.principal_projection_identity, norm_eq_under_scaling_bound h.full] using
      martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation (ξ := η) (η := martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv K p) z) (s := c)
  · have hq : 0 < norm_from_origin z ^ 2 + 1 := by positivity
    have h₁ : inner_product_form y z ≤ inner_product_form η (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z) + e / (norm_from_origin z ^ 2 + 1) * norm_from_origin z ^ 2 / 2 :=
      h.frame_approximation_bound hz (ε := ⟨_, (div_pos      he hq).le⟩) (NNReal.coe_pos.1 (div_pos he hq))
    have h₂ : e / (norm_from_origin z ^ 2 + 1) * norm_from_origin z ^ 2 ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀  hq]
      nlinarith
    linarith

theorem frame_value_subtraction (h : Frame η a b c n n' y) (hz : valid_params_probabilistic_independence_bounds n n' z) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension a z η = martingale_type_via_monotone_linear_growth.lipschitz_extension a n η + inner_product_form y (z ⊞₂ n') := by
  have hip := h.frame_distance_equality (hz.box h.top_relation (xor_zero_implies_opposite_elements h.top_relation.symm).symm)
  refine le_antisymm ?_ ?_
  · linarith [hip ▸ triangle_inequality_circumradius_bound p h.index_map_fin2_to_fin7 z n' h.fin, h.dg]
  · have h₁ := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := η) (s := a) (z := n) (z' := z ⊞₂ n')
    rw [op_commutativity n, hz.symm.of_stab h.top_relation.symm, inner_symm_normed_cone_structure, hip] at h₁
    linarith

end Frame

end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
