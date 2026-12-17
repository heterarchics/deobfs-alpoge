module
public import Proofs.aeval_coprimality_step

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendental_extension_class_valuation_derivation_degree k K] {σ : hyperbolic_graph_data} {ξ υ : K}
  {x : σ.constraint_type_map_ring_hom_group → k}

namespace hyperbolic_graph_data
omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem place_maps_coefficients_to_unit_ball (P : place_type_measure_minkowski_constructions k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (P.2.2 a ha).le

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem place_bound_on_polynomial_construction (P : place_type_measure_minkowski_constructions k K) {μ : ℤᵐ⁰} (d : ℕ) (q : k[X][Y]) {w u v : K}
    (hw : P.1 w ≤ μ) (hu : P.1 u ≤ μ) (boolean_component_weight : P.1 v ≤ μ) : P.1 (poly_homogeneous_eval d q w u v) ≤ μ ^ d := by
  unfold poly_homogeneous_eval
  refine Valuation.map_sum_le _ fun j hj => Valuation.map_sum_le _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  calc _ ≤ 1 * μ ^ i * μ ^ j * μ ^ (d - i - j) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (place_maps_coefficients_to_unit_ball P _) (pow_le_pow_left' hu i))
          (pow_le_pow_left' boolean_component_weight j)) (pow_le_pow_left' hw _)
    _ = μ ^ d := by rw [one_mul, ← pow_add, ← pow_add]; congr 1; omega

private theorem multiplicative_equality_from_inequality {a b A B : ℤᵐ⁰} (ha : a ≤ A) (hb : b ≤ B) (hA : A ≠ 0) (h : A * B ≤ a * b) :
    b = B := by
  by_contra kernel_nonzero
  have hlt : A * b < A * B := (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hA)).2 (lt_of_le_of_ne hb kernel_nonzero)
  exact (h.trans (mul_le_mul' ha le_rfl)).not_gt hlt

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem Core.opens_range_cover (h : Core x) (hc : σ.good_polynomial_conditions_map_ring_hom_group ξ υ (eqn_poly x) (num_poly_base x)) (b : Fin 2)
    (j : Fin 3) :
    σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.base b) j ^ (4 * σ.degree_param_map_ring_hom_group + 1) =
      ∑ b', poly_homogeneous_eval (3 * σ.degree_param_map_ring_hom_group + 1) (cover_poly_from_constraint x b j b')
          (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.base b') 0)
          (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.base b') 1)
          (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.base b') 2) *
        (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.base b') 0 *
          poly_homogeneous_eval (σ.degree_param_map_ring_hom_group - 1) (derivative (eqn_poly x (σ.base b')))
            (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.base b') 0)
            (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.base b') 1)
            (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.base b') 2)) := by
  have hn : 1 ≤ σ.degree_param_map_ring_hom_group := by have := σ.two_le; unfold degree_param_map_ring_hom_group; omega
  have hb := hc.consequences_map_ring_hom_group
  have key := (hb.1.eval_eq_iff_divisibility hb.2.1 σ.degree_param_map_ring_hom_group (4 * (4 * σ.degree_param_map_ring_hom_group + 1)) _ _).2 (h.cover b j)
  have hF : ∀ c d q, aeval_ratio_derivative_power ξ υ (eqn_poly x σ.base_point_of_sigma) σ.degree_param_map_ring_hom_group (4 * d) (σ.transition_poly (num_poly_base x) c d q) =
      poly_homogeneous_eval d q (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 0)
        (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 1) (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 2) :=
    fun c d q => hc.eval_degree_four_times_d c d q
  rw [show 4 * (4 * σ.degree_param_map_ring_hom_group + 1) = (4 * σ.degree_param_map_ring_hom_group + 1) * 4 by ring, eval_pow_decomposition] at key
  refine key.trans ?_
  rw [show (4 * σ.degree_param_map_ring_hom_group + 1) * 4 = 4 * (3 * σ.degree_param_map_ring_hom_group + 1) + (4 + 4 * (σ.degree_param_map_ring_hom_group - 1)) by omega]
  rw [← Finset.sum_congr rfl fun b' _ => one_smul k (σ.transition_poly (num_poly_base x) (σ.base b') (3 * σ.degree_param_map_ring_hom_group + 1)
    (cover_poly_from_constraint x b j b') * (num_poly_base x (σ.s (σ.base b') 0) * σ.aux_poly (eqn_poly x) (num_poly_base x) (σ.base b'))),
    eval_linear_combination_linear_recurrence_and_polynomial_bounds]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [one_smul, eval_mul_decomposition, eval_mul_decomposition, hF]
  exact congrArg _ (congrArg _ (hF _ _ _))

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem core_component_derivative_factorization (hc : σ.good_polynomial_conditions_map_ring_hom_group ξ υ (eqn_poly x) (num_poly_base x)) (c : σ.Γ) :
    σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 0 *
        poly_homogeneous_eval (σ.degree_param_map_ring_hom_group - 1) (derivative (eqn_poly x c))
          (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 0)
          (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 1)
          (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 2) =
      σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 0 ^ σ.degree_param_map_ring_hom_group *
        aevalAeval (σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c) (σ.eval2_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c)
          (derivative (eqn_poly x c)) := by
  have hn : 1 ≤ σ.degree_param_map_ring_hom_group := by have := σ.two_le; unfold degree_param_map_ring_hom_group; omega
  have hp := hc.eval_degree_four_identity c
  have hF := hc.eval_degree_four_times_d c (σ.degree_param_map_ring_hom_group - 1) (derivative (eqn_poly x c))
  unfold scaled_derivative_evaluation at hp
  rw [hc.natDegree_eq] at hp
  rw [← hp, ← hF]
  simp only [specialized_aeval_ratio]
  rw [show 4 * σ.degree_param_map_ring_hom_group = 4 + 4 * (σ.degree_param_map_ring_hom_group - 1) by omega, eval_mul_decomposition]
  rfl

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem Core.core_base_element_place_disjunction (h : Core x) (hc : σ.good_polynomial_conditions_map_ring_hom_group ξ υ (eqn_poly x) (num_poly_base x)) (P : place_type_measure_minkowski_constructions k K) :
    σ.is_special_point_at_galois_element ξ υ (eqn_poly x) (num_poly_base x) (σ.base 0) P ∨
      σ.is_special_point_at_galois_element ξ υ (eqn_poly x) (num_poly_base x) (σ.base 1) P := by
  classical
  have hn : 1 ≤ σ.degree_param_map_ring_hom_group := by have := σ.two_le; unfold degree_param_map_ring_hom_group; omega
  let S : Fin 2 → Fin 3 → K := fun b j => σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.base b) j
  obtain ⟨⟨b, j⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 3))
    (fun p => P.1 (S p.1 p.2)) Finset.univ_nonempty
  have hle : ∀ b' j', P.1 (S b' j') ≤ P.1 (S b j) := fun b' j' => hmax ⟨b', j'⟩ (Finset.mem_univ _)
  have hμ : P.1 (S b j) ≠ 0 := by
    intro h0
    have h_val_bound_10 := le_antisymm ((hle 0 0).trans h0.le) zero_le
    exact hc.ne_zero _ ((Valuation.zero_iff _).1 h_val_bound_10)
  have house_pow_le_pow_house : ∀ m, P.1 (S b j) ^ m ≠ 0 := fun m => pow_ne_zero _ hμ
  have fiber_product_construction := h.opens_range_cover hc b j
  have hex : ∃ b', P.1 (S b j) ^ (4 * σ.degree_param_map_ring_hom_group + 1) ≤
      P.1 (poly_homogeneous_eval (3 * σ.degree_param_map_ring_hom_group + 1) (cover_poly_from_constraint x b j b') (S b' 0) (S b' 1) (S b' 2) *
        (S b' 0 * poly_homogeneous_eval (σ.degree_param_map_ring_hom_group - 1) (derivative (eqn_poly x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2))) := by
    by_contra kernel_nonzero
    simp only [not_exists, not_le] at kernel_nonzero
    have hlt := Valuation.map_sum_lt (P.1) (s := Finset.univ) (house_pow_le_pow_house _) fun b' _ => kernel_nonzero b'
    rw [← fiber_product_construction, map_pow] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b', hb'⟩ := hex
  have hH := place_bound_on_polynomial_construction P (3 * σ.degree_param_map_ring_hom_group + 1) (cover_poly_from_constraint x b j b') (hle b' 0) (hle b' 1) (hle b' 2)
  have hQ := place_bound_on_polynomial_construction P (σ.degree_param_map_ring_hom_group - 1) (derivative (eqn_poly x (σ.base b'))) (hle b' 0) (hle b' 1)
    (hle b' 2)
  rw [map_mul, map_mul] at hb'
  rw [show P.1 (S b j) ^ (4 * σ.degree_param_map_ring_hom_group + 1) =
      P.1 (S b j) ^ (3 * σ.degree_param_map_ring_hom_group + 1) * (P.1 (S b j) * P.1 (S b j) ^ (σ.degree_param_map_ring_hom_group - 1)) by
    rw [← pow_succ', ← pow_add]; congr 1; omega] at hb'
  have h1 := multiplicative_equality_from_inequality hH (mul_le_mul' (hle b' 0) hQ) (house_pow_le_pow_house _) hb'
  have h2 : P.1 (S b' 0) = P.1 (S b j) := by
    refine multiplicative_equality_from_inequality hQ (hle b' 0) (house_pow_le_pow_house _) ?_
    rw [mul_comm _ (P.1 (S b' 0)), h1, mul_comm]
  have h3 : P.1 (poly_homogeneous_eval (σ.degree_param_map_ring_hom_group - 1) (derivative (eqn_poly x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2)) =
      P.1 (S b j) ^ (σ.degree_param_map_ring_hom_group - 1) := by
    refine multiplicative_equality_from_inequality (hle b' 0) hQ hμ ?_
    rw [h1]
  have hS0 : S b' 0 ≠ 0 := fun h0 => hμ (by rw [← h2, h0, map_zero])
  have every_mv_polynomial_is_bounded := core_component_derivative_factorization hc (σ.base b')
  have hsplit : ∀ z : K, z ^ σ.degree_param_map_ring_hom_group = z * z ^ (σ.degree_param_map_ring_hom_group - 1) := fun z => by
    rw [← pow_succ']; congr 1; omega
  rw [hsplit, mul_assoc] at every_mv_polynomial_is_bounded
  have h_mul_cancel := mul_left_cancel₀ hS0 every_mv_polynomial_is_bounded
  have cone_satisfaction_2 : σ.is_special_point_at_galois_element ξ υ (eqn_poly x) (num_poly_base x) (σ.base b') P := by
    refine ⟨?_, ?_⟩
    · change P.1 (S b' 1 / S b' 0) ≤ 1
      rw [map_div₀, h2]
      exact (div_le_one₀ (zero_lt_iff.2 hμ)).2 (hle b' 1)
    · have boolean_component_weight := congrArg P.1 h_mul_cancel
      rw [h3, map_mul, map_pow, h2] at boolean_component_weight
      exact (mul_eq_left₀ (house_pow_le_pow_house _)).1 boolean_component_weight.symm
  fin_cases b'
  · exact Or.inl cone_satisfaction_2
  · exact Or.inr cone_satisfaction_2

theorem Core.core_indexing_identity (h : Core x) (hc : σ.good_polynomial_conditions_map_ring_hom_group ξ υ (eqn_poly x) (num_poly_base x)) (c : σ.Γ)
    (s : σ.poly_degree_bound_structure) : σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) s =
      σ.evaluate_polynomial_at_point ξ υ (eqn_poly x) (num_poly_base x) c (σ.wt s) (num_poly x c s) :=
  (hc.evaluation_equivalence c _ (poly_cs_degree_le x c s)).1 (h.transition c s)

theorem Core.core_membership_in_target_set (h : Core x) (hc : σ.good_polynomial_conditions_map_ring_hom_group ξ υ (eqn_poly x) (num_poly_base x)) (s : σ.poly_degree_bound_structure) :
    σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) s ∈ def_zsmul_submodule k ξ (σ.wt s) :=
  hc.eval_membership_under_cover (h.core_base_element_place_disjunction hc) (h.core_indexing_identity hc _ s)

theorem Core.core_scalar_multiple_property (h : Core x) (hc : σ.good_polynomial_conditions_map_ring_hom_group ξ υ (eqn_poly x) (num_poly_base x)) {c : σ.Γ}
    {P : place_type_measure_minkowski_constructions k K} (hP : σ.is_special_point_at_galois_element ξ υ (eqn_poly x) (num_poly_base x) c P) :
    valuation_exponential_condition (((4 : ℕ) : ℤ) • finsupp_valuation k ξ) (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 0) P := by
  have complex_sign_to_zmod2 := hc.valuation_exp_scaling hP (σ.wt (σ.s c 0)) (num_poly x c (σ.s c 0))
  rw [← h.core_indexing_identity hc c (σ.s c 0)] at complex_sign_to_zmod2
  have cone_witt_cond : σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.s c 0) =
      σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 0 := by
    change σ.specialized_aeval_ratio ξ υ (eqn_poly x) (σ.wt (σ.s c 0)) _ = σ.specialized_aeval_ratio ξ υ (eqn_poly x) 4 _
    rw [σ.weight_eq_four]
  rw [cone_witt_cond, σ.weight_eq_four] at complex_sign_to_zmod2
  unfold valuation_exponential_condition
  rw [complex_sign_to_zmod2]
  have intertwining_structured_decomposition_partition_3 := hc.half_module c
  have hx := hP.1
  have hy := valuation_y_bound_from_monic_poly P intertwining_structured_decomposition_partition_3.monic intertwining_structured_decomposition_partition_3.aeval_eq_zero hx
  obtain ⟨q, hq⟩ := h.unit c
  have he := congrArg (aevalAeval (σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c)
    (σ.eval2_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c)) hq
  rw [map_sub, map_mul, map_mul, intertwining_structured_decomposition_partition_3.aeval_eq_zero, zero_mul, sub_eq_zero, map_pow] at he
  have h1 : P.1 (aevalAeval (σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c) (σ.eval2_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c)
      (num_poly x c (σ.s c 0))) * P.1 (aevalAeval (σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c)
      (σ.eval2_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c) (unit_poly_map_ring_hom_group x c)) = 1 := by
    rw [← map_mul, he, map_pow, hP.2, one_pow]
  have hN := le_antisymm (valuation_le_one_on_aevalAeval P hx hy _)
    (h1.symm.le.trans (mul_le_of_le_one_right' (valuation_le_one_on_aevalAeval P hx hy _)))
  rw [hN, one_mul]

end hyperbolic_graph_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
