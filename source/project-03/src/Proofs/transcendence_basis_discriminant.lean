module
public import Proofs.core_height_valuation

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendental_extension_class_valuation_derivation_degree k K] {σ : hyperbolic_graph_data} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.poly_degree_bound_structure → k[X][Y]}

private theorem coprime_shift_mul {A : derivation_structure_standard_etale_charts k K} {s f : K} {P : place_type_measure_minkowski_constructions k K} (h : valuation_exponential_condition A s P) (hf : f ≠ 0) :
    valuation_exponential_condition (A - monomial_weight k f) (s * f) P := by
  rw [valuation_exponential_condition, map_mul, h, P.v_as_polynomial_in_V hf, ← WithZero.exp_add, Finsupp.sub_apply, valuation_of_element, sub_eq_add_neg]

theorem full_triple_polynomial_structure.le_mul_right_mono {A : derivation_structure_standard_etale_charts k K} {s : Fin 3 → K} {E : k[X][Y]} (h : full_triple_polynomial_structure A s E) {f : K} (hf : f ≠ 0) :
    full_triple_polynomial_structure (A - monomial_weight k f) (fun j => s j * f) E ∧ ratio_first_second (fun j => s j * f) = ratio_first_second s ∧
      ratio_first_third (fun j => s j * f) = ratio_first_third s := by
  have hx : ratio_first_second (fun j => s j * f) = ratio_first_second s := mul_div_mul_right _ _ hf
  have hy : ratio_first_third (fun j => s j * f) = ratio_first_third s := mul_div_mul_right _ _ hf
  refine ⟨⟨⟨fun i => ?_, fun P => (h.free P).imp (coprime_shift_mul · hf) (coprime_shift_mul · hf), ?_, ?_⟩,
    ?_, h.poly_degree_le_2, ?_⟩, hx, hy⟩
  · rcases eq_or_ne (s i) 0 with e | e
    · simp [e]
    rw [mem_divisor_module_iff (mul_ne_zero e hf), p_adic_val_times_p_pow_m e hf]
    convert (mem_divisor_module_iff e).1 (h.mem i) using 1
    abel
  · rw [hx]; exact h.transcendental
  · rw [hx, hy]; exact h.adjoin_conjugate_ranges_is_top
  · rw [hx, hy]; exact h.half_module
  · rw [hx]; exact h.coordinate_field_transcendental_separable

namespace hyperbolic_graph_data

theorem construction_satisfies_properties (hg : genus_2 k K = σ.g) {x₀ : K} (hx₀ : dual_separation_condition k x₀) {s : σ.Γ → Fin 3 → K}
    (hs : ∀ c, full_triple_polynomial_structure (((4 : ℕ) : ℤ) • finsupp_valuation k x₀) (s c) (G c)) (hξ : ξ = ratio_first_second (s σ.base_point_of_sigma))
    (ratio_eq_first_third : υ = ratio_first_third (s σ.base_point_of_sigma)) {a : k} (ha : a ≠ 0)
    (hN : ∀ c j, σ.triple_section_aeval_ratio ξ υ G N c j = a • (s c j * dual_derivation k ξ x₀ ^ 4))
    (hmem : ∀ t, σ.section_aeval_ratio ξ υ G N t ∈ def_zsmul_submodule k ξ (σ.wt t))
    (hcov : ∀ P : place_type_measure_minkowski_constructions k K, valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second (s (σ.base 0))) (ratio_first_third (s (σ.base 0))) (G (σ.base 0)) P ∨
      valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second (s (σ.base 1))) (ratio_first_third (s (σ.base 1))) (G (σ.base 1)) P)
    (h_valuation_prop_2 : ∀ P : place_type_measure_minkowski_constructions k K, P.valuation_log_val (s σ.base_point_of_sigma 0) + (((4 : ℕ) : ℤ) • finsupp_valuation k x₀) P ≤ 1) :
    σ.extended_polynomial_valuation_conditions ξ υ G N ∧ (∀ c, σ.eval_at_gamma ξ υ G N c = ratio_first_second (s c)) ∧ ∀ c, σ.eval2_at_gamma ξ υ G N c = ratio_first_third (s c) := by
  have hsep : dual_separation_condition k ξ := hξ ▸ (hs σ.base_point_of_sigma).coordinate_field_transcendental_separable
  have hD : dual_derivation k ξ x₀ ≠ 0 := (tangent_vector_iff_differential_nonzero hsep).1 hx₀
  have ha' : algebraMap k K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hf : algebraMap k K a * dual_derivation k ξ x₀ ^ 4 ≠ 0 := mul_ne_zero ha' (pow_ne_zero _ hD)
  have cone_witt_cond : ∀ c, σ.triple_section_aeval_ratio ξ υ G N c = fun j => s c j * (algebraMap k K a * dual_derivation k ξ x₀ ^ 4) :=
    fun c => funext fun j => by rw [hN, Algebra.smul_def]; ring
  have h_forall_k_j : ((4 : ℕ) : ℤ) • finsupp_valuation k x₀ - monomial_weight k (algebraMap k K a * dual_derivation k ξ x₀ ^ 4) =
      ((4 : ℕ) : ℤ) • finsupp_valuation k ξ := by
    rw [p_adic_val_times_p_pow_m ha' (pow_ne_zero _ hD), valuation_zero_iff_algebraic.2 ⟨a, rfl⟩, zero_add, ← zpow_natCast, valuation_pow_valuation_derivation_degree,
      additive_char_p_frobenius_coefficients_2 hsep hx₀, smul_add, add_sub_cancel_right]
  have hc : ∀ c, full_triple_polynomial_structure (((4 : ℕ) : ℤ) • finsupp_valuation k ξ) (σ.triple_section_aeval_ratio ξ υ G N c) (G c) ∧
      ratio_first_second (σ.triple_section_aeval_ratio ξ υ G N c) = ratio_first_second (s c) ∧ ratio_first_third (σ.triple_section_aeval_ratio ξ υ G N c) = ratio_first_third (s c) := by
    intro c
    rw [cone_witt_cond c, ← h_forall_k_j]
    exact (hs c).le_mul_right_mono hf
  have hcx : ∀ c, σ.eval_at_gamma ξ υ G N c = ratio_first_second (s c) := fun c => (hc c).2.1
  have h_smul_eq_3 : ∀ c, σ.eval2_at_gamma ξ υ G N c = ratio_first_third (s c) := fun c => (hc c).2.2
  have total_coeff_degree : ∀ c, (G c).natDegree = σ.degree_param_map_ring_hom_group := fun c => by
    have e := (hc c).1.nat_degree_equals_A_degree
    rw [map_zsmul, (minimal_polynomial_degree_and_separability hsep).1, hg, smul_eq_mul] at e
    simp only [degree_param_map_ring_hom_group]
    push_cast at e
    omega
  have h_product_bound_8 : ∀ P : place_type_measure_minkowski_constructions k K, -1 ≤ P.valuation_log_val ξ := fun P => by
    have e := congrArg (· P) (hs σ.base_point_of_sigma).divisor_identity
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.add_apply,
      valuation_of_element, ← hξ] at e
    have := h_valuation_prop_2 P
    omega
  refine ⟨⟨hg, total_coeff_degree, fun c => (hc c).1, (hcx _).trans hξ.symm, (h_smul_eq_3 _).trans ratio_eq_first_third.symm, hmem, fun P => ?_, h_product_bound_8⟩,
    hcx, h_smul_eq_3⟩
  simpa only [is_special_point_at_galois_element, hcx, h_smul_eq_3] using hcov P

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem extended_polynomial_valuation_conditions.implies_map_ring_hom_group_3 (h : σ.extended_polynomial_valuation_conditions ξ υ G N) : transcendental_pair_structure ξ υ (G σ.base_point_of_sigma) :=
  h.core_evaluation_step.consequences_map_ring_hom_group.1

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem extended_polynomial_valuation_conditions.implies_integrality (h : σ.extended_polynomial_valuation_conditions ξ υ G N) : dual_separation_condition k ξ :=
  h.core_evaluation_step.consequences_map_ring_hom_group.2.1

theorem extended_polynomial_valuation_conditions.divisor_identity (h : σ.extended_polynomial_valuation_conditions ξ υ G N) (c : σ.Γ) :
    (monomial_weight k (σ.eval_at_gamma ξ υ G N c))⁻ = monomial_weight k (σ.triple_section_aeval_ratio ξ υ G N c 0) + ((4 : ℕ) : ℤ) • finsupp_valuation k ξ :=
  (h.adjoin_subalgebra c).totriple_valuation_structure.divisor_identity

theorem extended_polynomial_valuation_conditions.coprimality_equivalence (h : σ.extended_polynomial_valuation_conditions ξ υ G N) (c : σ.Γ) (P : place_type_measure_minkowski_constructions k K) :
    σ.is_special_point_at_galois_element ξ υ G N c P ↔ valuation_exponential_condition (((4 * σ.degree_param_map_ring_hom_group : ℕ) : ℤ) • finsupp_valuation k ξ)
      (σ.specialized_aeval_ratio ξ υ G (4 * σ.degree_param_map_ring_hom_group) (N (σ.s c 0) * σ.aux_poly G N c)) P := by
  have e : ((4 * σ.degree_param_map_ring_hom_group : ℕ) : ℤ) • finsupp_valuation k ξ = ((G c).natDegree : ℤ) • (((4 : ℕ) : ℤ) • finsupp_valuation k ξ) := by
    rw [h.natDegree_eq c, smul_smul]
    congr 1
    push_cast
    ring
  rw [h.core_evaluation_step.eval_degree_four_identity c, e, (h.adjoin_subalgebra c).valuation_condition_equivalence_linear_recurrence_and_polynomial_bounds]

theorem Core.core_implies_map_ring_hom_group {x : σ.constraint_type_map_ring_hom_group → k} (h : Core x) (hA : σ.extended_polynomial_valuation_conditions ξ υ (eqn_poly x) (num_poly_base x)) :
    evaluation_consistency_structure x ξ υ :=
  { hA with value := h.core_indexing_identity hA.core_evaluation_step }

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem evaluation_consistency_structure.aeval_derivative_power_identity {x : σ.constraint_type_map_ring_hom_group → k} (h : evaluation_consistency_structure x ξ υ) (c : σ.Γ) (t : σ.poly_degree_bound_structure) :
    σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) t *
        aevalAeval (σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c) (σ.eval2_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c)
          (derivative (eqn_poly x c)) ^ (σ.wt t * σ.degree_param_map_ring_hom_group) =
      aevalAeval (σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c) (σ.eval2_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c)
        (num_poly x c t) * dual_derivation k ξ (σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c) ^ σ.wt t := by
  have hG : aevalAeval (σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c) (σ.eval2_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c)
      (derivative (eqn_poly x c)) ≠ 0 :=
    (h.adjoin_subalgebra c).half_module.minimal_poly_derivative_nonzero_iff.2 (h.adjoin_subalgebra c).coordinate_field_transcendental_separable
  rw [h.value c t, evaluate_polynomial_at_point, aeval_ratio_derivative_power, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero _ hG)]

end hyperbolic_graph_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
