module
public import Proofs.place_bound_derivative_core
public import Proofs.minimal_poly_frobenius_degree

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendental_extension_class_valuation_derivation_degree k K] {σ : hyperbolic_graph_data} {ξ υ : K}
  {x : σ.constraint_type_map_ring_hom_group → k}

private theorem inverse_height_upper_bound {A : derivation_structure_standard_etale_charts k K} {s : Fin 3 → K} (h0 : s 0 ∈ bounded_element_submodule A) (h1 : s 1 ∈ bounded_element_submodule A)
    (hs0 : s 0 ≠ 0) (hx : ratio_first_second s ≠ 0) : (monomial_weight k (ratio_first_second s))⁻ ≤ monomial_weight k (s 0) + A := by
  have hmul : ratio_first_second s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  rw [Finsupp.le_def]
  intro P
  have a := (mem_bounded_iff_valuation_lower_bound hs0).1 h0 P
  have b := (mem_bounded_iff_valuation_lower_bound hs1).1 h1 P
  have c := P.valuation_mul_brunn_minkowski_lattice hx hs0
  rw [hmul] at c
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    valuation_of_element, Finsupp.coe_zero, Pi.zero_apply]
  omega

private theorem height_equality_disjunction {A : derivation_structure_standard_etale_charts k K} {s : Fin 3 → K} (hs0 : s 0 ≠ 0) (hx : ratio_first_second s ≠ 0)
    (he : (monomial_weight k (ratio_first_second s))⁻ = monomial_weight k (s 0) + A) (P : place_type_measure_minkowski_constructions k K) : valuation_exponential_condition A (s 0) P ∨ valuation_exponential_condition A (s 1) P := by
  have hmul : ratio_first_second s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  have c := P.valuation_mul_brunn_minkowski_lattice hx hs0
  rw [hmul] at c
  have e := DFunLike.congr_fun he P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    valuation_of_element, Finsupp.coe_zero, Pi.zero_apply] at e
  unfold valuation_exponential_condition
  rw [P.v_as_polynomial_in_V hs0, P.v_as_polynomial_in_V hs1, WithZero.exp_inj, WithZero.exp_inj]
  omega

namespace hyperbolic_graph_data

private theorem Core.core_membership_in_module (h : Core x) (hc : σ.good_polynomial_conditions_map_ring_hom_group ξ υ (eqn_poly x) (num_poly_base x))
    (c : σ.Γ) (j : Fin 3) :
    σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c j ∈ bounded_element_submodule (((4 : ℕ) : ℤ) • finsupp_valuation k ξ) := by
  have hm := h.core_membership_in_target_set hc (σ.s c j)
  simp only [section_aeval_ratio, σ.weight_eq_four] at hm
  exact hm

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem Core.core_polynomial_identity (h : Core x) (hc : σ.good_polynomial_conditions_map_ring_hom_group ξ υ (eqn_poly x) (num_poly_base x)) :
    σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.base 1) 0 ^ 19 =
      σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.inf 0) *
          σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0 ^ 9 +
        σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.inf 1) *
          σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0 ^ 8 := by
  obtain ⟨intertwining_structured_decomposition_partition_3, -, hy⟩ := hc.consequences_map_ring_hom_group
  have hinf := h.inf
  simp only [inf_condition] at hinf
  obtain ⟨q, hq⟩ := hinf
  have he := congrArg (aevalAeval ξ υ) hq
  rw [map_mul, intertwining_structured_decomposition_partition_3.aeval_eq_zero, zero_mul, map_sub, sub_eq_zero] at he
  simp only [map_add, map_mul, map_pow, pow_mul'] at he
  simp only [triple_section_aeval_ratio, section_aeval_ratio, specialized_aeval_ratio, aeval_ratio_derivative_power, σ.wt_inf_eq, pow_mul']
  have hz := pow_ne_zero σ.degree_param_map_ring_hom_group hy
  generalize aevalAeval ξ υ (derivative (eqn_poly x σ.base_point_of_sigma)) ^ σ.degree_param_map_ring_hom_group = z at hz he ⊢
  field_simp
  linear_combination he

private theorem Core.core_valuation_bounds (h : Core x) (hc : σ.good_polynomial_conditions_map_ring_hom_group ξ υ (eqn_poly x) (num_poly_base x))
    (P : place_type_measure_minkowski_constructions k K) :
    0 ≤ P.valuation_log_val (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0) + 4 * finsupp_valuation k ξ P ∧
      -(P.valuation_log_val (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0) + 4 * finsupp_valuation k ξ P) ≤ P.valuation_log_val ξ ∧
      (1 ≤ P.valuation_log_val (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0) + 4 * finsupp_valuation k ξ P →
        P.valuation_log_val ξ = -1 ∧ P.valuation_log_val (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0) + 4 * finsupp_valuation k ξ P = 1) := by
  obtain ⟨intertwining_structured_decomposition_partition_3, hsep, -⟩ := hc.consequences_map_ring_hom_group
  have hξ : ξ ≠ 0 := intertwining_structured_decomposition_partition_3.transcendental.ne_zero
  have hs0 := hc.ne_zero σ.base_point_of_sigma
  have hmul : ξ * σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0 =
      σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 1 := by
    calc ξ * σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0 =
        σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma *
          σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0 := by rw [hc.eval_at_gamma_eq]
      _ = _ := div_mul_cancel₀ _ hs0
  have hs1 : σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 1 ≠ 0 := hmul ▸ mul_ne_zero hξ hs0
  have a := (mem_bounded_iff_valuation_lower_bound hs0).1 (h.core_membership_in_module hc σ.base_point_of_sigma 0) P
  have b := (mem_bounded_iff_valuation_lower_bound hs1).1 (h.core_membership_in_module hc σ.base_point_of_sigma 1) P
  have c := P.valuation_mul_brunn_minkowski_lattice hξ hs0
  rw [hmul] at c
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at a b
  refine ⟨by omega, by omega, fun ho => ?_⟩
  have hnot : ¬σ.is_special_point_at_galois_element ξ υ (eqn_poly x) (num_poly_base x) (σ.base 0) P := fun hg => by
    have he := h.core_scalar_multiple_property hc hg
    unfold valuation_exponential_condition at he
    rw [P.v_as_polynomial_in_V hs0, WithZero.exp_inj] at he
    simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he
    omega
  have he1 := h.core_scalar_multiple_property hc ((h.core_base_element_place_disjunction hc P).resolve_left hnot)
  unfold valuation_exponential_condition at he1
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he1
  have implies_hecke_eigenvec_and_sl2_triple_3 := (mem_bounded_iff_valuation_bound.1 (h.core_membership_in_target_set hc (σ.inf 0))) P
  have hga := (mem_bounded_iff_valuation_bound.1 (h.core_membership_in_target_set hc (σ.inf 1))) P
  simp only [σ.wt_inf_eq, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at implies_hecke_eigenvec_and_sl2_triple_3 hga
  have boolean_component_weight := P.1.map_add (σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.inf 0) *
      σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0 ^ 9)
    (σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (σ.inf 1) *
      σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0 ^ 8)
  rw [← h.core_polynomial_identity hc, map_pow, map_mul, map_mul, map_pow, map_pow, he1, P.v_as_polynomial_in_V hs0] at boolean_component_weight
  have hv' := boolean_component_weight.trans (max_le_max (mul_le_mul_left implies_hecke_eigenvec_and_sl2_triple_3 _) (mul_le_mul_left hga _))
  rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_add,
    le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp] at hv'
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hv'
  have hW : finsupp_valuation k ξ P = P.valuation_log_val (dual_derivation k P.u ξ) := eq_char_p_frobenius_coefficients hsep P
  have degree_bound_eq_2 : ¬P.1 ξ ≤ 1 := fun hreg => by
    have := (P.valuation_le_one_implies_int_val_nonneg _).2 (residue_valuation_le_one P hreg)
    omega
  have h_extra_58 : ¬0 ≤ P.valuation_log_val ξ := fun h0 => degree_bound_eq_2 ((P.valuation_le_one_implies_int_val_nonneg ξ).1 h0)
  have moller_character_formula : dual_derivation k P.u ξ ≠ 0 := fun h0 => by
    rw [h0] at hW
    simp only [place_type_measure_minkowski_constructions.valuation_log_val, map_zero, WithZero.log_zero, neg_zero] at hW
    omega
  have hd := valuation_shift_bound_char_p_frobenius_coefficients P hξ
  rw [P.v_as_polynomial_in_V moller_character_formula, WithZero.exp_le_exp] at hd
  omega

theorem Core.core_height_equality (h : Core x) (hc : σ.good_polynomial_conditions_map_ring_hom_group ξ υ (eqn_poly x) (num_poly_base x)) :
    (∀ P : place_type_measure_minkowski_constructions k K, -1 ≤ P.valuation_log_val ξ) ∧
      (monomial_weight k ξ)⁻ = monomial_weight k (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0) +
        ((4 : ℕ) : ℤ) • finsupp_valuation k ξ := by
  refine ⟨fun P => ?_, Finsupp.ext fun P => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h.core_valuation_bounds hc P
    by_cases ho : 1 ≤ P.valuation_log_val (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0) + 4 * finsupp_valuation k ξ P
    · exact (h2 ho).1.ge
    · omega
  · obtain ⟨h0, h1, h2⟩ := h.core_valuation_bounds hc P
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
      valuation_of_element, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    by_cases ho : 1 ≤ P.valuation_log_val (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) σ.base_point_of_sigma 0) + 4 * finsupp_valuation k ξ P
    · obtain ⟨h3, h4⟩ := h2 ho
      omega
    · omega

theorem Core.core_implies_main_property_map_ring_hom_group (h : Core x) (hk : char_not_divides_up_to_c k σ.degree_param_map_ring_hom_group) (hc : transcendental_pair_structure ξ υ (eqn_poly_base x)) :
    evaluation_consistency_structure x ξ υ := by
  have hp := h.core_evaluation_step hk hc
  obtain ⟨-, hsep, -⟩ := hp.consequences_map_ring_hom_group
  have total_coeff_degree : ∀ c, (monomial_weight k (σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c))⁻.degree = σ.degree_param_map_ring_hom_group := fun c => by
    rw [transcendental_negative_degree (hp.half_module c).transcendental, ← (hp.half_module c).natDegree_eq, hp.natDegree_eq c]
  have hdx := (minimal_polynomial_degree_and_separability hsep).1
  have hg := σ.two_le
  have gen_bound : genus_2 k K = σ.g := by
    have h1 := total_coeff_degree σ.base_point_of_sigma
    rw [hp.eval_at_gamma_eq, (h.core_height_equality hp).2, map_add, valuation_degree_zero, map_zsmul, hdx, degree_param_map_ring_hom_group] at h1
    simp only [Nat.cast_ofNat, smul_eq_mul] at h1
    omega
  have h_generic : ∀ c P, valuation_exponential_condition (((4 : ℕ) : ℤ) • finsupp_valuation k ξ) (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 0) P ∨
      valuation_exponential_condition (((4 : ℕ) : ℤ) • finsupp_valuation k ξ) (σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c 1) P := fun c =>
    height_equality_disjunction (hp.ne_zero c) (hp.half_module c).transcendental.ne_zero <|
      divisor_eq_of_degree_le (inverse_height_upper_bound (h.core_membership_in_module hp c 0) (h.core_membership_in_module hp c 1) (hp.ne_zero c)
        (hp.half_module c).transcendental.ne_zero) <| by
        have h1 := total_coeff_degree c
        simp only [eval_at_gamma] at h1
        rw [h1, map_add, valuation_degree_zero, map_zsmul, hdx, gen_bound, degree_param_map_ring_hom_group]
        simp only [Nat.cast_ofNat, smul_eq_mul]
        omega
  exact
    { different_exponent_formula := gen_bound
      natDegree_eq := hp.natDegree_eq
      adjoin_subalgebra := fun c =>
        { mem := h.core_membership_in_module hp c
          free := h_generic c
          transcendental := (hp.half_module c).transcendental
          adjoin_conjugate_ranges_is_top := (hp.half_module c).adjoin_conjugate_ranges_is_top
          half_module := hp.half_module c
          poly_degree_le_2 := by rw [hp.natDegree_eq c]; exact hp.poly_degree_le_2 c
          coordinate_field_transcendental_separable := hp.coordinate_field_transcendental_separable c }
      eval_at_gamma_eq := hp.eval_at_gamma_eq
      eval2_at_gamma_eq := hp.eval2_at_gamma_eq
      mem := h.core_membership_in_target_set hp
      cover := h.core_base_element_place_disjunction hp
      valuation_extension_implies_opaque_prop := (h.core_height_equality hp).1
      value := h.core_indexing_identity hp }

theorem evaluation_consistency_structure.low_implies_linear_equiv (h : evaluation_consistency_structure x ξ υ) {α : Type} [Fintype α] [DecidableEq α] {d w : ℕ} {f : α → σ.poly_degree_bound_structure}
    {L : α → bounded_degree_index d → k} (hL : modular_pairing_condition x f L) (hw : 2 ≤ w) (hf : ∀ a, σ.wt (f a) = w)
    (hcard : Fintype.card α = (2 * w - 1) * (σ.g - 1)) :
    (LinearIndependent k fun a => σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (f a)) ∧
      Submodule.span k (Set.range fun a => σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (f a)) = def_zsmul_submodule k ξ w := by
  obtain ⟨intertwining_structured_decomposition_partition_3, hsep, -⟩ := h.toextended_polynomial_valuation_conditions.core_evaluation_step.consequences_map_ring_hom_group
  have cone_witt_cond : ∀ a, σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (f a) =
      aeval_ratio_derivative_power ξ υ (eqn_poly_base x) σ.degree_param_map_ring_hom_group w (num_poly_base x (f a)) := fun a => by
    simp only [section_aeval_ratio, specialized_aeval_ratio, hf a]
  have hli : LinearIndependent k fun a => σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (f a) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    simp only [cone_witt_cond] at ht
    rw [← eval_linear_combination_linear_recurrence_and_polynomial_bounds] at ht
    have h0 : aeval_ratio_derivative_power ξ υ (eqn_poly_base x) σ.degree_param_map_ring_hom_group w (∑ a, t a • num_poly_base x (f a)) =
        aeval_ratio_derivative_power ξ υ (eqn_poly_base x) σ.degree_param_map_ring_hom_group w 0 := by
      rw [ht]
      simp [aeval_ratio_derivative_power]
    rw [intertwining_structured_decomposition_partition_3.eval_eq_iff_divisibility hsep, sub_zero] at h0
    exact congrFun (dual_basis_condition_linear_recurrence_and_polynomial_bounds.interpolation_mod_monic_unique (poly_c_is_monic x _) hL h0)
  refine ⟨hli, ?_⟩
  have hle : Submodule.span k (Set.range fun a => σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) (f a)) ≤
      def_zsmul_submodule k ξ w := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
    have hm := h.mem (f a)
    rw [hf a] at hm
    exact hm
  have hg := σ.two_le
  have hrank := module_finrank_formula hsep hw (h.different_exponent_formula ▸ hg)
  rw [h.different_exponent_formula] at hrank
  have hfin : Module.finrank k (def_zsmul_submodule k ξ w) = Fintype.card α := by
    have card_eq_formula : ((Fintype.card α : ℕ) : ℤ) = (2 * (w : ℤ) - 1) * ((σ.g : ℤ) - 1) := by
      rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    exact_mod_cast hrank.trans card_eq_formula.symm
  have : FiniteDimensional k (def_zsmul_submodule k ξ w) :=
    Module.finite_of_finrank_pos (by rw [hfin, hcard]; exact Nat.mul_pos (by omega) (by omega))
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, hfin])

end hyperbolic_graph_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
