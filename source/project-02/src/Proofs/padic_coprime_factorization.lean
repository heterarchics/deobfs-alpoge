module
public import Proofs.trace_poly_representation
public import Proofs.ideal_membership_factorization
import all Proofs.ideal_membership_factorization

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two bounded_height_framework.V.algebraic_independence_bounding
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {ψ φ A : Type} [CommRing A] {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ A} {c : extended_structure_with_pivot s ψ φ}
  {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ}
include hG

theorem full_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.p_adic_coprime_existence (h : t.validity_conditions_ring_homomorphism_compatibility c) (hT : combined_properties_bundle_structure) (hs : s.model_bounded (G^[i] b))
    (total_coeff_degree : t.model_bounded (trivial_size_measure A) (G^[i] b)) :
    ∃ k ≤ G^[i + 15] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j j' : fiber_index_type s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∀ C : ∀ x : witt_vector_ring_hom p A, core_data_structure t.base x,
        lift_to_power_ring p (t.small c f) ^ p *
          lift_to_power_ring p (t.classes.scale f (.inl j) ^ m * t.classes.scale f (.inl j')) *
          (fun x => (C x).core_family_coeff j j' m) ∈ witt_filter_submodule p (t.curry_at_pair c (.inr f)) (k * p) := by
  classical
  obtain ⟨D, h_obtain_mid, hD⟩ := table_data.validity_conditions_ring_homomorphism_compatibility.trace_polynomial_representation_linear_recurrence_and_polynomial_bounds hG h.base h.classes total_coeff_degree.classes
  have hr : Fintype.card (Fin s.β.r) ≤ G^[i] b := by rw [Fintype.card_fin]; exact hs.branch.values
  have hpd : s.σ.degree_param_map_ring_hom_group * s.β.d ≤ G^[i + 4] b :=
    hG.entropy_subadditive (hs.model.degree_param_bound hG) (hG.up hs.branch.degree (by omega))
  have hsq : 20 * Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 4] b := by
    have h2 : Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 3] b := by rw [sq]; exact hG.up (hG.entropy_subadditive hr hr) (by omega)
    exact hG.entropy_subadditive (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) h2
  have h_iterate_bound_35 : 4 * D ≤ G^[i + 6] b := hG.entropy_subadditive (hG.iterate_bound_1000 (i := i + 3) (by norm_num)) h_obtain_mid
  have hk : s.σ.degree_param_map_ring_hom_group * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1 ≤ G^[i + 15] b := by
    have e1 := hG.c_plus_8_le_C hpd hsq
    have e2 := hG.c_plus_8_le_C e1 (hG.iterate_bound_1000 (i := i + 3) (by norm_num : 3 ≤ 1000))
    have eval_one_neg_three_sum_twelve := hG.c_plus_8_le_C e2 (hG.up h_iterate_bound_35 (by omega))
    exact hG.up (hG.iterate_succ_strict_growth eval_one_neg_three_sum_twelve) (by omega)
  refine ⟨s.σ.degree_param_map_ring_hom_group * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1, hk,
    fun p _ hkp f j₁ j₂ m hm C => ?_⟩
  have hp : s.σ.degree_param_map_ring_hom_group * s.β.d < p := by omega
  have h_j_lower_bound : 4 ≤ j₁.1.1 := (Finset.mem_Icc.1 j₁.1.2).1
  have hmp : m ≤ p + 1 := by nlinarith
  have aeval_homogeneous_scaling_span_integrality_transcendence : t.small c f ∈ t.curry_at_pair c (.inr f) := Set.mem_insert _ _
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : t.classes.curry_at_pair c.tocovering_data_linear_recurrence_and_polynomial_bounds t.base f ⊆ t.curry_at_pair c (.inr f) := fun z hz =>
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl hz)))
  choose res hres last_component_3 using fun x => trace_residue_decomposition (k := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (core_data_structure.witt_extension_transcendental_separable (C x) h.base)
  set sc : witt_vector_ring_hom p A → extended_fiber_index s.σ.g → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun x => (t.classes.pair_data_map x.reduce_element).scale f
  have hinj : ∀ x : witt_vector_ring_hom p A, Function.Injective fun l => (x (t.base.gen_element_of_index_schanuel_main_existence l)).coeff 0 := fun x =>
    ((h.base.map x.reduce_element).core_branch_property (C x).def_X).injective
  have h_ratio_in_oval : ∀ q ∈ c.pivot_target_set f,
      (fun x : witt_vector_ring_hom p A => tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple (fun l => (x (t.base.gen_element_of_index_schanuel_main_existence l)).coeff 0) q) ∈
        (def_p_adic_filter p (t.curry_at_pair c (.inr f))).level 1 := by
    intro q hq
    have he : (fun x : witt_vector_ring_hom p A => tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple (fun l => (x (t.base.gen_element_of_index_schanuel_main_existence l)).coeff 0) q) =
        lift_to_power_ring p (t.base.ratio_def q) := by
      funext x
      have e := coefficient_data.b_eq_at_q (h.base.map x.reduce_element).branch (c.ne_of_mem f q hq)
      rw [coefficient_data.map_compatible_with_ring_homomorphism_compatibility_5] at e
      exact e.symm
    rw [he]
    exact generator_mem_filtration_one (Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))))
  have select_local_pick_structure : lift_to_power_ring p (t.small c f) ^ p ∈ (def_p_adic_filter p (t.curry_at_pair c (.inr f))).level p := by
    have house_pow_le_pow_house := pow_mem_filtration (generator_mem_filtration_one (p := p) aeval_homogeneous_scaling_span_integrality_transcendence) p
    rw [mul_one] at house_pow_le_pow_house
    exact house_pow_le_pow_house
  have eventually_near_zero_2 : ∀ (T : Finset (Fin s.β.r)) (i' j' : Fin s.β.r), tree_data_witt_verschiebung_filtration_2.reduction_problem_data (c.pivot_target_set f) T i' j' →
      ∃ G ∈ tree_data_witt_verschiebung_filtration_2.filtered_polynomial_submodule (def_p_adic_filter p (t.curry_at_pair c (.inr f))) (D * (m + 2)), ∀ x : witt_vector_ring_hom p A,
        (C x).trace_coefficient_map (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
            algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯
              ((x (t.base.gen_element_of_index_schanuel_main_existence j')).coeff 0 - (x (t.base.gen_element_of_index_schanuel_main_existence i')).coeff 0) ^ (p + 1) *
            aeval ((AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C x).adjoin_simple_generator -
                algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯ ((x (t.base.gen_element_of_index_schanuel_main_existence i')).coeff 0)) /
                algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯
                  ((x (t.base.gen_element_of_index_schanuel_main_existence j')).coeff 0 - (x (t.base.gen_element_of_index_schanuel_main_existence i')).coeff 0))
              (tree_data_witt_verschiebung_filtration_2.eval_to_away (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple fun l => (x (t.base.gen_element_of_index_schanuel_main_existence l)).coeff 0) T i' j') ^ (p + 1) =
          aeval ((AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C x).adjoin_simple_generator -
                algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯ ((x (t.base.gen_element_of_index_schanuel_main_existence i')).coeff 0)) /
                algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯
                  ((x (t.base.gen_element_of_index_schanuel_main_existence j')).coeff 0 - (x (t.base.gen_element_of_index_schanuel_main_existence i')).coeff 0))
            (G.map (Pi.evalRingHom (fun _ => probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x)) := by
    intro T i' j' hc
    let v : derivative_condition (Fin s.β.r) := ⟨(T, i', j'), hc.1, hc.2.1, hc.2.2.1⟩
    obtain ⟨Q, hQ, h_comap_eq_6⟩ := hD p f (.inr v) (c.inr_mem_lines f v hc) (Pi.single (.inl j₁) m + Pi.single (.inl j₂) 1)
    rw [sum_single_eq_self] at hQ
    refine ⟨Q, ideal_membership_monotone nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hQ, fun x => ?_⟩
    have hQx := h_comap_eq_6 x (C x).def_X
    rw [single_product_identity] at hQx
    exact (C x).trace_aeval_identity h.base (sc x) hm v hQx rfl rfl
  have key := hT.monotone_group_prop p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s.β.r) (witt_vector_ring_hom p A) (def_p_adic_filter p (t.curry_at_pair c (.inr f)))
    (fun l x => x (t.base.gen_element_of_index_schanuel_main_existence l)) (fun x => (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯)
    (fun x => AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C x).adjoin_simple_generator)
    (fun x => (C x).trace_coefficient_map (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m) res
    (lift_to_power_ring p (t.small c f) ^ p) (c.pivot_target_set f) (D * (m + 2)) hinj hres h_ratio_in_oval select_local_pick_structure
    (fun i' j' hij => h.polynomial_in_ideal_degree_bound hT p f hij) eventually_near_zero_2 Finset.univ c.root (c.chain_from_atTop_convergence f)
  have heq : lift_to_power_ring p (t.small c f) ^ p *
      lift_to_power_ring p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) *
        (fun x => (C x).core_family_coeff j₁ j₂ m) = fun x => (lift_to_power_ring p (t.small c f) ^ p) x *
          ∑ l ∈ Finset.univ, res x ((x (t.base.gen_element_of_index_schanuel_main_existence l)).coeff 0)
            ((C x).trace_coefficient_map (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
              aeval (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C x).adjoin_simple_generator)
                (tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p (x (t.base.gen_element_of_index_schanuel_main_existence l)) - tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p (x (t.base.gen_element_of_index_schanuel_main_existence c.root)))) := by
    funext x
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc]
    congr 1
    have hu : lift_to_power_ring p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) x =
        sc x (.inl j₁) ^ m * sc x (.inl j₂) := by
      change x.reduce_element _ = _
      rw [map_mul, map_pow]
      rfl
    rw [hu]
    exact (C x).product_expansion_via_trace h.base hp (last_component_3 x) _ hm c.root
  rw [heq]
  refine monotone_in_subset_and_degree subset_rfl ?_ key
  have h1 : D * (m + 2) ≤ 4 * D * p := by
    have exponential_inverse_for_level_two : m + 2 ≤ 4 * p := by omega
    calc D * (m + 2) ≤ D * (4 * p) := Nat.mul_le_mul_left D exponential_inverse_for_level_two
      _ = 4 * D * p := by ring
  have h2 : (20 * Fintype.card (Fin s.β.r) ^ 2 + 3) * p + 4 * D * p ≤
      (s.σ.degree_param_map_ring_hom_group * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1) * p := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right p (by omega)
  omega

theorem full_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.p_adic_factorization_existence (h : t.validity_conditions_ring_homomorphism_compatibility c) (hT : combined_properties_bundle_structure) (hs : s.model_bounded (G^[i] b))
    (hc : c.model_bounded (G^[i] b)) (total_coeff_degree : t.model_bounded (trivial_size_measure A) (G^[i] b)) :
    ∃ k ≤ G^[i + 20] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j : fiber_index_type s.σ.g) (m : ℕ),
      4 * (8 * s.σ.g - 8) < j.1.1 → 4 * (8 * s.σ.g - 8) * m + j.1.1 = p + 1 →
      ∀ C : ∀ x : witt_vector_ring_hom p A, core_data_structure t.base x, ∃ r ∈ witt_filter_submodule p (t.curry_at_pair c (.inr f)) (k * p),
        (fun x => (C x).core_family_coeff c.pivot_to_indexed_pair j m) = lift_to_power_ring p (t.summand_weight c (.inr f)) ^ p * r := by
  classical
  obtain ⟨k₀, h_k0_bound, hk₀⟩ := h.p_adic_coprime_existence hG hT hs total_coeff_degree
  have iterate_lower_bound_2 : 16 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
    hG.entropy_subadditive (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) (eight_g_minus_eight_bound hG hs.model.genus_2)
  have hk : k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3 ≤ G^[i + 20] b := by
    have e1 := hG.c_plus_8_le_C h_k0_bound (hG.up iterate_lower_bound_2 (by omega))
    have e2 := hG.c_plus_8_le_C e1 (hG.up hc.graded_unit_scaling_alg_hom (by omega))
    exact hG.up (hG.c_plus_8_le_C e2 (hG.iterate_bound_1000 (i := i + 15) (by norm_num : 3 ≤ 1000))) (by omega)
  refine ⟨k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3, hk, fun p _ hkp f j m hj hm C => ?_⟩
  have h_degree_bound_2 : j.1.1 ≤ 8 * (8 * s.σ.g - 8) + 2 := (Finset.mem_Icc.1 j.1.2).2
  have hS := hk₀ p (by omega) f c.pivot_to_indexed_pair j m hm C
  rw [h.diagonal_base_case f, h.fiber_index_bound f j hj] at hS
  set N := (8 * s.σ.g - 8) * m with hN
  have hm' : 4 * N + j.1.1 = p + 1 := by rw [hN, ← mul_assoc]; exact hm
  set e := c.ε f
  set r' := 8 * N - c.A - p
  have hsum : 8 * N = p + r' + c.A := by omega
  have h_inv_ge_one : t.base.computable_inv_computable_function_closure_2 ^ e ∈ t.curry_at_pair c (.inr f) :=
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _))))
  refine ⟨lift_to_power_ring p (t.base.computable_inv_computable_function_closure_2 ^ e) ^ r' * (lift_to_power_ring p (t.small c f) ^ p *
    lift_to_power_ring p ((t.base.q ^ (8 * (8 * s.σ.g - 8) * e)) ^ m * t.base.computable_inv_computable_function_closure_2 ^ (c.A * e)) *
      fun x => (C x).core_family_coeff c.pivot_to_indexed_pair j m), ?_, ?_⟩
  · have h1 := mul_mem_filtration (pow_mem_filtration (generator_mem_filtration_one (p := p) h_inv_ge_one) r') hS
    refine monotone_in_subset_and_degree subset_rfl ?_ h1
    have h_cubic_identity : r' ≤ 3 * p := by omega
    nlinarith
  · have hu : lift_to_power_ring p (t.small c f) * lift_to_power_ring p (t.complement_value c f) = 1 := by
      rw [← map_mul, h.small_times_large_eq_one, map_one]
    have hq : lift_to_power_ring p t.base.q * lift_to_power_ring p t.base.computable_inv_computable_function_closure_2 = 1 := by
      rw [← map_mul, h.base.q_mul_inv_eq_one, map_one]
    have exp_nilpotent_intertiner : 8 * (8 * s.σ.g - 8) * e * m = e * (p + r' + c.A) := by rw [← hsum, hN]; ring
    simp only [full_data_linear_recurrence_and_polynomial_bounds.summand_weight, map_mul, map_pow, ← pow_mul, exp_nilpotent_intertiner]
    calc (fun x => (C x).core_family_coeff c.pivot_to_indexed_pair j m) =
        (lift_to_power_ring p (t.small c f) * lift_to_power_ring p (t.complement_value c f)) ^ p *
          (lift_to_power_ring p t.base.q * lift_to_power_ring p t.base.computable_inv_computable_function_closure_2) ^ (e * (p + r' + c.A)) *
            fun x => (C x).core_family_coeff c.pivot_to_indexed_pair j m := by rw [hu, hq, one_pow, one_pow, one_mul, one_mul]
      _ = _ := by ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
