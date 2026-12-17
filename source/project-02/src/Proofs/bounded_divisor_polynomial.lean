module
public import Proofs.poly_resultant_factorization
public import Proofs.trivial_size_measure
public import Proofs.iterate_bound_computability
public import Proofs.bounded_model_cocycle
public import Proofs.bilinear_inverse_existence

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ} {Ω : Type}

section Degrees

variable {R : Type} [CommRing R] (hG : good_function_structure_probabilistic_independence_bounds G) (hb : s.model_bounded (G^[0] b)) (t : coefficient_data s R)
include hG hb

private theorem size_bound_for_t_c (c : s.σ.Γ) : (trivial_size_measure R).half_module.size (t.eqn_poly c) ≤ G^[8] b :=
  (trivial_size_measure R).product_over_coefficients_size_bound hG (hb.model.degree_param_bound hG) fun _ => trivial_size_le_n _

private theorem size_bound_for_t_eta (η : s.extended_vertex_type) : (trivial_size_measure R).product_ball.size (t.branch_polynomial_map η) ≤ G^[1] b :=
  (trivial_poly_size_eq_natDegree _).trans_le ((t.branch_satisfies_condition η).2.trans (hb.s_eta_bound hG η))

private theorem size_bound_derivative_power_t_c (c : s.σ.Γ) :
    (trivial_size_measure R).half_module.size (derivative (t.eqn_poly c) ^ s.σ.degree_param_map_ring_hom_group) ≤ G^[13] b :=
  (trivial_size_measure R).half_module.two_pow_q_le_C hG ((trivial_size_measure R).product_ball.derivative_size_bound hG (size_bound_for_t_c hG hb t c))
    (hG.up (hb.model.degree_param_bound hG) (by norm_num))

private theorem size_bound_eta (η : s.extended_vertex_type) : (trivial_size_measure R).half_module.size (t.auxiliary_polynomial_pair η) ≤ G^[13] b := by
  rcases η with c | v
  · exact size_bound_derivative_power_t_c hG hb t c
  · have hc : (trivial_size_measure R).product_ball.size (t.shifted_branch_polynomial (.inr v)) ≤ G^[3] b :=
      (trivial_size_measure R).product_ball.entropy_subadditive hG ((trivial_size_measure R).constant_poly_size_bound hG (trivial_size_le_n _))
        ((trivial_size_measure R).product_ball.height_bound_sub hG (size_bound_for_t_eta hG hb t _) ((trivial_size_measure R).constant_poly_size_bound hG (trivial_size_le_n _)))
    have frame_derivative_formula : (trivial_size_measure R).product_ball.size (pair_polynomial_construction t.ratio_def v) ≤ G^[5] b :=
      (trivial_size_measure R).determinant_size_bound hG (hG.fin_card_le_iterated_growth hb.branch.values) (fun _ => trivial_size_le_n _) v
    exact hG.up ((trivial_size_measure R).product_ball.constant_poly_size_bound hG ((trivial_size_measure R).comp_size_bound hG frame_derivative_formula (hG.up hc (by norm_num))))
      (by norm_num)

end Degrees

namespace admissible_family_structure

private theorem existence_bounded_divisor_polynomial (hG : good_function_structure_probabilistic_independence_bounds G) (hb : s.model_bounded b) (V : admissible_family_structure s d Ω)
    (t : coefficient_data s V.admissible_family_coefficient_space) (h_continuous_on_4 : ∀ c o, (t.eqn_poly c).map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o)) = (V.C o).G c)
    (hπ : ∀ o, (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi t.branch).map (V.gen_element_of_index_schanuel_main_existence o) = (V.C o).π)
    (commutator_in_r : tower_data_linear_recurrence_and_polynomial_bounds.tower_solution t.branch t.core) (η : s.extended_vertex_type) :
    ∃ (U : V.admissible_family_coefficient_space[X][Y]) (D : V.admissible_family_coefficient_space[X]), (∀ o, D.map (V.gen_element_of_index_schanuel_main_existence o) ≠ 0) ∧ t.eqn_poly (s.vertex_projection η) ∣
      U * (derivative (t.eqn_poly (s.vertex_projection η)) ^ s.σ.degree_param_map_ring_hom_group * Polynomial.C (derivative (t.branch_polynomial_map η))) -
        Polynomial.C (D.comp (t.shifted_branch_polynomial η)) ∧
      (trivial_size_measure _).half_module.size U ≤ (iterated_99_composition G)^[64] b ∧ D.natDegree ≤ (iterated_99_composition G)^[64] b := by
  have hH : good_function_structure_probabilistic_independence_bounds (iterated_99_composition G) := hG.iterate_pair_distinct 1
  have corollary_Q : s.model_bounded ((iterated_99_composition G)^[0] b) := hb
  have hρ : t.aux_diameter_fn η * t.branch_inverse_value η = 1 := by
    rcases η with c | v
    · simp [coefficient_data.aux_diameter_fn, coefficient_data.branch_inverse_value]
    · exact commutator_in_r.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.degree_param_map_ring_hom_group := lt_of_lt_of_le (by norm_num) s.σ.sigma_field_degree_at_least_eight
  have kernel_nonzero : ∀ o, aevalAeval ((V.C o).eval_at_gamma (s.vertex_projection η)) ((V.C o).eval2_at_gamma (s.vertex_projection η))
      ((derivative (t.eqn_poly (s.vertex_projection η)) ^ s.σ.degree_param_map_ring_hom_group * Polynomial.C (derivative (t.branch_polynomial_map η))).map
        (mapRingHom (V.gen_element_of_index_schanuel_main_existence o))) ≠ 0 := fun o => by
    have hP := ((V.C o).affine_open_contains_evaluation_range (s.vertex_projection η)).map_ne_zero_2.2.1
    rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, h_continuous_on_4, map_mul, map_pow, Polynomial.map_C,
      aevalAeval_C]
    refine mul_ne_zero (pow_ne_zero _ hP) ?_
    rcases η with c | v
    · simp [coefficient_data.branch_polynomial_map]
    · have branch_map_eval : (t.branch_polynomial_map (.inr v)).map (V.gen_element_of_index_schanuel_main_existence o) = (V.C o).π := hπ o
      rw [coe_mapRingHom, ← derivative_map, branch_map_eval]
      intro h0
      have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
        (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
      have hD : derivative (V.C o).π = 0 :=
        transcendental_iff.1 ((V.C o).transcendental_element_perturbed_var_map_bounds s.σ.base_point_of_sigma) _ h0
      have := derivative_eq_zero.1 hD
      have := s.β.d_pos
      omega
  have hE : (trivial_size_measure _).half_module.size
      (derivative (t.eqn_poly (s.vertex_projection η)) ^ s.σ.degree_param_map_ring_hom_group * Polynomial.C (derivative (t.branch_polynomial_map η))) ≤ (iterated_99_composition G)^[14] b :=
    (trivial_size_measure _).half_module.entropy_subadditive hH (size_bound_derivative_power_t_c hH corollary_Q t _)
      (hH.up ((trivial_size_measure _).product_ball.constant_poly_size_bound hH ((trivial_size_measure _).derivative_size_bound hH (size_bound_for_t_eta hH corollary_Q t η)))
        (by norm_num))
  obtain ⟨U, D, hU, h_clearable_product, hdvd, hD⟩ := (trivial_size_measure _).exists_divisibility_factorization hH (c := t.sequence_term η) hn (s.weight_positive_linear_recurrence_and_polynomial_bounds η)
    (t.core_satisfies_condition _) (t.branch_satisfies_condition η) hρ (hH.up (corollary_Q.model.degree_param_bound hH) (by norm_num))
    (hH.up (corollary_Q.s_eta_bound hH η) (by norm_num)) (hH.up (size_bound_for_t_c hH corollary_Q t _) (by norm_num)) hE
    (hH.up (size_bound_for_t_eta hH corollary_Q t η) (by norm_num)) (trivial_size_le_n _) (trivial_size_le_n _) (trivial_size_le_n _)
  exact ⟨U, D, fun o => hD _ _ (V.gen_element_of_index_schanuel_main_existence o) _ _ (by rw [h_continuous_on_4]; exact ((V.C o).affine_open_contains_evaluation_range _).poly_c_g_satisfies_condition) (kernel_nonzero o), hdvd,
    hU, (trivial_poly_size_eq_natDegree D).symm.trans_le h_clearable_product⟩

end admissible_family_structure

theorem reduced_family_structure.existence_bounded_invertible_tuple (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) (hb : s.model_bounded b)
    (V : reduced_family_structure hT s d Ω) {U h_coefficient_2 q computable_inv_computable_function_closure_2 : V.admissible_family_coefficient_space} (hU : U * h_coefficient_2 = 1) (hq : q * computable_inv_computable_function_closure_2 = 1) :
    ∃ t : coefficient_data s V.admissible_family_coefficient_space, t.U = U ∧ t.h_coefficient_2 = h_coefficient_2 ∧ t.q = q ∧ t.computable_inv_computable_function_closure_2 = computable_inv_computable_function_closure_2 ∧
      (∀ o, (V.C o).ring_aut_extension_structure (V.f o) (t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o))) ∧
      ∀ o, (t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).model_bounded (trivial_size_measure _) (iterated_99_composition^[2] G b) := by
  classical
  have hH : good_function_structure_probabilistic_independence_bounds (iterated_99_composition G) := hG.iterate_pair_distinct 1
  have corollary_Q : s.model_bounded ((iterated_99_composition G)^[0] b) := hb
  obtain ⟨x, y, morphism_data_spectral_diophantine_framework, w, W, construction_bound, h_branch, spectral_diophantine_witness, h_continuous_on_4, hπ, complex_sign_to_zmod2, hw0, h_bound_99, w_continuous_on, h_valuation_data⟩ := V.core_existence_with_valuation_data hs
  let t₀ : coefficient_data s V.admissible_family_coefficient_space := ⟨x, y, morphism_data_spectral_diophantine_framework, U, h_coefficient_2, q, computable_inv_computable_function_closure_2, 0, 0, 0, 0⟩
  choose Uc D hD hUc h_uc_bound hDs using admissible_family_structure.existence_bounded_divisor_polynomial hG hb V.toadmissible_family_structure t₀ h_continuous_on_4 hπ h_branch
  choose l hl hln using fun η => bounded_subring_linear_recurrence_and_polynomial_bounds.exists_low_degree_factor (D η) (hD η)
  have key : ∀ η, t₀.eqn_poly (s.vertex_projection η) ∣
      (Polynomial.C (Polynomial.C (t₀.aux_diameter_fn η)) * t₀.auxiliary_polynomial_pair η * Uc η) *
        (derivative (t₀.eqn_poly (s.vertex_projection η)) ^ s.σ.degree_param_map_ring_hom_group * Polynomial.C (derivative (t₀.branch_polynomial_map η))) -
      Polynomial.C (Polynomial.C (t₀.aux_diameter_fn η)) * t₀.auxiliary_polynomial_pair η * Polynomial.C ((D η).comp (t₀.shifted_branch_polynomial η)) := fun η => by
    have := (hUc η).mul_left (Polynomial.C (Polynomial.C (t₀.aux_diameter_fn η)) * t₀.auxiliary_polynomial_pair η)
    convert this using 1
    ring
  let t : coefficient_data s V.admissible_family_coefficient_space := ⟨x, y, morphism_data_spectral_diophantine_framework, U, h_coefficient_2, q, computable_inv_computable_function_closure_2,
    fun η => Polynomial.C (Polynomial.C (t₀.aux_diameter_fn η)) * t₀.auxiliary_polynomial_pair η * Uc η, D, l, fun η => (D η).natDegree⟩
  have h_analytic_at_7 : t.validity_conditions_ring_homomorphism_compatibility := ⟨construction_bound, h_branch, spectral_diophantine_witness, hU, hq, hl, key⟩
  have h_product_bound_3 : ∀ η, (trivial_size_measure V.admissible_family_coefficient_space).half_module.size (t.product_except_index η) ≤ (iterated_99_composition G)^[66] b := fun η =>
    (trivial_size_measure _).half_module.entropy_subadditive hH
      ((trivial_size_measure _).half_module.entropy_subadditive hH ((trivial_size_measure _).product_ball.constant_poly_size_bound hH ((trivial_size_measure _).constant_poly_size_bound hH (trivial_size_le_n _)))
        (hH.up (size_bound_eta hH corollary_Q t₀ η) (by norm_num)))
      (hH.up (h_uc_bound η) (by norm_num))
  have hj : ∀ {n : ℕ}, n ≤ (iterated_99_composition G)^[66] b → n ≤ iterated_99_composition^[2] G b := fun h => hG.bounded_composite_iterate_bound (k := 1) (by norm_num) h
  have h_deriv_bound_5 : ∀ η, (D η).natDegree ≤ (iterated_99_composition G)^[66] b := fun η => hH.up (hDs η) (by norm_num)
  refine ⟨t, rfl, rfl, rfl, rfl, fun o => ⟨h_analytic_at_7.map (V.gen_element_of_index_schanuel_main_existence o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨w o, hw0 o, fun c c' j => ?_⟩⟩, fun o => ⟨fun _ => trivial_size_le_n _, fun _ => trivial_size_le_n _,
      fun _ _ _ => trivial_size_le_n _, trivial_size_le_n _, trivial_size_le_n _, trivial_size_le_n _, trivial_size_le_n _,
      fun η => hj ((bivariate_poly_map_le (trivial_size_measure V.admissible_family_coefficient_space) _ _).trans (h_product_bound_3 η)),
      fun η => hj ((poly_size_map_le (trivial_size_measure V.admissible_family_coefficient_space) _ _).trans ((trivial_poly_size_eq_natDegree _).trans_le (h_deriv_bound_5 η))),
      fun η => hj ((poly_size_map_le (trivial_size_measure V.admissible_family_coefficient_space) _ _).trans
        ((trivial_poly_size_eq_natDegree _).trans_le ((hln η).trans (h_deriv_bound_5 η)))),
      fun η => hj (h_deriv_bound_5 η)⟩⟩
  · exact (coefficient_data.map_compatible_with_ring_homomorphism_compatibility_2 _ _ c).trans (h_continuous_on_4 c o)
  · exact (tower_data_linear_recurrence_and_polynomial_bounds.map_tree_polynomial_construction_2 _ _).trans (hπ o)
  · exact funext fun i => complex_sign_to_zmod2 o i
  · have h := h_valuation_data o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.wt_basis_eq_index, h_bound_99] at h
    rw [coefficient_data.map_compatible_with_ring_homomorphism_compatibility_3]
    exact h
  · have h := h_valuation_data o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.exists_independent_single_family.ne c' j l hl
    rw [s.σ.weight_eq_four, w_continuous_on] at h
    rw [coefficient_data.map_compatible_with_ring_homomorphism_compatibility_3]
    exact h

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
