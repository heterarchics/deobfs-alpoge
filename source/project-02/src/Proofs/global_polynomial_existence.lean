module
public import Proofs.aeval_valuation_bounds
public import Proofs.admissible_family
public import Proofs.trace_frame_map_poly
public import Proofs.pushforward_composition

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type}

namespace admissible_family_structure

variable (V : admissible_family_structure s d Ω)

private theorem sigma_positive : 0 < s.σ.degree_param_map_ring_hom_group := by
  have := s.σ.two_le
  unfold hyperbolic_graph_data.degree_param_map_ring_hom_group
  omega

private theorem exists_global_polynomial_for_G (c : s.σ.Γ) :
    ∃ G : V.admissible_family_coefficient_space[X][Y], coeff_one_and_degree_le s.σ.degree_param_map_ring_hom_group G ∧ ∀ o, G.map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o)) = (V.C o).G c := by
  obtain ⟨G, -, -, hG⟩ := existence_monic_polynomial_family (la := V.clamped_quantized_step c) s.σ.two_le
    (fun o => (V.admissible o).tobounded_generation_structure) (fun o => ⟨_, (V.C o).affine_open_contains_evaluation_range c⟩)
  have is_unit_preserved_under_ring_map : ∀ o, G.map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o)) = (V.C o).G c := fun o =>
    (hG o).poly_c_g_satisfies_condition.unique_2 ((V.C o).affine_open_contains_evaluation_range c).poly_c_g_satisfies_condition
  refine ⟨G, bounded_subring_linear_recurrence_and_polynomial_bounds.ring_homomorphism_family_jointly_injective.polynomial.degree_le_bounded_by_family fun o => ?_, is_unit_preserved_under_ring_map⟩
  rw [is_unit_preserved_under_ring_map]
  exact monic_degree_eq_implies_coeff_one ((V.C o).affine_open_contains_evaluation_range c).poly_c_g_satisfies_condition.monic
    (((V.C o).affine_open_contains_evaluation_range c).nat_degree_equals_A_degree s.σ.two_le)

private theorem local_ring_lift (A : s.σ.Γ) {w : ∀ o, (V.X o).K}
    (hw : w ∈ localized_ring_of_ratios (fun o => (V.X o).F) V.J (fun o => (V.C o).eval_at_gamma A) fun o => (V.C o).eval2_at_gamma A)
    {N : ∀ o, (V.X o).F[X][Y]} (hN : ∀ o, (V.C o).structure_degree_aeval_condition A (N o) (w o)) :
    ∃ q : V.admissible_family_coefficient_space[X][Y], ∀ o, q.map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o)) = N o := by
  obtain ⟨G, measurable_g, hG⟩ := exists_global_polynomial_for_G V A
  obtain ⟨P, Q, h⟩ := hw
  refine bounded_subring_linear_recurrence_and_polynomial_bounds.exists_global_polynomial_lifting_pointwise_remainder (x := fun o => (V.C o).eval_at_gamma A)
    (y := fun o => (V.C o).eval2_at_gamma A) sigma_positive measurable_g
    (fun o => by rw [hG]; exact ((V.C o).affine_open_contains_evaluation_range A).poly_c_g_satisfies_condition) Q P (fun o => (h o).1) N
    (fun o => (hN o).degree_lt) fun o => ?_
  have h2 := (h o).2
  rw [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds] at h2
  rw [map_sub, map_mul, (hN o).eq, h2, sub_self]

private theorem in_witness_set_global_polynomial_existence_2 (A B : s.σ.Γ) (j : Fin 3) :
    (fun o => (V.C o).ratio_of_coefficients A B j) ∈
      localized_ring_of_ratios (fun o => (V.X o).F) V.J (fun o => (V.C o).eval_at_gamma A) fun o => (V.C o).eval2_at_gamma A := by
  have : (fun o => (V.C o).ratio_of_coefficients A B j) =
      ∑ a, ((V.clamped_quantized_step B j a : ℕ) : ∀ o, (V.X o).K) * fun o => V.e o a / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (V.e o) (V.clamped_quantized_step A) 0 := by
    funext o
    simp [global_covering_structure.ratio_of_coefficients, triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds, Finset.sum_div, mul_div_assoc]
  rw [this]
  exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (normalized_coefficient_membership s.σ.two_le
    (fun o => (V.admissible o).tobounded_generation_structure) (fun o => ⟨_, (V.C o).affine_open_contains_evaluation_range A⟩) a)

private theorem fiber_element_in_subring (A c : s.σ.Γ) :
    (fun o => (V.C o).jensen_bihomomorphism c) ∈
      localized_ring_of_ratios (fun o => (V.X o).F) V.J (fun o => (V.C o).eval_at_gamma A) fun o => (V.C o).eval2_at_gamma A := by
  obtain ⟨G, -, hG⟩ := exists_global_polynomial_for_G V c
  obtain ⟨hu, frame_derivative_formula⟩ := evaluation_pair_membership s.σ.two_le (fun o => (V.admissible o).tobounded_generation_structure)
    (fun o => ⟨_, (V.C o).affine_open_contains_evaluation_range A⟩) (V.clamped_quantized_step c)
  convert localized_ring_of_ratios.eval_two_var_in_ring hu frame_derivative_formula (derivative G) using 1
  funext o
  rw [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, ← derivative_map, hG]

private theorem aeval_fin_bot_in_adjoin (A : s.σ.Γ) (p : V.admissible_family_coefficient_space[X]) :
    (fun o => aeval ((V.C o).eval_at_gamma A) (p.map (V.gen_element_of_index_schanuel_main_existence o))) ∈
      localized_ring_of_ratios (fun o => (V.X o).F) V.J (fun o => (V.C o).eval_at_gamma A) fun o => (V.C o).eval2_at_gamma A := by
  convert localized_ring_of_ratios.eval_poly_in_ring (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).eval_at_gamma A)
    (y := fun o => (V.C o).eval2_at_gamma A) (Polynomial.C p) using 1
  funext o
  simp [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds]

private theorem exists_divisibility_for_aeval_ratio (A : s.σ.Γ) (o : Ω) :
    ∃ N, (V.C o).structure_degree_aeval_condition A N
      (aeval ((V.C o).eval_at_gamma A) ((V.C o).affine_ratio_map A ^ s.four_sigma_squared) / (V.C o).jensen_bihomomorphism A ^ s.σ.degree_param_map_ring_hom_group) := by
  have hpd : 0 < s.σ.degree_param_map_ring_hom_group := sigma_positive
  have hle : s.σ.degree_param_map_ring_hom_group ≤ s.four_sigma_squared := by
    unfold graph_data_with_weight_condition.four_sigma_squared
    nlinarith
  have hP := ((V.C o).affine_open_contains_evaluation_range A).poly_c_g_satisfies_condition
  have total_coeff_degree : ((V.C o).G A).natDegree = s.σ.degree_param_map_ring_hom_group := ((V.C o).affine_open_contains_evaluation_range A).nat_degree_equals_A_degree s.σ.two_le
  obtain ⟨U, W, hUW⟩ := bezout_identity_for_resultant (n := s.σ.degree_param_map_ring_hom_group) (G := (V.C o).G A) hpd total_coeff_degree.le
  have hY : (V.C o).jensen_bihomomorphism A ≠ 0 := ((V.C o).affine_open_contains_evaluation_range A).map_ne_zero_2.2.1
  have frame_derivative_formula := congrArg (aevalAeval ((V.C o).eval_at_gamma A) ((V.C o).eval2_at_gamma A)) hUW
  rw [map_add, map_mul, map_mul, hP.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at frame_derivative_formula
  refine ⟨(derivative ((V.C o).G A) ^ (s.four_sigma_squared - s.σ.degree_param_map_ring_hom_group) * W ^ s.four_sigma_squared) %ₘ (V.C o).G A, ?_⟩
  convert (V.C o).mod_G_satisfies A
    (derivative ((V.C o).G A) ^ (s.four_sigma_squared - s.σ.degree_param_map_ring_hom_group) * W ^ s.four_sigma_squared) using 1
  have house_pow_le_pow_house : (V.C o).jensen_bihomomorphism A ^ s.four_sigma_squared =
      (V.C o).jensen_bihomomorphism A ^ (s.four_sigma_squared - s.σ.degree_param_map_ring_hom_group) * (V.C o).jensen_bihomomorphism A ^ s.σ.degree_param_map_ring_hom_group := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [global_covering_structure.affine_ratio_map, map_pow, ← frame_derivative_formula, div_eq_iff (pow_ne_zero _ hY), map_mul, map_pow, map_pow, mul_pow, house_pow_le_pow_house]
  ring

private theorem exists_global_polynomial (A B : s.σ.Γ) :
    ∃ χ : V.admissible_family_coefficient_space[X][Y], ∀ o, χ.map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o)) = (V.C o).abbrev_bivariate_polynomial A B := by
  obtain ⟨G, measurable_g, hG⟩ := exists_global_polynomial_for_G V A
  let L : hilbert_iancu_data Empty V.admissible_family_coefficient_space :=
    { G := G, π := Polynomial.X, b := 0, ρ := 1, ring_component := 1, D := 1, num := fun e => e.elim,
      wt := fun e => e.elim }
  have hL : L.good_pair_condition_lattice_auxiliary_polynomial s.σ.degree_param_map_ring_hom_group 1 := ⟨measurable_g, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
  have hpr : (fun o => (V.C o).def_witt_vector_element_perturbed_var_map_bounds A B) ∈
      localized_ring_of_ratios (fun o => (V.X o).F) V.J (fun o => (V.C o).eval_at_gamma A) fun o => (V.C o).eval2_at_gamma A :=
    mul_mem (pow_mem (in_witness_set_global_polynomial_existence_2 V A B 0) _) (fiber_element_in_subring V A B)
  exact exists_global_bivariate_poly_for_frame (η := fun o => (V.C o).build_frame (.inl A)) sigma_positive one_pos hL
    (fun o => by
      show transcendental_pair_structure _ _ (G.map _)
      rw [hG]
      exact ((V.C o).affine_open_contains_evaluation_range A).poly_c_g_satisfies_condition)
    (fun o => by
      show (V.C o).eval_at_gamma A = aeval _ (Polynomial.C (V.gen_element_of_index_schanuel_main_existence o 1) *
        (Polynomial.X.map (V.gen_element_of_index_schanuel_main_existence o) - Polynomial.C (V.gen_element_of_index_schanuel_main_existence o 0)))
      simp)
    hpr (fun o => (V.C o).holds_for_perturbed_var_map_bounds A B)

private theorem coprime_degree_bound_global_polynomial_existence {M : ℕ} (hM : M ≠ 0) (m n : V.admissible_family_coefficient_space[X]) (hm : ∀ o, coeff_one_and_degree_le M (m.map (V.gen_element_of_index_schanuel_main_existence o)))
    (hc : ∀ o, IsCoprime (m.map (V.gen_element_of_index_schanuel_main_existence o)) (n.map (V.gen_element_of_index_schanuel_main_existence o))) :
    ∃ a : V.admissible_family_coefficient_space[X], ∀ o, (a.map (V.gen_element_of_index_schanuel_main_existence o)).degree < (m.map (V.gen_element_of_index_schanuel_main_existence o)).degree ∧
      m.map (V.gen_element_of_index_schanuel_main_existence o) ∣ 1 - a.map (V.gen_element_of_index_schanuel_main_existence o) * n.map (V.gen_element_of_index_schanuel_main_existence o) := by
  have h_degree_bound_16 : m.natDegree ≤ M := bounded_subring_linear_recurrence_and_polynomial_bounds.ring_homomorphism_family_jointly_injective.natDegree_bounded_by_family fun o => (hm o).2
  obtain ⟨p, q, -, hq, hpq⟩ := exists_mul_add_mul_eq_C_resultant m n h_degree_bound_16 le_rfl (Or.inl hM)
  have hr0 : ∀ o, (resultant m n M n.natDegree).1 o ≠ 0 := fun o => by
    have e1 : (resultant m n M n.natDegree).1 o =
        resultant (m.map (V.gen_element_of_index_schanuel_main_existence o)) (n.map (V.gen_element_of_index_schanuel_main_existence o)) M n.natDegree := by
      rw [resultant_map_map]
      rfl
    rw [e1]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := V.gen_element_of_index_schanuel_main_existence o) (p := n))
    rw [hj, resultant_add_right_deg _ _ _ _ _ le_rfl, (hm o).1, one_pow, one_mul, ← (hm o).nat_degree_equals_A_degree]
    exact resultant_ne_zero _ _ (hc o)
  let reflection_fixes_v : V.admissible_family_coefficient_space := ⟨fun o => ((resultant m n M n.natDegree).1 o)⁻¹,
    bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_in_R (resultant m n M n.natDegree).2⟩
  refine ⟨Polynomial.C reflection_fixes_v * q, fun o => ⟨?_, ?_⟩⟩
  · rw [degree_eq_natDegree (hm o).pad_with_N.ne_zero, (hm o).nat_degree_equals_A_degree,
      Polynomial.map_mul, map_C]
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt (degree_map_le.trans_lt hq)
  · have h1 := congrArg (Polynomial.map (V.gen_element_of_index_schanuel_main_existence o)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at h1
    have h_r_le_r_prime : Polynomial.C (V.gen_element_of_index_schanuel_main_existence o reflection_fixes_v) * Polynomial.C (V.gen_element_of_index_schanuel_main_existence o (resultant m n M n.natDegree)) = 1 := by
      rw [← map_mul]
      simp [reflection_fixes_v, hr0 o]
    refine ⟨Polynomial.C (V.gen_element_of_index_schanuel_main_existence o reflection_fixes_v) * p.map (V.gen_element_of_index_schanuel_main_existence o), ?_⟩
    rw [Polynomial.map_mul, map_C]
    linear_combination (-Polynomial.C (V.gen_element_of_index_schanuel_main_existence o reflection_fixes_v)) * h1 - h_r_le_r_prime

end admissible_family_structure

theorem admissible_family_structure.main_existence_result_linear_recurrence_and_polynomial_bounds (V : admissible_family_structure s d Ω) (A B : s.σ.Γ)
    (hm : ∀ o, coeff_one_and_degree_le (s.σ.degree_param_map_ring_hom_group * s.σ.degree_param_map_ring_hom_group) ((V.C o).abbrev_scaled_polynomial A B))
    (hc : ∀ o, IsCoprime ((V.C o).abbrev_scaled_polynomial A B) ((V.C o).affine_ratio_map A)) :
    ∃ P : pair_data_linear_recurrence_and_polynomial_bounds V.admissible_family_coefficient_space, ∀ o, (V.C o).structure_main_properties A B (P.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) := by
  classical
  obtain ⟨G, measurable_g, hG⟩ := exists_global_polynomial_for_G V A
  choose ceiling_of_N h_n_inl h_ceiling_of_n using fun o => (V.C o).exists_N_divisibility A B 1
  choose state_type_bounded_approximation_arrays h_det_nonzero upper_block_eq using fun o => (V.C o).exists_N_divisibility A B 0
  obtain ⟨num, hnum⟩ := local_ring_lift V A (mul_mem (in_witness_set_global_polynomial_existence_2 V A B 1) (fiber_element_in_subring V A A)) h_n_inl
  obtain ⟨den, hden⟩ := local_ring_lift V A (mul_mem (in_witness_set_global_polynomial_existence_2 V A B 0) (fiber_element_in_subring V A A)) h_det_nonzero
  have h_root_intro : ∀ o, (V.C o).structure_degree_aeval_condition A (num.map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o)))
      ((V.C o).ratio_of_coefficients A B 1 * (V.C o).jensen_bihomomorphism A) := fun o => by rw [hnum]; exact h_n_inl o
  have h_aeval_nonzero_2 : ∀ o, (V.C o).structure_degree_aeval_condition A (den.map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o)))
      ((V.C o).ratio_of_coefficients A B 0 * (V.C o).jensen_bihomomorphism A) := fun o => by rw [hden]; exact h_det_nonzero o
  set exponential_growth_bounds_4 : V.admissible_family_coefficient_space[X] := discriminant_resultant_linear_recurrence_and_polynomial_bounds s.σ.degree_param_map_ring_hom_group G ^ s.four_sigma_squared with hnB
  have hn : ∀ o, exponential_growth_bounds_4.map (V.gen_element_of_index_schanuel_main_existence o) = (V.C o).affine_ratio_map A ^ s.four_sigma_squared := fun o => by
    rw [hnB, Polynomial.map_pow, ← resultant_commutes_with_ring_map_linear_recurrence_and_polynomial_bounds, hG]
  obtain ⟨l, hl⟩ := bounded_subring_linear_recurrence_and_polynomial_bounds.exists_polynomial_with_predicate exponential_growth_bounds_4 fun o => by
    rw [hn]
    exact pow_ne_zero _ ((V.C o).mordell_discriminant_nonzero A)
  choose satisfies_system h_intro_48 using exists_divisibility_for_aeval_ratio V A
  obtain ⟨pc, hpc⟩ := local_ring_lift V A (localized_ring_of_ratios.division_in_ring (aeval_fin_bot_in_adjoin V A exponential_growth_bounds_4)
    (pow_mem (fiber_element_in_subring V A A) _)) (N := satisfies_system) fun o => by
      rw [hn]
      exact h_intro_48 o
  obtain ⟨χ, global_poly_exists⟩ := exists_global_polynomial V A B
  let lc : V.admissible_family_coefficient_space := ⟨fun o => (((χ.coeff 0).coeff (s.σ.degree_param_map_ring_hom_group * s.σ.degree_param_map_ring_hom_group)).1 o)⁻¹,
    bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_in_R ((χ.coeff 0).coeff _).2⟩
  have hlc : ∀ o, V.gen_element_of_index_schanuel_main_existence o lc = (V.C o).abbrev_inverse_coefficient A B := fun o => by
    simp only [lc, bounded_subring_linear_recurrence_and_polynomial_bounds.eval_at_apply, global_covering_structure.abbrev_inverse_coefficient, ← global_poly_exists o, coeff_map, coe_mapRingHom]
  have hpn : ∀ o, (Polynomial.C lc * χ.coeff 0).map (V.gen_element_of_index_schanuel_main_existence o) = (V.C o).abbrev_scaled_polynomial A B := fun o => by
    rw [Polynomial.map_mul, map_C, hlc, global_covering_structure.abbrev_scaled_polynomial, ← global_poly_exists o, coeff_map, coe_mapRingHom]
  have coeff_nonzero : ∀ o, (V.C o).abbrev_inverse_coefficient A B ≠ 0 := fun o => by
    have h1 := (hm o).1
    rw [global_covering_structure.abbrev_scaled_polynomial, coeff_C_mul] at h1
    exact left_ne_zero_of_mul_eq_one h1
  choose padic_definable_families h_beta_nat_multiple using fun o => (V.C o).existence_of_unit A B (h_root_intro o) (h_aeval_nonzero_2 o) (coeff_nonzero o)
  have hw : (fun o => aeval ((V.C o).eval_at_gamma A)
      ((exponential_growth_bounds_4 * (Polynomial.C lc * χ.coeff 0) ^ s.four_sigma_squared).map (V.gen_element_of_index_schanuel_main_existence o)) /
      aevalAeval ((V.C o).eval_at_gamma A) ((V.C o).eval2_at_gamma A) (ternary_op ((V.C o).G A)
        (den.map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o))) (num.map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o))))) ∈
      localized_ring_of_ratios (fun o => (V.X o).F) V.J (fun o => (V.C o).eval_at_gamma A) fun o => (V.C o).eval2_at_gamma A := by
    refine localized_ring_of_ratios.division_in_ring (aeval_fin_bot_in_adjoin V A _) ?_
    convert localized_ring_of_ratios.eval_poly_in_ring (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).eval_at_gamma A)
      (y := fun o => (V.C o).eval2_at_gamma A) (ternary_op G den num) using 1
    funext o
    rw [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, ← map_commute_linear_recurrence_and_polynomial_bounds_3, hG]
  obtain ⟨omega_matrix_def, hwc⟩ := local_ring_lift V A hw (N := padic_definable_families) fun o => by
    rw [Polynomial.map_mul, hn, Polynomial.map_pow, hpn]
    exact h_beta_nat_multiple o
  have hmo : ∀ o, coeff_one_and_degree_le (s.σ.degree_param_map_ring_hom_group * s.σ.degree_param_map_ring_hom_group * s.four_sigma_squared)
      (((Polynomial.C lc * χ.coeff 0) ^ s.four_sigma_squared).map (V.gen_element_of_index_schanuel_main_existence o)) := fun o => by
    rw [Polynomial.map_pow, hpn]
    refine monic_degree_eq_implies_coeff_one ((hm o).pad_with_N.pow _) ?_
    rw [(hm o).pad_with_N.natDegree_pow, (hm o).nat_degree_equals_A_degree]
    ring
  obtain ⟨a, ha⟩ := coprime_degree_bound_global_polynomial_existence V (by have := sigma_positive (s := s); unfold graph_data_with_weight_condition.four_sigma_squared; positivity)
    _ exponential_growth_bounds_4 hmo fun o => by
      rw [Polynomial.map_pow, hpn, hn]
      exact (hc o).pow
  refine ⟨⟨num, den, pc, omega_matrix_def, exponential_growth_bounds_4, l, exponential_growth_bounds_4.natDegree, a, χ, lc⟩, fun o => ?_⟩
  refine ⟨h_root_intro o, h_aeval_nonzero_2 o, hn o, hl.map _, ?_, global_poly_exists o, hlc o, ?_, ?_, ?_⟩
  · show (V.C o).structure_degree_aeval_condition A (pc.map _) (aeval _ (exponential_growth_bounds_4.map (V.gen_element_of_index_schanuel_main_existence o)) / _)
    rw [hpc, hn]
    exact h_intro_48 o
  · show (V.C o).structure_degree_aeval_condition A (omega_matrix_def.map _) _
    rw [hwc, pair_data_linear_recurrence_and_polynomial_bounds.pushforward_map_pushforward_compose_group]
    convert h_beta_nat_multiple o using 2
    · show aeval _ (exponential_growth_bounds_4.map (V.gen_element_of_index_schanuel_main_existence o) * ((Polynomial.C lc * χ.coeff 0).map (V.gen_element_of_index_schanuel_main_existence o)) ^ s.four_sigma_squared) = _
      rw [hn, hpn]
    · rfl
  · rw [pair_data_linear_recurrence_and_polynomial_bounds.pushforward_map_pushforward_compose_group, ← Polynomial.map_pow]
    exact (ha o).1
  · rw [pair_data_linear_recurrence_and_polynomial_bounds.pushforward_map_pushforward_compose_group, ← Polynomial.map_pow]
    exact (ha o).2

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
