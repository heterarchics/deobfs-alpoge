import Proofs.ackermann_function_growth

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.lie_submodule_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
variable {F G : ℕ → ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {R B j k : ℕ} {κ : Type}

theorem iterate_composition_ninety_nine (F : ℕ → ℕ) (j : ℕ) : iterate_99 F^[j] = F^[j * 99] := (Function.iterate_mul F j 99).symm
theorem R_le_iterated_F (g : fast_growing_structure F) (h : j ≤ k) : F^[j] ≤ F^[k] := iterate_monotone_in_steps g h
theorem iterate_le_of_positive (g : fast_growing_structure F) (h : 0 < k) : F ≤ F^[k] := iterate_monotone_in_steps g (j := 1) h
theorem iterate_preserves_property_iterate_monotonicity_2 (g : fast_growing_structure F) (h : self_referential_property F) (p : 0 < k) : self_referential_property F^[k] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact iterate_approximation_hypotheses_valuation_definitions g h k
theorem val_step_up (g : fast_growing_structure F) {u : _ → κ → ℂ} (h : Val F^[j] D (F B) u) : Val F^[j + 1] D B u :=
  fun B' b y c => h (F B') (g.mono b) y (c.mono (eval_le_constant_bound g _))
theorem prop_step_up (g : fast_growing_structure F) (h : eventually_has_approximation_data F^[j] D (F R)) : eventually_has_approximation_data F^[j + 1] D R := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h (F B) (g.mono b) M (good_parameters_monotone_in_ring m (eval_le_constant_bound g _))
  ⟨Γ, a, k, r, u, ⟨c.sz.1, c.sz.2.1, val_step_up g c.sz.2.2⟩, c.theta_specialization, c.sep⟩
theorem prime_at_least_two (g : fast_growing_structure F) (b : ℕ) : b + b ≤ F b := by
  have h : (b + 3) ^ 2 ≤ (b + 3) ^ (b + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : b + b ≤ (b + 3) ^ 2 := by nlinarith
  exact h2.trans (h.trans ((construct_submodule_family b).trans ((ackermann_level_ordering (by norm_num) b).trans (g.le b))))

theorem large_iterate_satisfies_property (g : fast_growing_structure F) (en : main_disjunction_or_reduction F) (sr : bounded_approx_implies_f F) (prime_power_norm : unconditional_main_result_approximation_hypotheses_valuation_definitions F) (sp : pointwise_valuation_closure F) (de : orthogonal_decomposition_approximation_hypotheses_valuation_definitions F) (gamma_existence_2 : self_referential_property F)
    (H : ∀ G, fast_growing_structure G → (pointwise_valuation_closure G → lie_algebra_valuation_implication G) ∧ (self_referential_property G → domain_transfer_to G) ∧ direct_sum_construction G ∧ rational_pullback_bounds_axioms G ∧ double_iteration_property G) (a : ℕ) (e : F^[a] = iterate_99 F) (p : 0 < a)
    (h : (a * 99 + 1) * 99 * 99 * 99 * 99 ≤ k) : transfer_from_height_to_finiteness F^[k] := by
  have s1 : ∀ D R, bounded_integral_element_bounded_integrality D R → W.irreducibility_and_nonzero D → good_bound_structure_approximation_hypotheses_valuation_definitions F^[a * 99 + 1] D R ∧ eventually_has_approximation_data F^[a * 99 + 1] D R := by
    intro D R s t
    refine ⟨(prime_power_norm D R s t).mono (iterate_le_of_positive g (by omega)) le_rfl, prop_step_up g ?_⟩
    have s' := contracted_sum_monotone_in_ring s (eval_le_constant_bound g R)
    rcases en D R s t with c | ⟨D', ι, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩
    · exact (sr D _ s' t c).mono (iterate_le_of_positive g (by omega)) le_rfl
    · have em := (H F g).1 sp D' _ (prime_power_norm D' _ a1 a2) ackermann_bound_by_A
      rw [← e] at em
      have := (H _ (iterate_positive_growth g p)).2.1 (iterate_preserves_property_iterate_monotonicity_2 g gamma_existence_2 p) D D' ι _ s' a1 t a2 a3 a_le_t_minus_invR_times_J_with_Q em
      rwa [iterate_composition_ninety_nine] at this
  generalize hb : a * 99 + 1 = b at s1 h
  have pb : 0 < b := by omega
  intro D R s
  obtain ⟨q_bracket_bound, pm_identity⟩ := (H _ (iterate_positive_growth g pb)).2.2.1 (de.mono (iterate_le_of_positive g pb)) (iterate_preserves_property_iterate_monotonicity_2 g gamma_existence_2 pb) s1 D R s
  rw [iterate_composition_ninety_nine] at q_bracket_bound pm_identity
  have ev_negation_identity := (H _ (iterate_positive_growth g (by omega : 0 < b * 99))).2.2.2.1 D R q_bracket_bound pm_identity
  rw [iterate_composition_ninety_nine] at ev_negation_identity
  have four_arg_typed_product := (H _ (iterate_positive_growth g (by omega : 0 < b * 99 * 99))).2.2.2.2 D R (q_bracket_bound.mono (R_le_iterated_F g (by omega)) le_rfl) ev_negation_identity
  rw [iterate_composition_ninety_nine, iterate_composition_ninety_nine] at four_arg_typed_product
  exact ⟨q_bracket_bound.mono (R_le_iterated_F g (by omega)) le_rfl, four_arg_typed_product.mono (R_le_iterated_F g h) le_rfl fun _ _ _ _ u => u⟩

theorem all_functions_satisfy_property (F : ℕ → ℕ) : prop_hypothesis_chain_d F := fun g en sr prime_power_norm sp de gamma_existence_2 H => by
  rw [iterate_eq_power_99]
  exact large_iterate_satisfies_property g en sr prime_power_norm sp de gamma_existence_2 H 99 rfl (by norm_num) (by norm_num)

theorem witt_trunc_lift (g : fast_growing_structure F) (s : bounded_integral_element_bounded_integrality D R) (h : compatibility_condition_extension_data_boundedness F D (abs_val_le_pow D) R) :
    ∃ Y : automorphic_data_structure_automorphic_equivariance_bounds D, theta_function_properties_trace_identities_and_valuation_bounds F^[1 + 1] Y R ∧ ∀ M, 0 < M → 3 ∣ M → ‖Y.η M D.y₀‖ = 1 := by
  have tower_one_lower_bound : 65536 ≤ R := s.1
  have l := eval_le_constant_bound g R
  obtain ⟨W_cubed_zero, minimum_exponential_sum_implies_zero_derivative, h_eta_4, -, card_le_two_pow_T, abs_le_one_cases, v3⟩ := h R le_rfl 3 1 ⟨by omega, dvd_rfl, by omega⟩ one_pos (by omega)
  have key : ∀ M, ∃ (w r : ℕ) (η : vec_2 D.n ℝ → Fin r → ℂ), (M = 3 → w = W_cubed_zero) ∧ (0 < M → 3 ∣ M → W_cubed_zero ∣ w ∧
      w + r ≤ F (max (F R) M) ∧ abs_val_le_pow D M w η ∧ Val F D (max (F R) M) η) := by
    intro M
    have l' : R ≤ max (F R) M := l.trans (le_max_left _ _)
    by_cases e : M = 3
    · subst e
      exact ⟨W_cubed_zero, minimum_exponential_sum_implies_zero_derivative, h_eta_4, fun _ => rfl, fun _ _ => ⟨dvd_rfl, card_le_two_pow_T.trans (g.mono l'), abs_le_one_cases, v3.mono le_rfl l'⟩⟩
    by_cases m : 0 < M ∧ 3 ∣ M
    · obtain ⟨w, r, η, a⟩ := h _ l' M W_cubed_zero ⟨m.1, m.2, le_max_right _ _⟩ abs_le_one_cases.1.2.1
        ((Nat.le_add_right _ _).trans (card_le_two_pow_T.trans (le_max_left _ _)))
      exact ⟨w, r, η, fun u => (e u).elim, fun _ _ => a⟩
    · exact ⟨W_cubed_zero, minimum_exponential_sum_implies_zero_derivative, h_eta_4, fun _ => rfl, fun a b => (m ⟨a, b⟩).elim⟩
  choose w r η matrix_right_inverse matrix_left_inverse using key
  refine ⟨⟨w, r, η, fun M a b => ⟨(matrix_right_inverse 3 rfl).symm ▸ (matrix_left_inverse M a b).1, (matrix_left_inverse M a b).2.2.1.1⟩⟩, fun B b M m => ?_,
    fun M a b => (matrix_left_inverse M a b).2.2.1.2⟩
  have u : max (F R) M ≤ F B := max_le (g.mono b) (m.2.2.trans (eval_le_constant_bound g B))
  obtain ⟨-, x, -, z⟩ := matrix_left_inverse M m.1 m.2.1
  exact ⟨x.trans (g.mono u), val_step_up (j := 1) g (z.mono le_rfl u)⟩

theorem lift_factorization_existence (g : fast_growing_structure F) (cn : galois_descent_framework.nonempty_for_all_domains) (ch : galois_descent_framework.structure_nonempty_galois_descent_framework) (al : transfer_from_height_to_finiteness F) (H : ∀ G, fast_growing_structure G → auxiliary_bound_property_approximation_hypotheses_valuation_definitions G ∧ valuation_agreement_on_range G) (a : ℕ) (e : 1 + 1 = a)
    (h : a * 99 * 99 * 99 ≤ k) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ C : D.galois_descent_data_approximation_admissibility, ∀ R M, bounded_integral_element_bounded_integrality D R → OpSubgroupStructure M R → seminorm_structure C M (F^[k] R) ∧
      ∃ w, w + C.r M ≤ F^[a] R ∧ galois_descent_framework.cartan_matrix_condition M w (C.θ M) ∧ Val F^[a] D R (C.θ M) := by
  classical
  by_cases ex : ∃ R, bounded_integral_element_bounded_integrality D R
  swap
  · exact ⟨(cn D).some, fun R _ s => (ex ⟨R, s⟩).elim⟩
  have s := Nat.find_spec ex
  have basis_product : ∀ R, bounded_integral_element_bounded_integrality D R → Nat.find ex ≤ R := fun R => Nat.find_min' ex
  generalize Nat.find ex = R₀ at s basis_product
  obtain ⟨q, hs⟩ := al D R₀ s
  obtain ⟨Y, submatrix_2, sc⟩ := witt_trunc_lift g s hs
  rw [e] at submatrix_2
  have p : 0 < a := by omega
  obtain ⟨K⟩ := ch D
  have matrix_conjugate := (H _ (iterate_positive_growth g p)).1 D R₀ (q.mono (iterate_le_of_positive g p) le_rfl) (hs.mono (iterate_le_of_positive g p) le_rfl fun _ _ _ _ u => u) K Y submatrix_2
  rw [iterate_composition_ninety_nine, iterate_composition_ninety_nine] at matrix_conjugate
  have p' : 0 < a * 99 * 99 := by omega
  obtain ⟨C, c1, c2, abs_le_one_cases⟩ := (H _ (iterate_positive_growth g p')).2 D R₀ (q.mono (iterate_le_of_positive g p') le_rfl) K Y matrix_conjugate
  rw [iterate_composition_ninety_nine] at abs_le_one_cases
  obtain ⟨w, r, η, bs⟩ := Y
  dsimp only at c1 c2 sc
  subst c1
  obtain rfl := eq_of_heq c2
  refine ⟨C, fun R M t m => ?_⟩
  obtain ⟨x, v⟩ := submatrix_2 R (basis_product R t) M m
  obtain ⟨z, o⟩ := abs_le_one_cases R (basis_product R t) M m
  have x : w M + C.r M ≤ F^[a] R := x
  have l : F^[a] R ≤ F^[k] R := iterate_monotone_in_steps g (by omega) R
  exact ⟨⟨by omega, ⟨w M, by omega, (bs M m.1 m.2.1).2⟩, o, elem_pred_monotone z (iterate_monotone_in_steps g h R), sc M m.1 m.2.1⟩, w M, x, (bs M m.1 m.2.1).2, v⟩

theorem large_iterate_satisfies_property_v2 (g : fast_growing_structure F) (cn : galois_descent_framework.nonempty_for_all_domains) (ch : galois_descent_framework.structure_nonempty_galois_descent_framework) (al : transfer_from_height_to_finiteness F) (de : orthogonal_decomposition_approximation_hypotheses_valuation_definitions F) (p_lifts_to_ring : galois_group_compatibility F)
    (H : ∀ G, fast_growing_structure G → main_conclusion_from_hypotheses_approximation_hypotheses_valuation_definitions G ∧ image_density_property G ∧ combined_image_density_conclusion G ∧ auxiliary_bound_property_approximation_hypotheses_valuation_definitions G ∧ valuation_agreement_on_range G) (a b : ℕ) (e : 1 + 1 = a) (e' : F^[b] = iterate_99 F) (p : a ≤ b)
    (h : a * 99 * 99 * 99 ≤ k) (h' : b * 99 + (a + 1) ≤ k) : exists_auxiliary_structure F^[k] := by
  choose C hC using lift_factorization_existence g cn ch al (fun G u => (H G u).2.2.2) a e h
  have ld := (H F g).1 de p_lifts_to_ring fun D R s => (al D R s).2
  rw [← e'] at ld
  have pb : 0 < b := by omega
  have product_at_index_definition := (H _ (iterate_positive_growth g pb)).2.2.1 ld (H _ (iterate_positive_growth g pb)).2.1
  refine ⟨⟨C⟩, fun D M R s m => (hC D R M s m).1, fun D D' α z M M' R s s' m m' sα sz mp => ?_⟩
  obtain ⟨w, x, bs, v⟩ := (hC D R M s m).2
  obtain ⟨w', x', bs', v'⟩ := (hC D' R M' s' m').2
  have l : R ≤ F^[a + 1] R := iterate_monotone_in_steps g (Nat.zero_le _) R
  have t : F^[a] R + F^[a] R ≤ F^[a + 1] R := by rw [Function.iterate_succ_apply']; exact prime_at_least_two g _
  have := product_at_index_definition D D' α z M' _ (contracted_sum_monotone_in_ring s l) (contracted_sum_monotone_in_ring s' l) (good_parameters_monotone_in_ring m' l) (degree_bound_structure_monotone_in_ring sα l) (coordinate_integrality_monotone_in_ring sz l) mp M w w' _ _ _ _
    ((al D R s).1.mono (iterate_le_of_positive g pb) l) (good_parameters_monotone_in_ring m l) (by omega) bs bs' (v.mono (R_le_iterated_F g p) l) (v'.mono (R_le_iterated_F g p) l)
  rw [iterate_composition_ninety_nine, ← Function.iterate_add_apply] at this
  exact rho_fixes_matrix_kappa this (iterate_monotone_in_steps g h' R)

theorem rational_vector_in_submodule (F : ℕ → ℕ) : iterated_bound_conclusion F := fun g cn ch al de p_lifts_to_ring H => by
  rw [iterate_eq_power_99]
  exact large_iterate_satisfies_property_v2 g cn ch al de p_lifts_to_ring H 2 99 rfl rfl (by norm_num) (by norm_num) (by norm_num)

end fast_growing_bounds_algebraic.irreducible_triple_structure.lie_submodule_bounds
