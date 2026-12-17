import Proofs.diophantine_height_tower
import Proofs.galois_independence
import Proofs.valuation_rank_monotone
import Proofs.diophantine_height_bounds_4

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.weight_space_embedding
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (filtered_module_data theta_specialization level_relation)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht normalized_log_discriminant_height_bounds_and_theta_series_approximation inner_derivation_mod p_adic_condition family_of_points lie_algebra_approximation_property exists_nontrivial_section_with_bound toroidal_decomposition_data compatible_data valuation_ring_contraction epsilon_M conj_implies_same_norm same_norm_implies_conj frobenius_twist_norm ht_nonneg_height_degree_bounds_3 ht_eq_sum eta_in_adjoin_extension adjoin_preserves_number_field)
open good_triples_height (is_compatible_galois_descent_and_valuation_bounds valuation_matrix_data approximation_structure_probabilistic_independence_bounds)
open good_triples_height.P (h_lift_zmod bounded_pred_decompose bounded_pred_scaled height_bounded_conjugates matrix_block_inverse_formula)
open approximation_growth_bounds (E Le le_one_of_le_enum)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MvPolynomial hiding funext
open fast_growing_bounds_algebraic (vanishing_ideal_cone_geometry fast_growing_structure iterate_99)

theorem theorem_polynomial_variable_substitution {μ κ κ' : Type} [Fintype μ] [Fintype κ] [Fintype κ'] {m R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ × κ') ℤ)} (h : valuation_matrix_data R 𝒢)
    (c : κ') (e : μ ⊕ κ' × κ' ≃ Fin m) : ∃ 𝒢' : Set (MvPolynomial (Fin m ⊕ κ) ℤ), valuation_matrix_data (2 * R) 𝒢' ∧
      ∀ (a : μ → ℂ) (x : κ → ℂ) (y : κ' → ℂ), y c ≠ 0 → ((∀ G ∈ 𝒢', aeval (Sum.elim (Sum.elim a (scaling_factor_existence y) ∘ e.symm) x) G = 0) ↔
        ∀ G ∈ 𝒢, aeval (Sum.elim a fun i => x i.1 * y i.2) G = 0) := by
  let s : μ ⊕ κ × κ' → MvPolynomial (Fin m ⊕ κ) ℤ :=
    Sum.elim (fun i => .X (.inl (e (.inl i)))) fun i => .X (.inr i.1) * .X (.inl (e (.inr (i.2, c))))
  refine ⟨bind₁ s '' 𝒢, ?_, fun a x y n => Set.forall_mem_image.trans (forall₂_congr fun G m => ?_)⟩
  · rintro _ ⟨G, m, rfl⟩
    obtain ⟨p, k, q⟩ := h G m
    refine ⟨fun t ρ u v => ?_, k, ?_⟩
    · rw [aeval_bind₁, pow_mul ρ]
      refine (p _ (ρ ^ 2) (one_le_pow₀ u) ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity))
      rintro (i | i)
      · exact (congrArg _ (aeval_X _ _)).trans_le ((v _).trans (le_self_pow₀ u two_ne_zero))
      · rw [show s (.inr i) = .X _ * .X _ from rfl, map_mul, aeval_X, aeval_X, norm_mul, sq]
        exact mul_le_mul (v _) (v _) (norm_nonneg _) (zero_le_one.trans u)
    · rw [← aeval_eq_bind₁, aeval_def, eval₂_eq']
      refine IsWeightedHomogeneous.sum _ _ _ fun d w => ?_
      rw [← q (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
      refine (isWeightedHomogeneous_C _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ (d i))
      rcases i with i | i
      exacts [isWeightedHomogeneous_X ℤ _ _, (isWeightedHomogeneous_X ℤ _ (Sum.inr i.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl _))]
  · obtain ⟨-, k, q⟩ := h G m
    rw [aeval_bind₁, ← good_triples_height.P.vanishing_independent_of_kappa_vars a q ⟨(y c)⁻¹, inv_ne_zero n, rfl⟩]
    refine iff_of_eq (congrArg (fun z => aeval z G = 0) (funext ?_))
    rintro (i | i) <;> simp [s, scaling_factor_existence, div_eq_inv_mul, mul_left_comm]

theorem theorem_height_additivity {μ κ : Type} [Fintype μ] [Fintype κ] {m : ℕ} (e : μ ⊕ κ ≃ Fin m) {k : vector_field_and_frame_conditions} [NumberField k] (a : μ → k) (b : κ → k) :
    ht (Sum.elim a b ∘ e.symm) = ht a + ht b := by
  rw [ht, ht, ht, ← add_div, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [Function.comp_apply, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

theorem theorem_bound_estimates {c R r : ℕ} (b : approximation_growth_bounds.growth_param_conditions c) (h1 : R ≤ c) (h2 : r ≤ c) : 8 * R ^ 2 ≤ E 1 c ∧ 2 * (c + 1) ≤ E 1 c ∧ 2 * R ≤ E 1 c ∧
    R + r * r ≤ E 1 c ∧ R + R * r * (R * r) ≤ E 1 c ∧ c.factorial ≤ E 1 c := by
  have h5 := le_refl c
  refine ⟨le_one_of_le_enum b ?_, le_one_of_le_enum b ?_, le_one_of_le_enum b ?_, le_one_of_le_enum b ?_, le_one_of_le_enum b ?_, (Nat.factorial_le_pow c).trans (le_one_of_le_enum b ?_)⟩ <;>
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (apply Le.self_2; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

attribute [local irreducible] approximation_growth_bounds.E in
theorem theorem_main_result_level_8 (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (l1 : dimension_and_lattice_properties) (fl : fast_growing_bounds_algebraic.K.bounded_set_finiteness) (projected_sym_set : main_conjunction_property_diophantine_approximation_bounds_8) (go : theta_series_lie_algebra.existence_of_cover 8) (al : diophantine_height_bound.property_dimension_bound 8)
    (mod_witness : diophantine_height_bound.fiberwise_zariski_density_condition 8) (li : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bounded_coefficient_degree_property) (hb : good_triples_height.bounded_approximation_lie_algebra) (max_distance : good_triples_height.main_bessel_function_bound) {F : ℕ → ℕ} {S : zeta_measure_structure} (to_onnf_abbrev : fast_growing_structure F) (nm : fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S)
    (mk : field_extension_separation_property F S) (divisor_monotone_value : diophantine_approximation_prop_diophantine_approximation_bounds_8 F S) (auxiliary_result_J : dimensional_cardinality_bound F S) (placeholder_lie_algebra_identities_and_trace_bounds_4 : main_bessel_function_bound F S) (main_result_without_limit : height_growth_for_collection F S) (universal_implication_with_extra_hypotheses : two_point_dichotomy_statement F S) : main_statement_part2 (iterate_99 F) S := by
  intro g M lv i f R amf_construction μ hμ 𝒢 pr α d H t p hp A1 A2 excluded_index
  have block_matrix_type := function_class_existence.compatible_structure_from_base lv
  have choice_b_le_T : good_triples_height.OpSubgroupStructure 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  obtain ⟨f', z'⟩ := function_class_existence.existence_of_good_function_proportionality_valuation_and_cocycle_theory to_onnf_abbrev nm a y matrix_conjugate l1 fl go al lv f
  replace z' := z' R amf_construction
  have h_block_diag_support := amf_construction.2.1.1
  have transfer_relation_at_N : M ≤ R := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1.1.1
  have approximation_condition_torus_fourier_theta_series : fast_growing_bounds_algebraic.OpSubgroupStructure M R := ⟨lv.1, block_matrix_type, transfer_relation_at_N⟩
  have pade_approximation_main : fast_growing_bounds_algebraic.OpSubgroupStructure 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) h_block_diag_support⟩
  have up := fun (m n : ℕ) (h : m ≤ n) => iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev h R
  have f_preserves_bound : ∀ n, fast_growing_bounds_algebraic.growth_param_conditions (F^[n] R) := fun n => h_block_diag_support.trans (up 0 n n.zero_le)
  have rc := (nm.nm _ M R amf_construction.2.1 approximation_condition_torus_fourier_theta_series).r
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩ := theorem_bound_estimates (f_preserves_bound 1) (up 0 1 zero_le_one) rc
  have E2 : E 1 (F^[1] R) ≤ F^[2] R := iterate_bound_step_diophantine_approximation_bounds_8 to_onnf_abbrev (f_preserves_bound 1) le_rfl
  replace matrix_right_inverse := matrix_right_inverse.trans E2
  replace matrix_left_inverse := matrix_left_inverse.trans E2
  replace unit_shift_lemma := unit_shift_lemma.trans E2
  replace pair_four_eq_neg_2 := pair_four_eq_neg_2.trans E2
  replace K_difference_in_span := (K_difference_in_span.trans E2).trans (up 2 5 (by norm_num))
  replace bounded_isotropic_set_cardinality := (bounded_isotropic_set_cardinality.trans E2).trans (up 2 5 (by norm_num))
  obtain ⟨ρ, h_delta_4, h_decomp_18, -⟩ := projected_sym_set _ (f_preserves_bound 2)
  have h_ackermann_bound : fast_growing_bounds_algebraic.A 20 (F^[2] R) ≤ F^[5] R := (ackermann_level_ordering (show 20 ≤ 9 * 3 by norm_num) _).trans (A_9i_le_iterated_F to_onnf_abbrev 3 _)
  obtain ⟨c1, c_i_in_E, max_distance⟩ := max_distance g M lv i.r R amf_construction.1.1
  have rank_monotone := monotone_in_matrix_rank_bound amf_construction (up 0 2 zero_le_two)
  have cut := good_triples_height.P.good_set_preservation f.closure_transfer_across_spans.X f.closure_transfer_across_spans.θ pr (up 0 2 zero_le_two) (a := α) (K := ⊤) fun _ => trivial
  have bs := ((S.C i.B.D).base M lv.1 block_matrix_type).1
  have nb : NumberField (⊥ : vector_field_and_frame_conditions) := NumberField.of_module_finite ℚ _
  have J : chart_growth_conditions i.𝒟 (S.C i.B.D) (S.C i.B.E) (F^[5] R) (F R) c1 (F R).factorial α ρ (approximation_structure_probabilistic_independence_bounds f.closure_transfer_across_spans.X f.closure_transfer_across_spans.θ 𝒢 α) := by
    refine ⟨f_preserves_bound 5, ⟨c_i_in_E.trans (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) to_onnf_abbrev h_block_diag_support le_rfl), up 1 5 (by norm_num), (Real.log_le_self (Nat.cast_nonneg _)).trans
      (Nat.cast_le.2 bounded_isotropic_set_cardinality), Nat.factorial_pos _, fun j => (amf_construction.1.2.2.1 j).trans (up 0 5 (by norm_num)), le_trans ?_ K_difference_in_span⟩, ?_, ?_,
      fun q u => ⟨u.1, f.model.ne q u.1⟩, fun σ s s' q q' c m n => ?_, fun q u => ?_,
      fun A u R' v w T T' k _ z z' => max_distance A u R' ((up 0 5 (by norm_num)).trans v) w _ T T' k z z' i.𝒟.symm,
      placeholder_lie_algebra_identities_and_trace_bounds_4 _ R amf_construction.2.1, universal_implication_with_extra_hypotheses _ R amf_construction.2.2.2.1, main_result_without_limit _ R amf_construction.2.1, divisor_monotone_value _ M R amf_construction.2.1 approximation_condition_torus_fourier_theta_series, fun s u k N T height_bound_implications v w o => ?_,
      fun x u n k k₁ _ _ α' ω e1 e2 z t t0 v1 v2 v3 bound_g_by_beta_J height_one_spectrum_at_five => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_right ((S.C i.B.D).r M) amf_construction.1.2.1
      exact add_le_add hμ (Nat.mul_le_mul this this)
    · obtain ⟨k₀, _, _, m0⟩ := (bounded_pred_decompose a.h0 h_delta_4).1
      have := adjoin_preserves_number_field ⊥ fun j => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k₀ (m0 j)
      have m := eta_in_adjoin_extension ⊥ (fun _ : Unit => ρ) ()
      have le : ∀ k : vector_field_and_frame_conditions, ρ ∈ k → ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range fun _ : Unit => ρ) ≤ k := fun k u =>
        sup_le bot_le (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun _ => u))
      have w := fun x (u : vanishing_ideal_cone_geometry (F^[2] R) x) => galois_descent_complex a.G _ fun σ s => h_decomp_18 σ (s _ m) x u
      have w_of_EE_identity := fun x (u : vanishing_ideal_cone_geometry (F R) x) => integral_element_ring_monotone u (up 1 2 one_le_two)
      refine ⟨_, le, fun σ s => le (((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField
        fun q => SubfieldClass.ratCast_mem _ q) s, lv.1, block_matrix_type, hg.p_adic_main_theorem, w _ ?_, w _ (w_of_EE_identity _ (nm.nm _ 3 R amf_construction.2.1 pade_approximation_main).ζ),
        w _ (w_of_EE_identity _ (nm.nm _ M R amf_construction.2.1 approximation_condition_torus_fourier_theta_series).ζ), w _ (w_of_EE_identity _ (nm.nm _ 3 R amf_construction.2.2.2.1 pade_approximation_main).ζ),
        fun σ s => mk g M lv i f R amf_construction σ fun x u => h_decomp_18 σ (s _ m) x (w_of_EE_identity x u)⟩
      have := state_sequence_satisfies_at_complex_exponential (n := 8 * M ^ 2) (by have := lv.1; positivity)
      rw [show matrix_quadratic_form_bounds.ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = epsilon_M M by rw [epsilon_M]; push_cast; rfl] at this
      exact integral_element_ring_monotone this ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left transfer_relation_at_N 2)).trans matrix_right_inverse)
    · obtain ⟨k, n, x, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h_delta_4
      exact ⟨k, n, x, bound_iterated.trans h_ackermann_bound, k_leq_R_bound, card_le_two_pow_T.trans (Nat.cast_le.2 h_ackermann_bound)⟩
    · obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ := ((a.G.f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ f'.model f'.spec).2.2 σ (h_decomp_18 σ s _ z')).2 q q' c
      obtain ⟨h_main_implication, commutator_prop_imp⟩ := (delta_eq_difference ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
        ((good_triples_height.P.good_set_preservation _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s').root_map_closed_map subset_rfl)
      exact ⟨h_main_implication.1 m, delta_x_expansion_sum, fun k => n (commutator_prop_imp k)⟩
    · obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := li g M (lv.mono (by norm_num) le_rfl) _ _ _ R amf_construction.1 q u
      exact ⟨T, t1, t2, fun k _ v w => (sum_bounded_by_next_growth k v w).imp_right fun o => o.trans ((iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) to_onnf_abbrev h_block_diag_support le_rfl).trans (up 1 5 (by norm_num)))⟩
    · refine (auxiliary_result_J g M choice_b_le_T i f _ rank_monotone).2 _ _ (by omega) matrix_left_inverse cut s u k N T height_bound_implications v w (lt_of_le_of_lt ?_ o)
      rw [one_div]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (up 3 5 (by norm_num))) (by positivity)
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 (bs.model.ne _ u.1.2)
      let e := Fintype.equivFin (Fin μ ⊕ Fin ((S.C i.B.D).r M) × Fin ((S.C i.B.D).r M))
      obtain ⟨𝒢', g1, g2⟩ := theorem_polynomial_variable_substitution pr c e
      have g_inverse_lipschitz : (approximation_structure_probabilistic_independence_bounds (theta_series_lie_algebra.extended_siegel_domain g i.r) i.𝒟.θ 𝒢' fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = {T | (T, x.2) ∈ approximation_structure_probabilistic_independence_bounds f.closure_transfer_across_spans.X f.closure_transfer_across_spans.θ 𝒢 α} := by
        rw [show (fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = Sum.elim α (scaling_factor_existence ((S.C i.B.D).θ M x.2)) ∘ e.symm from funext fun j => by
          rw [Function.comp_apply, Function.comp_apply]
          rcases e.symm j with o | o
          exacts [e1 o, e2 o]]
        exact Set.ext fun T => and_congr (and_iff_left u.1.2).symm (g2 _ _ _ hc)
      have := hb g M choice_b_le_T _ _ _ _ rank_monotone.1 _ (by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact (add_le_add hμ le_rfl).trans pair_four_eq_neg_2) 𝒢'
        (fun G o => ⟨good_triples_height.P.bound_monotone_in_R (g1 G o).1 unit_shift_lemma unit_shift_lemma, (g1 G o).2⟩) k k₁ _ x.1 (g_inverse_lipschitz.ge u) z t v1 v2 v3 bound_g_by_beta_J
        (g_inverse_lipschitz ▸ mod_witness g M lv _ _ _ block_matrix_type _ _ _ _ bs _ (cut.root_map_closed_map (Set.subset_univ _)) x u n) height_one_spectrum_at_five
      rw [theorem_height_additivity] at this
      have := height_nonneg_diophantine_height_equidistribution k
      have := ht_nonneg_height_degree_bounds_3 α'
      have := ht_nonneg_height_degree_bounds_3 ω
      exact le_trans ‹ht z ≤ _› (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((iterate_bound_step_diophantine_approximation_bounds_8 to_onnf_abbrev (f_preserves_bound 2) le_rfl).trans (up 3 5 (by norm_num))))
        (by positivity))
  have bad_prime_condition : E 1 (F^[5] R) ≤ F^[6] R := iterate_bound_step_diophantine_approximation_bounds_8 to_onnf_abbrev (f_preserves_bound 5) le_rfl
  have matrix_auxiliary_linear_relation_existence : ∀ k ≤ 999, E k (E 1 (F^[5] R)) ≤ iterate_99 F R := fun k o => (iterate_bound_step_diophantine_approximation_bounds_8 to_onnf_abbrev (approximation_growth_bounds.growth_param_conditions.E (f_preserves_bound 5) 1) bad_prime_condition o).trans (up 7 99 (by norm_num))
  refine (index_type_constructor a J hp A1 A2 excluded_index).imp (fun ⟨k, n, x, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ => ⟨k, n, x, bound_iterated, k_leq_R_bound, card_le_two_pow_T.trans (pow_le_pow_right₀ ?_ (matrix_auxiliary_linear_relation_existence 1 (by norm_num)))⟩)
    fun ⟨σ, p', s, c, u⟩ => ⟨σ, p', s, c, u.imp (fun ⟨𝔫, n1, shift_two, degree_triple, square_cubic_bound⟩ => ⟨𝔫, n1, shift_two, degree_triple, theta_series_lie_algebra.counting_function_monotone_in_k square_cubic_bound (matrix_auxiliary_linear_relation_existence 170 (by norm_num))⟩)
      fun ⟨U, Y, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ => ⟨U, Y, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound.trans (Nat.cast_le.2 (bad_prime_condition.trans (up 6 99 (by norm_num))))⟩⟩
  linarith [(bounded_pred_decompose a.h0 A1).2.2, Nat.cast_nonneg (α := ℝ) d]
end diophantine_approximation_bounds_7.weight_space_embedding
