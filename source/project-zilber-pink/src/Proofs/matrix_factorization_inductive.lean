import Proofs.growth_function_iteration
import Proofs.inductive_admissibility_conditions
import Proofs.ackermann_growth_bounds
import Proofs.matrix_factorization_structure
import Proofs.submodule_height_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Complex Finset Lie
open W (integrality_conditions_main over_morphism_component_properties irreducibility_and_nonzero)
open matrix_determinant_diophantine_approximation (map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs algebra_homomorphism_data growth_param_conditions exists_good_structure_data)
open LT.A (fixed_weight_structure mu_independent_on_E mu_negates_under_star)
variable {Φ Ψ : ℕ → ℕ} {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ}
theorem compose_choice (g : fast_growing_bounds_algebraic.fast_growing_structure Φ) (R j k : ℕ) (h : j < k := by omega) : Φ (Φ^[j] R) ≤ Φ^[k] R :=
  (Function.iterate_succ_apply' Φ j R).ge.trans (fast_growing_bounds_algebraic.basis_existence_decomposition.up g R _ _ h)
theorem integer_abs_bound_shift {x n : ℤ} {a b : ℕ} (v : |x| ≤ a) (w : a + 1 ≤ b) (h : x = n ∨ x = n + 1) : |n| ≤ b := by
  rw [abs_le] at v ⊢
  omega
theorem jacobian_nonzero_on_domain {D : data_bundle_almost_complex_lattice_automorphic} (a : irreducibility_and_nonzero D) {J} (x : J ∈ D.X) : J ≠ 0 := fun z => a.1 (by
  obtain ⟨Y, -, -, e⟩ := (L.lie_algebra_property_instance _ _ J (connectedComponentIn_subset _ _ x)).2.2.2.2.2.1 _
    ((connectedComponentIn_eq x).le (mem_connectedComponentIn D.mem))
  rw [e, z, mulVec_zero])
theorem matrix_construction_preservation (g : fast_growing_bounds_algebraic.fast_growing_structure Φ) {ι : Type} [Fintype ι] [DecidableEq ι] {D : data_bundle_almost_complex_lattice_automorphic} {E J m} {ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι} {K K' : algebraic_structure_data_centralizer_adjoin_approximation ι}
    {β : Matrix ι (Fin m) ℂ} (h : fast_growing_bounds_algebraic.basis_existence_decomposition.eigendecomposition_data normalized_valuation_ratio_diophantine_approximation_and_valuation E D J ρ) (b : fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds normalized_valuation_ratio_diophantine_approximation_and_valuation β) (k : fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds normalized_valuation_ratio_diophantine_approximation_and_valuation K) (k' : fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds normalized_valuation_ratio_diophantine_approximation_and_valuation K') (i) :
    fast_growing_bounds_algebraic.basis_existence_decomposition.eigendecomposition_data (Φ^[2] normalized_valuation_ratio_diophantine_approximation_and_valuation) E D J (![ρ, matrix_conjugate ρ K K'] i) ∧ fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds (Φ^[2] normalized_valuation_ratio_diophantine_approximation_and_valuation) (![β, K' * β] i) := by
  have l := fast_growing_bounds_algebraic.basis_existence_decomposition.r_le_f_r g
  have u := h.mono (fast_growing_bounds_algebraic.basis_existence_decomposition.up g normalized_valuation_ratio_diophantine_approximation_and_valuation 0 2)
  exact Fin.forall_fin_two (p := fun i => fast_growing_bounds_algebraic.basis_existence_decomposition.eigendecomposition_data (Φ^[2] normalized_valuation_ratio_diophantine_approximation_and_valuation) E D J (![ρ, matrix_conjugate ρ K K'] i) ∧ fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds (Φ^[2] normalized_valuation_ratio_diophantine_approximation_and_valuation) (![β, K' * β] i)).2
    ⟨⟨u, b.mono (fast_growing_bounds_algebraic.basis_existence_decomposition.up g normalized_valuation_ratio_diophantine_approximation_and_valuation 0 2)⟩, ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, fun x => fast_growing_bounds_algebraic.basis_existence_decomposition.strong_pred_mul_left g (fast_growing_bounds_algebraic.basis_existence_decomposition.f_preserves_bound g h.1.1) (h.2.2.2.1.trans (l _)) (k'.mono (l _))
      (fast_growing_bounds_algebraic.basis_existence_decomposition.strong_pred_mul_left g h.1.1 h.2.2.2.1 (h.2.2.2.2 x) k)⟩, (fast_growing_bounds_algebraic.basis_existence_decomposition.strong_pred_mul_left g h.1.1 h.2.2.2.1 k' b).mono (l _)⟩ i
theorem trace_quadratic_form_ratio (g : fast_growing_bounds_algebraic.fast_growing_structure Φ) {D : data_bundle_almost_complex_lattice_automorphic} (a : irreducibility_and_nonzero D) {J m} (x : J ∈ D.X) {ϱ : Fin D.n → sq_matrix m ℚ} {q : ℚ} (s : fast_growing_bounds_algebraic.bounded_integral_element_bounded_integrality D normalized_valuation_ratio_diophantine_approximation_and_valuation) (j : fast_growing_bounds_algebraic.basis_existence_decomposition.vector_weight_support normalized_valuation_ratio_diophantine_approximation_and_valuation J)
    (l : m ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (r : ∀ k, fast_growing_bounds_algebraic.neighborhood_structure normalized_valuation_ratio_diophantine_approximation_and_valuation (ϱ k)) (h : ((∑ k, J k • over_morphism_component_properties (ϱ k)) ^ 2).trace = q * (J ⬝ᵥ transpose_relation D.L ℝ *ᵥ J)) {N N' : ℕ} (u : N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (v : N' ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (Φ^[8] normalized_valuation_ratio_diophantine_approximation_and_valuation) (q * N / N') := by
  have b := fast_growing_bounds_algebraic.basis_existence_decomposition.iterate_preserves_bound g s.1
  have w := fun j => fast_growing_bounds_algebraic.basis_existence_decomposition.up g normalized_valuation_ratio_diophantine_approximation_and_valuation 0 j
  have n := fun j => (Fintype.card_fin _).trans_le (s.2.1.1.trans (w j))
  have c := fun j => (Fintype.card_fin _).trans_le (l.trans (w j))
  have z := (bounded_lattice_approximation.posDef_bounded_lattice_approximation x).dotProduct_mulVec_pos (jacobian_nonzero_on_domain a x)
  rw [star_trivial, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, L.left_inverse_on_vector, neg_pos] at z
  have X : fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds (Φ normalized_valuation_ratio_diophantine_approximation_and_valuation) (∑ k, J k • over_morphism_component_properties (ϱ k)) := fun p q => by
    rw [Matrix.sum_apply]; exact fast_growing_bounds_algebraic.basis_existence_decomposition.height_dot_product g s.1 (n 0) j fun k => fast_growing_bounds_algebraic.basis_existence_decomposition.algebraic_element_preserved_forward (Rat.castHom ℝ) (r k p q)
  have t := fast_growing_bounds_algebraic.basis_existence_decomposition.height_mul_basis_existence_decomposition g (b 5) (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.denominator_monotone (fast_growing_bounds_algebraic.basis_existence_decomposition.height_finset_sum_basis_existence_decomposition g (b 2) (s := univ) (c 2) fun p _ => fast_growing_bounds_algebraic.basis_existence_decomposition.strong_pred_mul_left g (b 1) (c 1) X X p p) (compose_choice g normalized_valuation_ratio_diophantine_approximation_and_valuation 2 5))
    (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (fast_growing_bounds_algebraic.basis_existence_decomposition.height_dot_product g (b 4) (s := univ) (n 4) (j.mono (w 4)) (fast_growing_bounds_algebraic.basis_existence_decomposition.matrix_vec_mult_preserves_integer_entries g (b 3) (n 3) (fast_growing_bounds_algebraic.basis_existence_decomposition.D_L_K_is_FF g ⟨s.1, s.2.1⟩) (j.mono (w 3)))))
  have i : ∀ {N : ℕ} k, N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation → fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (Φ^[k] normalized_valuation_ratio_diophantine_approximation_and_valuation) (N : ℚ) := fun k u => Int.cast_natCast (R := ℚ) _ ▸
    fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.alpha_k_is_integer ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 (u.trans (w k)))) (fast_growing_bounds_algebraic.basis_existence_decomposition.k_leq_R_bound (b k))
  rw [div_eq_mul_inv]
  refine fast_growing_bounds_algebraic.basis_existence_decomposition.height_mul_basis_existence_decomposition (F := Φ) g (b 7) (fast_growing_bounds_algebraic.basis_existence_decomposition.height_mul_basis_existence_decomposition (F := Φ) g (b 6) (fast_growing_bounds_algebraic.basis_existence_decomposition.height_of_map_injective (Rat.castHom ℝ) Rat.cast_injective ?_) (i 6 u)) (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (i 7 v))
  rw [show Rat.castHom ℝ q = _ from (eq_mul_inv_iff_mul_eq₀ z.ne).2 h.symm, sq]
  exact t
theorem existence_integer_matrix_factorization (g : fast_growing_bounds_algebraic.fast_growing_structure Φ) (pj : fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_by_power_of_scheme Φ) (mv : fast_growing_bounds_algebraic.basis_existence_decomposition.conjugate_symmetry_step Φ) (tb : lie_algebra_diagonalization_property) {D : data_bundle_almost_complex_lattice_automorphic} (a : irreducibility_and_nonzero D) (b : fast_growing_bounds_algebraic.basis_existence_decomposition.exists_good_structure_data normalized_valuation_ratio_diophantine_approximation_and_valuation D) : ∃ J ∈ D.X,
    ∃ (E : filtration_structure_filtration_weight_decomposition) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : root_data_structure D.L J E A ⊤), matrix_entrywise_bounded_analytic E ∧ P.normalization_structure ∧ fast_growing_bounds_algebraic.basis_existence_decomposition.multiplicative_submultiplicative (Φ^[2] normalized_valuation_ratio_diophantine_approximation_and_valuation) P ∧ r ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation ∧
      root_system_properties_root_system_killing_form A (Set.range P.μ) := by
  classical
  obtain ⟨sd, J, x, E, r, A, P, cm, F, witt_trunc_lift, r2, sp⟩ := b
  obtain ⟨fin_n_vector, -, -, sj⟩ := pj D normalized_valuation_ratio_diophantine_approximation_and_valuation J E r A ⊤ P ⟨sd.1, sd.2.1⟩ x cm sp
  replace sp := sp.mono (fast_growing_bounds_algebraic.basis_existence_decomposition.r_le_f_r g normalized_valuation_ratio_diophantine_approximation_and_valuation)
  have x' := connectedComponentIn_subset _ _ x
  have idempotent_commutes_with_ad : D.X = affine_set D.L J := connectedComponentIn_eq x
  obtain ⟨p, hp⟩ := unit_factor_two cm
  have star_pair_index : ∀ σ, ¬ p σ → -P.μ σ ∈ P.μ '' {σ | p σ} := fun σ h =>
    ⟨σ.trans LT.A.matrix_conjugate, ((hp σ _).2 fun _ _ => rfl).2 h, mu_negates_under_star P fun _ _ => rfl⟩
  obtain ⟨σ, z⟩ := Top.U.nonzero_mu_component P x' fun z => a.1 (by
    obtain ⟨Y, -, -, e⟩ := (L.lie_algebra_property_instance _ _ J x').2.2.2.2.2.1 _ (idempotent_commutes_with_ad.le (mem_connectedComponentIn D.mem))
    rw [e, z, mulVec_zero])
  obtain ⟨e, f, h, t⟩ := tb r A (P.μ '' {σ | p σ}) P.eval_shift_hom.1 witt_trunc_lift r2 (Set.forall_mem_image.2 fun σ _ => mu_is P x' cm σ)
    ((em (p σ)).elim (fun k => ⟨_, ⟨σ, k, rfl⟩, z⟩) fun k => ⟨_, star_pair_index σ k, neg_ne_zero.2 z⟩)
  obtain ⟨J', y, P', F', m, derivation_expansion, -⟩ := mv ⟨_, _, J, x'⟩ E r _ (submatrix_reindex P e) (Φ normalized_valuation_ratio_diophantine_approximation_and_valuation) (fast_growing_bounds_algebraic.basis_existence_decomposition.property_iff.2 ⟨.mono (fast_growing_bounds_algebraic.basis_existence_decomposition.r_le_f_r g normalized_valuation_ratio_diophantine_approximation_and_valuation) ⟨sd.1, sd.2.1⟩,
    sj L.mem_real_span_top⟩) cm ⟨sp.1, fun i => sp.2 _⟩ (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (W_x_T_l _ · _) (neg_neg _)).mp (Top.U.negation_of_bounded_function (h _ (star_pair_index σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, mu_negates_under_star P k]
  refine ⟨J', idempotent_commutes_with_ad.ge y, E, r, _, P', cm, F', derivation_expansion, fin_n_vector.trans sd.2.1.1, m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, star_pair_index σ k, (neg_neg _).symm⟩]
theorem property_transfer_between_structures_matrix_factorization_inductive (ge : fast_growing_bounds_algebraic.basis_existence_decomposition.separable_property Φ Ψ) (tb : lie_algebra_diagonalization_property) (lv : theta_abelian_variety_heights) (cut : dependence_transfer_lemma) (main_structural_instance : hypothesis_positive_definite_and_commutation) (complex_vanishing_condition_from_trace_rank : hypothesis_trace_and_rank_conditions) (gen : adjoin_closure_property) (h_basis_growth : fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_by_power_of_scheme Φ) (mv : fast_growing_bounds_algebraic.basis_existence_decomposition.conjugate_symmetry_step Φ)
    (group_property_G : fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_le_260_statement Φ) (compose_power_map : fast_growing_bounds_algebraic.basis_existence_decomposition.centralizer_conjugation_existence Φ) (psi : fast_growing_bounds_algebraic.basis_existence_decomposition.extension_step_statement Φ) (main_existence_with_fiber_data : fast_growing_bounds_algebraic.basis_existence_decomposition.def_main_existence_statement Φ) (term_qizysy : fast_growing_bounds_algebraic.basis_existence_decomposition.pair_to_lie_eval Φ) (sub : fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_quadratic_form_condition_main_reduction_assembly Φ) (teichm_ller_lift : fast_growing_bounds_algebraic.basis_existence_decomposition.jet_uniqueness_up_to_twist Φ) : fast_growing_bounds_algebraic.basis_existence_decomposition.all_decomposable Ψ := by
  intro D normalized_valuation_ratio_diophantine_approximation_and_valuation h_remaining_16 weighted_j_derivative pS
  classical
  have to_onnf_abbrev := ge.1
  have diag_combine := pS.exists_witness_bounded_search_witness
  have make_tuple := fast_growing_bounds_algebraic.basis_existence_decomposition.iterate_preserves_bound to_onnf_abbrev pS.1.1
  have ex := fun j (l : j < 99) => (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation j 99 l).trans (ge.iterate_le_g_r normalized_valuation_ratio_diophantine_approximation_and_valuation 99)
  obtain ⟨J, left_kernel_of_one_minus_eps, E, r, A, P, cm, F, sp, rR, ϖ, s, col, I', β₀, π, t⟩ := existence_integer_matrix_factorization to_onnf_abbrev h_basis_growth mv tb h_remaining_16 pS
  replace rR := fun j => rR.trans (fast_growing_bounds_algebraic.basis_existence_decomposition.up to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 0 j)
  obtain ⟨sc, swap_flag, -⟩ := group_property_G r A ϖ s col E 1 0 t.ws (fun i => ⟨one_mem _, by simp⟩) (fun _ _ _ => by simp) _ (make_tuple 2) (rR 2)
  replace sc := fun j (l : 2 < j) => sc.trans (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 2 j l)
  obtain ⟨o, N₀, triangular_action_conditions, ho⟩ := t.pr
  obtain ⟨p, hp⟩ := unit_factor_two cm
  choose! N hN using fun μ m => (t.mu μ m).2
  obtain ⟨n, n1, shift_two⟩ : ∃ n : fixed_weight_structure → ℤ, (∀ σ τ : fixed_weight_structure, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) →
      n τ = -n σ - 1)) ∧ ∀ i σ, ∀ q ∈ p_adic_field_data s (I' i) (π i), q.1 ⬝ᵥ P.μ σ = n σ ∨ q.1 ⬝ᵥ P.μ σ = n σ + 1 := by
    refine ⟨fun σ => if p σ then N (P.μ σ) else -N (-P.μ σ) - 1, fun σ τ => ⟨fun k => by simp only [(hp σ τ).1 k, mu_independent_on_E P k],
      fun k => by by_cases q : p σ <;> simp [(hp σ τ).2 k, q, mu_negates_under_star P k]⟩, fun i σ q m => ?_⟩
    have a := hN _ ⟨σ, rfl⟩ i q q.2 (mem_filter.1 m).2
    have b := hN _ ⟨σ.trans LT.A.matrix_conjugate, mu_negates_under_star P (σ := σ) fun _ _ => rfl⟩ i q q.2 (mem_filter.1 m).2
    rw [dotProduct_neg] at b
    dsimp only
    omega
  have nb : ∀ σ, |n σ| ≤ (Φ^[4] normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ) := fun σ => by
    obtain ⟨q, u⟩ := card_pos.1 (triangular_action_conditions.trans_eq (ho 0).2.symm)
    have := shift_two 0 σ ⟨q, (mem_filter.1 u).1⟩ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 u).2.1⟩)
    have k := Top.U.box P (connectedComponentIn_subset _ _ left_kernel_of_one_minus_eps) σ
    have v : |q ⬝ᵥ P.μ σ| ≤ _ := transfer_structure_congruence.integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework (b := 1) (swap_flag q (mem_filter.1 u).1) fun i => abs_le.2 ⟨k.1 i, k.2 i⟩
    have w := (fast_growing_bounds_algebraic.gl_scaling_invariance.ad (make_tuple 3) (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step (make_tuple 3) (j := 0) (rR 3) ((mul_one _).trans_le (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 2 3))) (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (make_tuple 3) (a := 1) (by decide))).trans
      ((fast_growing_bounds_algebraic.basis_existence_decomposition.a_k_r_le_f_r_small_k to_onnf_abbrev _).trans (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 3 4))
    exact integer_abs_bound_shift v w this
  obtain ⟨η, hη, ρ, m, right_mul_end, β, ϱ, ψ, a, z, M, real_span_lie, sh, sβ, h_cont_diff_residual, property_B_monotone_in_R, sz⟩ := main_existence_with_fiber_data D _ J E r A P ϖ s col n (fast_growing_bounds_algebraic.basis_existence_decomposition.diag_bound_mono (fast_growing_bounds_algebraic.basis_existence_decomposition.up to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 0 4) pS.1)
    (sp.mono (fast_growing_bounds_algebraic.basis_existence_decomposition.up to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 2 4)) (sc 4 (by decide)) (fun p u i => (swap_flag p u i).trans (Int.ofNat_le.2 (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 2 4))) nb left_kernel_of_one_minus_eps cm F t.ws n1
  replace right_mul_end := fun j (l : 4 < j) => right_mul_end.trans (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 4 j l)
  have cs := fun j (l : 2 < j) => (Fintype.card_coe s).trans_le (sc j l)
  have extract_witness_from_existential_bounded_field_degree_framework := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, choice_q_H_pi_bound⟩ := lv r A ϖ s col E η P.μ t.ws hη extract_witness_from_existential_bounded_field_degree_framework
  have combined_gauge_map := fun j => (group_property_G r A ϖ s col E η P.μ t.ws hη extract_witness_from_existential_bounded_field_degree_framework _ (make_tuple j) (rR j)).2.2
  replace compose_power_map := fun I I' β π => compose_power_map r A ϖ s col E η P.μ t.ws hη extract_witness_from_existential_bounded_field_degree_framework _ I I' β π (make_tuple 5) (rR 5) (sc 5 (by decide)) (sh.mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 4 5))
  replace psi := psi r A ϖ s col E η P.μ t.ws hη extract_witness_from_existential_bounded_field_degree_framework
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : algebraic_structure_data_centralizer_adjoin_approximation s), main_structure_graded_algebra_evaluation_complex J E h ν (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col univ) ρ β ϱ ψ a z n →
      kl_pair_conditions E h ν (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col univ) K K' → ∀ i, main_structure_graded_algebra_evaluation_complex J E h ν (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col univ) (![ρ, matrix_conjugate ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (main_structural_instance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', extend_scalars_submodule_theta_series_lie_algebra, h_scaled_log_quotient, matrix_right_inverse, -, unit_shift_lemma, pair_four_eq_neg_2⟩ := compose_power_map univ I' β₀ π t.matrix_entry_bound_conjTranspose
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.matrix_int_to_zmod.1).2 _ _ K K' (fun i => (choice_q_H_pi_bound _ _ _ t.matrix_entry_bound_conjTranspose i (π i)).1) (matrix_right_inverse _ subset_rfl) unit_shift_lemma h_remaining_16 weighted_j_derivative diag_combine
  have bounded_integral_matrix := two ρ β K K' M (matrix_right_inverse _ subset_rfl)
  have ad : ∀ i, local_data_structure_p_adic_valuation_galois_2 (![ρ, matrix_conjugate ρ K K'] i) (trace_sequence (p_adic_field_data s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (main_structural_instance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bounded_integral_matrix i)).2.1 (linear_map_lift (p_adic_field_data s (I' i) (π i))) fun p q => by
    rw [linear_map_lift, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have s2 := fun i => (matrix_construction_preservation to_onnf_abbrev (real_span_lie.mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 4 6)) (sβ.mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 4 6)) (extend_scalars_submodule_theta_series_lie_algebra.mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 5 6)) (h_scaled_log_quotient.mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 5 6)) i).imp
    (fast_growing_bounds_algebraic.basis_existence_decomposition.eigendecomposition_data.mono (Function.iterate_add_apply Φ 2 6 normalized_valuation_ratio_diophantine_approximation_and_valuation).ge) (fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (Function.iterate_add_apply Φ 2 6 normalized_valuation_ratio_diophantine_approximation_and_valuation).ge)
  have h_fun_k := fun k => term_qizysy.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ (make_tuple 5) (cs 5 (by decide)) (right_mul_end 5 (by decide)) (sβ.mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 4 5))
    ((real_span_lie.2.2.2.2 k).mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 4 5)) (M.t_pow_r_eq k)
  have p1 := fun i => complex_vanishing_condition_from_trace_rank _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bounded_integral_matrix i) _ _ _ _ N₀ _ (choice_q_H_pi_bound _ _ _ t.matrix_entry_bound_conjTranspose i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (shift_two i) ((ho i).2 ▸ (choice_q_H_pi_bound _ _ _ t.matrix_entry_bound_conjTranspose i (π i)).2 o (ho i).1)
  obtain ⟨-, -, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := main_structural_instance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (matrix_right_inverse _ subset_rfl) (pair_four_eq_neg_2 col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.transpose_relation
  have height_bound_implications : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.exists_weight_one o).imp fun _ => mem_filter.2)
  have sq := trace_quadratic_form_ratio to_onnf_abbrev h_remaining_16 left_kernel_of_one_minus_eps (fast_growing_bounds_algebraic.basis_existence_decomposition.diag_bound_mono (fast_growing_bounds_algebraic.basis_existence_decomposition.up to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 0 6) pS.1) (real_span_lie.2.1.mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 4 6)) (right_mul_end 6 (by decide)) (fun k => fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 5 6) (h_fun_k k))
    (trace_quadratic_form_identity hq J) ((ho 0).2.ge.trans ((card_filter_le _ _).trans (sc 6 (by decide)))) ((card_filter_le s fun m => wt A ϖ m o = 1).trans (sc 6 (by decide)))
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 height_bound_implications sq
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, integrality_conditions_main (τ i) y = y → ∀ v ∈ D.pp y, integrality_conditions_main (τ i) v = v →
      ((∑ k, v k • over_morphism_component_properties (ϱ k)) ^ 2 * over_morphism_component_properties (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 double_submodule_via_product v triple_product_of_t_minus_one_is_zero u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 double_submodule_via_product).2 v triple_product_of_t_minus_one_is_zero u4), trace_quadratic_form_identity hq]
    push_cast
    ring⟩
  suffices S : ∀ i, ∃ H φ c y' t', fast_growing_bounds_algebraic.basis_existence_decomposition.good_decomposition_data_basis_existence_decomposition (Ψ normalized_valuation_ratio_diophantine_approximation_and_valuation) D (τ i) H φ c ∧ fast_growing_bounds_algebraic.basis_existence_decomposition.good_pair_with_structure (Ψ normalized_valuation_ratio_diophantine_approximation_and_valuation) H y' t' ∧ ∀ j, ∃ H' φ' c' e', fast_growing_bounds_algebraic.basis_existence_decomposition.good_decomposition_data_basis_existence_decomposition (Ψ normalized_valuation_ratio_diophantine_approximation_and_valuation) H (t' j) H' φ' c' ∧
      e' * e i = e' ∧ (∀ b ∈ commutes_with_all_tovs ϱ a φ, b * map_ofReal_formula e' = map_ofReal_formula e' * b) ∧ fast_growing_bounds_algebraic.basis_existence_decomposition.good_automorphism_extension (Ψ normalized_valuation_ratio_diophantine_approximation_and_valuation) ϱ ψ a (integrality_conditions_main φ y' + c) (φ * φ') e' from
   ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨⟨⟨c, ⟨⟨q_bracket_bound, pm_identity, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, left_kernel_of_one_minus_eps, fun i => (c.inv i).2.2.2, c.tr⟩, ev_negation_identity⟩, four_arg_typed_product,
    fun i => (p1 i).2.1, g2, fun i => let ⟨H, φ, c, y', t', a, b, d⟩ := S i
      ⟨H, φ, c, y', t', a.1, b.1, fun j => let ⟨H', φ', c', e', u, v, w, x⟩ := d j; ⟨H', φ', c', e', u.1, v, w, x.1⟩⟩⟩,
    c, pS.mono (ge.iterate_le_g_r normalized_valuation_ratio_diophantine_approximation_and_valuation 0), real_span_lie.2.1.mono (ex 4 (by decide)), fun i => fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (ex 8 (by decide)) (term_qizysy.1 _ _ _ _ _ _ _ _ (bounded_integral_matrix i).matrix_int_to_zmod.1 _ _ _ (s2 i).1 (ad i))⟩,
    ⟨(right_mul_end 5 (by decide)).trans (ge.iterate_le_g_r normalized_valuation_ratio_diophantine_approximation_and_valuation 5), fun k => fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (ex 5 (by decide)) (h_fun_k k), fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (ex 4 (by decide)) h_cont_diff_residual, fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (ex 4 (by decide)) property_B_monotone_in_R, sz.mono (ex 4 (by decide)), fun i =>
      fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (ex 8 (by decide)) (term_qizysy.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bounded_integral_matrix i) _ _ _ (make_tuple 8) (cs 8 (by decide)) (right_mul_end 8 (by decide)) (s2 i).2 (fun p q => by
        rw [linear_map_lift, diagonal_apply]
        split_ifs
        exacts [fast_growing_bounds_algebraic.basis_existence_decomposition.limit_coordinate_one (make_tuple 8), fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (fast_growing_bounds_algebraic.basis_existence_decomposition.k_leq_R_bound (make_tuple 8)), fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (fast_growing_bounds_algebraic.basis_existence_decomposition.k_leq_R_bound (make_tuple 8))]) (he i))⟩, S⟩, field_extension_rational_function_closure, _, pr.1,
    fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.denominator_monotone sq ((Function.iterate_add_apply Φ 8 6 normalized_valuation_ratio_diophantine_approximation_and_valuation).ge.trans (ge.iterate_le_g_r normalized_valuation_ratio_diophantine_approximation_and_valuation 14)), pr.2⟩
  intro i
  have lv := (choice_q_H_pi_bound _ _ _ t.matrix_entry_bound_conjTranspose i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2', cancellation_mod_three, existence_bound_nat_param, R, count_bound_formula⟩ := sub _ _ _ _ _ _ _ _ (bounded_integral_matrix i).matrix_int_to_zmod.1 _ _ _ _ (s2 i).1 lv (combined_gauge_map 8 _ _ _ t.matrix_entry_bound_conjTranspose i) (ad i) (c.inv i).1 (c.inv i).2.2.2 weighted_j_derivative
  obtain ⟨k, g, β', t1, t2⟩ := t.property_downward i
  obtain ⟨G, G', sc_from_growth, h_growth_bound, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, -⟩ := compose_power_map _ _ β' 0 t1
  obtain ⟨u1, double_submodule_via_product⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', index_three, bound_iterated⟩ := double_submodule_via_product _ _ G G' (fun j => (choice_q_H_pi_bound _ _ _ t1 j 0).1) (matrix_right_inverse _ subset_rfl) unit_shift_lemma s1.1.hom.1 cancellation_mod_three existence_bound_nat_param.exists_witness_bounded_search_witness
  obtain ⟨U', un⟩ := psi _ _ _ _ g (make_tuple 11) (sc 11 (by decide)) (le_trans (by
    simpa using Fintype.card_le_of_injective g fun u v e => by_contra fun d => by
      have := congrFun (congrFun t2.eval_shift_hom.1 u) v
      rw [submatrix_apply, e, t.ws.two, CartanMatrix.A, of_apply, if_neg d] at this
      split_ifs at this <;> omega) (rR 11)) t2 (t1.sub 0).2
  rw [← Function.iterate_succ_apply' Φ] at un
  have iterated_ack_right_bound := fun j => (matrix_construction_preservation to_onnf_abbrev (count_bound_formula.mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 8 10)) ((s2 i).2.mono (fast_growing_bounds_algebraic.basis_existence_decomposition.up to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 8 10)) (sc_from_growth.mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 5 10))
    (h_growth_bound.mono (compose_choice to_onnf_abbrev normalized_valuation_ratio_diophantine_approximation_and_valuation 5 10)) j).imp (fast_growing_bounds_algebraic.basis_existence_decomposition.eigendecomposition_data.mono (Function.iterate_add_apply Φ 2 10 normalized_valuation_ratio_diophantine_approximation_and_valuation).ge) (fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (Function.iterate_add_apply Φ 2 10 normalized_valuation_ratio_diophantine_approximation_and_valuation).ge)
  have M' := two _ _ G G' (bounded_integral_matrix i) (matrix_right_inverse _ (subset_univ _))
  have coroot_commutes_with_other_e := he i
  generalize ![ρ, matrix_conjugate ρ K K'] i = ρ at M' R u1 index_three bound_iterated count_bound_formula iterated_ack_right_bound
  generalize ![β, K' * β] i = β at M' coroot_commutes_with_other_e iterated_ack_right_bound
  have e6_weight_finset : ∀ j, fast_growing_bounds_algebraic.basis_existence_decomposition.eigendecomposition_data (Φ^[12] normalized_valuation_ratio_diophantine_approximation_and_valuation) E H J' (![ρ, matrix_conjugate ρ G G'] j ∘ₗ (map_ofReal_formula φ).mulVecLin) := Fin.forall_fin_two.2 ⟨(iterated_ack_right_bound 0).1, (iterated_ack_right_bound 1).1⟩
  have all : ∀ j, algebraic_conditions H J' E h ν (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col (I' i)) (![ρ, matrix_conjugate ρ G G'] j ∘ₗ (map_ofReal_formula φ).mulVecLin) ∧ local_data_structure_p_adic_valuation_galois_2 (![ρ, matrix_conjugate ρ G G'] j ∘ₗ
      (map_ofReal_formula φ).mulVecLin) (trace_sequence (p_adic_field_data s (univ.image g) 0)) (τ' j) ∧ point_satisfies_conditions (![β, G' * β] j) (linear_map_lift (p_adic_field_data s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, index_three, coroot_commutes_with_other_e⟩, u1 G G' (matrix_right_inverse _ subset_rfl), bound_iterated, ?_⟩
    have i_two_ge_one := (matrix_right_inverse _ subset_rfl).inv.1
    show G' * β * map_ofReal_formula (e i) = linear_map_lift (p_adic_field_data s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * map_ofReal_formula (e i) = _ from coroot_commutes_with_other_e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← i_two_ge_one, ← mul_assoc, mul_assoc G', matrix_left_inverse _ lv.submatrix_2.2.2, ← mul_assoc,
      mul_eq_one_comm.1 i_two_ge_one, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1.mono (ex 8 (by decide)), ⟨c', existence_bound_nat_param.mono (ex 8 (by decide)), count_bound_formula.2.1.mono (ex 8 (by decide)), fun j => fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (ex 12 (by decide))
    (term_qizysy.1 _ _ _ _ _ _ _ _ (all j).1 _ _ _ (e6_weight_finset j) (all j).2.1)⟩, fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, h_approx_field, v1, -, -, -, R'', -⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ _ (e6_weight_finset j) (choice_q_H_pi_bound _ _ _ t1 j 0).1 (combined_gauge_map 12 _ _ _ t1 j) b (c'.inv j).1 (c'.inv j).2.2.2 cancellation_mod_three
  obtain ⟨e', w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := teichm_ller_lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) _ H H' φ (φ * φ') J' h_approx_field _ _ _ U' (e i) (make_tuple 12) (cs 12 (by decide)) (right_mul_end 12 (by decide)) (iterated_ack_right_bound j).2 R' (by
    rwa [show map_ofReal_formula (φ * φ') = map_ofReal_formula φ * map_ofReal_formula φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1.mono (ex 12 (by decide)), w_of_EE_identity, w_of_WEx_identity, s2'.symm ▸ W_cubed_zero.mono (ex 12 (by decide))⟩
end almost_complex_lattice_automorphic.matrix_factorization_inductive
