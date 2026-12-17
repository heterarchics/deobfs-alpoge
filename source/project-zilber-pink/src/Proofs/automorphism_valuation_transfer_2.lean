import Proofs.diophantine_lift_statement
import Proofs.main_implication_tate_curve
import Proofs.bounded_coefficient_solution

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.H.E
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t matrix_to_complex rename_polynomial_with_factor analytic_function_algebraic_dependence exponential_growth_rate integrated fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step fin_succ_equiv_apply holonomic_decomposition constant_function_satisfies_analytic_and_growth)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
set_option maxHeartbeats 800000 in
theorem main_theorem_hypotheses_chain_automorphism_valuation_transfer : group_action_analytic_solution.domain_topology_conditions → group_action_analytic_solution.derivation_approximation_framework → matrix_quadratic_form_bounds.good_uniformization_hypotheses.eigenvalue_bound_set → group_action_analytic_solution.field_ring_hom_injective_nonsingular_lift → group_action_analytic_solution.connected_component_subgroup → group_action_analytic_solution.galois_module_decomposition → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.ideal_generation_bounds → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.algebra_extension_step → bilinear_form_shift_operator.zmod_two → matrix_quadratic_form_bounds.number_theoretic_transfer.norm_torsion_bound →
    matrix_quadratic_form_bounds.number_theoretic_transfer.transcendence_basis_auxiliary_polynomial → matrix_quadratic_form_bounds.number_theoretic_transfer.embedding_continuity → linear_independence_and_finite_rank → tate_curve_property → solution_space_is_ideal → parametric_extension_lemma → nilpotent_monodromy_condition → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_embedding_counting → matrix_quadratic_form_bounds.number_theoretic_transfer.analytic_growth_rate_existence → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_growth_ordering → matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_via_normal_subgroup → matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_union_of_parts_number_theoretic_transfer →
    diophantine_approximation_bounds_7.R.main_statement_univ → diophantine_approximation_bounds_7.R.bounded_le_260_statement := by
  intro chart_data_nonempty ub c0 action_preserves_C connected_component monotone_growth_cond p1 h3 block_embed f2 re lt_def_2 op h_shifted_2 h_intro_var_2 h_intro_132 deg_preserving_emb h_param_11 intro_hypothesis_4 h_intro_var_52 intro_var_2 h_bound_17 h_param_16 h_intro_115 D C ζ normalized_valuation_ratio_diophantine_approximation_and_valuation m n cast_vec_int_to_rat bound_iterated k_leq_R_bound
  classical
  have f_preserves_bound := cast_vec_int_to_rat.mk_derivative_from_leibniz.tower_one_lower_bound
  have epsilon_M := cast_vec_int_to_rat.epsilon_M
  have modular_form_norm_estimates : bounded_truncation_existence C := cast_vec_int_to_rat.modular_form_norm_estimates.imp fun _ h => h.2
  obtain ⟨c1, q_bracket_bound, h_intro_var_42⟩ := existence_bounded_solution_under_many_hypotheses chart_data_nonempty ub c0 action_preserves_C connected_component p1 block_embed re lt_def_2 op cast_vec_int_to_rat m n bound_iterated k_leq_R_bound
  obtain ⟨c2, pm_identity, h_intro_var_15⟩ := existence_bounded_coefficient_solution p1 h3 f2 cast_vec_int_to_rat m n bound_iterated
  obtain ⟨abs_le_one_cases, ev_negation_identity, h_intro_115⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (i := 214) (h_intro_115 D _ c2 (Fin n) (cast_vec_int_to_rat.mk_derivative_from_leibniz.up (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) pm_identity)
  obtain ⟨_, h_shifted_2⟩ := h_shifted_2 D C ζ epsilon_M m n modular_form_norm_estimates
  obtain ⟨_, h_intro_var_2⟩ := h_intro_var_2 D C ζ epsilon_M m n modular_form_norm_estimates
  obtain ⟨_, h_intro_132⟩ := h_intro_132 D C ζ epsilon_M m n modular_form_norm_estimates
  obtain ⟨_, deg_preserving_emb⟩ := deg_preserving_emb D C ζ epsilon_M m n modular_form_norm_estimates
  obtain ⟨_, h_param_11⟩ := h_param_11 D C ζ epsilon_M m n modular_form_norm_estimates
  refine ⟨(c1 + 1) * abs_le_one_cases + 1 + (c1 + 1) + abs_le_one_cases, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, ?_⟩
  clear q_bracket_bound pm_identity ev_negation_identity bound_iterated k_leq_R_bound chart_data_nonempty ub c0 action_preserves_C connected_component p1 h3 block_embed f2 re lt_def_2 op
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD one_point_weighted_sum_probabilistic_independence_bounds block_sign_matrix boolean_component_weight
  have span_of_pair := hD.two
  have nat_poly_bound_growth_bound_predicates : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, is_isomorphism_data, 𝒮, Γ, hC, s, hs, s1, rfl, existence_bound_nat_param⟩ := h_intro_var_42 L I T ξ x S X Z ev N hD ((nat_poly_bound_growth_bound_predicates (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds)
  replace hC := main_conclusion_under_bound hC (nat_poly_bound_growth_bound_predicates (Nat.le_add_right c1 1))
  have h_le_self_pow_4 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, affine_transform, M, hP, hG⟩ := h_intro_115 g R (Fin m) (X ^ (c1 + 1) : ℕ) (rename_polynomial_with_factor is_isomorphism_data) 𝒮 Γ (by exact_mod_cast span_of_pair.trans h_le_self_pow_4)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) is_isomorphism_data, by simp [rename_polynomial_with_factor]⟩ hC.block_to_move_alt.1 hC.block_to_move_alt.2.1 hC.block_to_move_alt.2.2.2 hC.block_to_move_alt.2.2.1
    (h_intro_var_15 L I T ξ S X Z ev N _ is_isomorphism_data g R 𝒮 Γ hD.mod span_of_pair h_le_self_pow_4 hC)
  have hL := deg_preserving_emb L I T ξ X _ is_isomorphism_data g R 𝒮 Γ r y k β affine_transform M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s) → I.t → nonvanishing_pair_condition I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, root_group_element⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := fin_succ_equiv_apply (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_map_mul ev (root_group_element _) (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.aeval_in_subfield _ root_group_element Q), hD.mod.eval_linear_map_equals_eval, e, zero_mul]
    exact (hC.block_to_move_alt.1.mem s hs).1 (by simp [int_to_complex_polynomial, rename_polynomial_with_factor, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.eval_linear_map_equals_eval, e, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_phi_zero])
  rcases hG s hs U N₀ v K κ block_sign_matrix boolean_component_weight with P_holds_for_algebra_map | ⟨sc_reaches_class, h_class_reach, h_weight_3, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := P_holds_for_algebra_map
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨is_isomorphism_data, sc_reaches_class, hC.nd.1, hC.nd.2.2.trans (nat_poly_bound_growth_bound_predicates (by omega)), h_class_reach, (matrix_quadratic_form_bounds.number_theoretic_transfer.exp_bound_polynomial span_of_pair h_weight_3).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp lam_eq homogeneous_valuation_norm_bounds => ?_⟩
  obtain ⟨v, hw, hl⟩ := hl l lp lam_eq
  refine ⟨v, hw, ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s) →
      fraction_ring_embedding K abs_le_one_cases fun γ : Γ => lam R l (gamma_existence_2 l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.eval_linear_map_equals_eval, a, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_map_sub ev (root_group_element _) (root_group_element _), hD.mod.eval_linear_map_equals_eval, hD.mod.eval_linear_map_equals_eval, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (action_preserves_theta_and _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, scaled_sequence_is_cauchy, forall_D_C_R, hO, witness_exists_2⟩ := intro_var_2 n r y hP.pos hP.ind
  have uH := witness_exists_2.1
  obtain ⟨q₀, hq₀⟩ := monotone_growth_cond _ _ _ _ 𝒮 Γ hC.block_to_move_alt.1 hC.block_to_move_alt.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, span_p_equals_under_integers, hφ, hσ, transcendence_bounded_freeness_2⟩ := h_intro_var_2 L I T ξ _ is_isomorphism_data g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ scaled_sequence_is_cauchy
  obtain ⟨eval2_vanishing_specialized, e1⟩ := hφ s hs
  have eT : (fun j => val eval2_vanishing_specialized (T j)) = fun j => val ev (T j) := funext fun j =>
    (fin_succ_equiv_apply (fun j => val eval2_vanishing_specialized (T j)) j).symm.trans (by rw [← e1.1, s1, fin_succ_equiv_apply])
  haveI := (h_shifted_2 L I T ξ S X Z ev N m₀ l Y Λ G hD.mod span_of_pair ok).2.1
  have matrix_compatibility_under_map : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) (forall_D_C_R.comap G.j) := fun x => by
    have e : G.j (eval_ring_hom_transcendence_valuation_bounds_3 T x) = eval_ring_hom_transcendence_valuation_bounds_3 (fun i => zero_t r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (eval_ring_hom_transcendence_valuation_bounds_3 T) = eval_ring_hom_transcendence_valuation_bounds_3 fun i => zero_t r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun span_p_equals_under_integers.1 (finSuccEquiv n i)
        rw [fin_succ_equiv_apply] at this
        simpa [eval_ring_hom_transcendence_valuation_bounds_3] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(index_to_variable (Λ := Λ) (m := m) G.j forall_D_C_R).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (zero_t r y u₀, fiber_action_on_point γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.block_to_move_alt.1.u_range_countable _ γ.2 _ ((hP.commutator_x i).2 u₀ uH)
  choose σ σa h_sigma_5 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), fiber_action_on_point (x * a).1 (β i u₀) = fiber_action_on_point x.1 (fiber_action_on_point a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((group_action_analytic_solution.prove_group_action_analyticity g _).2 a.1 (projection_in_X_automorphism_valuation_transfer hC ((hP.commutator_x i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), lift_zmod_equidistribution_approximation (G.K T ξ) (σ i a) = lift_zmod_equidistribution_approximation (G.K T ξ) (σ i' b) →
      lift_zmod_equidistribution_approximation (G.K T ξ) (σ i (x * a)) = lift_zmod_equidistribution_approximation (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [field_iso_eq_iff_index_eq G T ξ (h_sigma_5 _ _) (h_sigma_5 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (U_transformation_for_S_elements hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (U_transformation_for_S_elements hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have h_lift_invariant : ∀ i (a : Γ), ∀ h ∈ H, lift_zmod_equidistribution_approximation (G.K T ξ) (σ i (h * a)) = lift_zmod_equidistribution_approximation (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [field_iso_eq_iff_index_eq G T ξ (h_sigma_5 _ _) (h_sigma_5 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (U_transformation_for_S_elements hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := holonomic_decomposition fun ι : G.K T ξ →ₐ[kernel_sub T] L =>
    ∃ σ : L ≃ₐ[kernel_sub T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = lift_zmod_equidistribution_approximation _ σ
  have hI' : (⋃ i, Set.range fun γ => lift_zmod_equidistribution_approximation (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := transcendence_bounded_freeness_2 s' h1
      obtain rfl : zero_t r y u₀ = w := span_p_equals_under_integers.1.trans (by simpa only [matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.alg_equiv_fixes_T] using up.1.symm)
      obtain ⟨β', bound_iterated, rfl⟩ := hP.bounded_iff_threshold u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' bound_iterated
      exact ⟨i, ⟨γ, hγ⟩, (field_iso_eq_iff_index_eq G T ξ (h_sigma_5 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨solve_linear_system, zmod_two⟩ := intro_hypothesis_4 n L T hb (G.K T ξ) _ I₀ matrix_compatibility_under_map hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_sigma_5 i 1).2.1 I.z
    rw [this]; simpa using x0
  have tendsto_diff : ∀ i, forall_D_C_R.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s := fun i h => by
    have inverse_map_roundtrip := (hL i).1
    obtain ⟨s, -, h2⟩ := h_intro_var_52 _ r y _ inverse_map_roundtrip ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (witness_exists_2.2.2 _ _ _ _ (constant_function_satisfies_analytic_and_growth r y).1 inverse_map_roundtrip (constant_function_satisfies_analytic_and_growth r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have main_conclusion_gauss_sum_identities := fun i (γ : Γ) v' (h : forall_D_C_R.valuation ((β i u₀).2 I.z) < 1) =>
    h_param_11 L I T ξ _ is_isomorphism_data g R 𝒮 Γ r y (β i) (affine_transform i) (M i) γ (κ i) u₀ forall_D_C_R m₀ l Y Λ (gamma_existence_2 l v) v' hC (hP.commutator_x i) witness_exists_2 lp
      (hP.affine_transform i).2.2 (hP.teichm_ller_lift i false) (hκ i (tendsto_diff i h))
  refine ⟨G, eval2_vanishing_specialized, forall_D_C_R.comap G.j, { hD with mod := { hD.mod with
      eval_linear_map_equals_eval := fun i => by rw [← e1.2.1 i, existence_bound_nat_param]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    h_intro_132 L I T ξ _ S X Z ev N _ is_isomorphism_data g R 𝒮 Γ m₀ l Y Λ G hD hC homogeneous_valuation_norm_bounds ok, matrix_compatibility_under_map, fun drop_prefix_x s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := solve_linear_system (lift_zmod_equidistribution_approximation _ s')
    have e : transcendental_witness G T ξ (forall_D_C_R.comap G.j) (lift_zmod_equidistribution_approximation _ s') = transcendental_witness G T ξ (forall_D_C_R.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := comap_valuation_transfer I G T ξ (forall_D_C_R.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := comap_valuation_transfer_with_j G T ξ forall_D_C_R (h_sigma_5 i γ) 1 1
    rw [e] at a
    exact ((main_conclusion_gauss_sum_identities i γ 1 (b.1.1 (a.1.2 h))).1 drop_prefix_x).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := holonomic_decomposition fun ι : G.K T ξ →ₐ[kernel_sub T] L =>
      (transcendental_witness G T ξ (forall_D_C_R.comap G.j) ι).valuation (H_satisfies_conditions G T ξ I.z) < 1 ∧
        matroid_structure_entropy_decomposition_determinant_4 Λ (gamma_existence_2 l v) v' (H_satisfies_conditions G T ξ) (commutation_with G T ξ) (transcendental_witness G T ξ (forall_D_C_R.comap G.j) ι) I.t
    have sat : truncation_cone_approximation (forall_D_C_R.comap G.j) B := fun ι h ι' h2 => by
      have e : transcendental_witness G T ξ (forall_D_C_R.comap G.j) ι = transcendental_witness G T ξ (forall_D_C_R.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := h_param_16 _ k K abs_le_one_cases (fun i => Set.range fun γ => lift_zmod_equidistribution_approximation (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := zmod_two B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : abs_le_one_cases ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (kernel_sub T) (G.K T ξ) := by rw [f]; ring
          _ ≤ abs_le_one_cases * I₀.card * Module.finrank (kernel_sub T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : forall_D_C_R.valuation ((β i u₀).2 I.z) < 1
        · exact h_bound_17 Γ _ (fun γ => lift_zmod_equidistribution_approximation (G.K T ξ) (σ i γ)) (fun γ => lam R l (gamma_existence_2 l v) v' (κ i) (M i) γ I.t) B K abs_le_one_cases H (eqv i i)
            (h_lift_invariant i) (fun a ha => (main_conclusion_gauss_sum_identities i a v' h).2
            ((comap_valuation_transfer_with_j G T ξ forall_D_C_R (h_sigma_5 i a) (gamma_existence_2 l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (tendsto_diff i h))
        · have : ((B : Set _) ∩ Set.range fun γ => lift_zmod_equidistribution_approximation (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((comap_valuation_transfer_with_j G T ξ forall_D_C_R (h_sigma_5 i a) (gamma_existence_2 l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := comap_valuation_transfer I G T ξ (forall_D_C_R.comap G.j) s' (gamma_existence_2 l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end almost_complex_lattice_automorphic.H.E
