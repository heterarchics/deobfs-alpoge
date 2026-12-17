import Proofs.integral_section_lift

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem main_conclusion_from_eleven_hypotheses_integral_section_main (o : valuation_frame_bundle) (h1 : base_existence_condition) (h2 : power_lift_condition) (h4 : decomposition_condition_integral_section_main) (h5 : base_case_condition_integral_section_main) (reduction_coordinate_height_dichotomy : valuation_bound_case)
    (z_sub_x_ne_zero : sum_bound_case) (h_sub_ne_zero : integral_linearity) (hd_one_one : symmetry_data_matrix_quadratic_forms_3) : rules_have_short_pl := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P ω N G k y hP hN hG hk hy
  obtain ⟨m, w, io, hm, hA⟩ := o.adapted L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have h_k_exists := o.frame_invertibility L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := o.frames L Ω F t hB hg ρ r _ _ ξ h_k_exists b S M P w io hP hA
  obtain ⟨c, hc⟩ := o.conj_derivations L Ω F t hB hg ρ r _ _ ξ h_k_exists b S M P w io hP hA f lam hF
  obtain ⟨la, hl⟩ := h1 L Ω F t hB hg ρ r _ _ ξ h_k_exists b S M P w io hP hA ω N k hk
  obtain ⟨g1, g2⟩ := h2 L Ω F t hB hg E.X b S M hP.model P hP N G k hN hG hk.H_dominates_image fun β => (hk.one β).2
  obtain ⟨d, d', hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ h_k_exists b S M P w io hP hA f lam _ _ k ω la (t - algebraMap L Ω c) hF g1
    ⟨g1.eval_term, fun β => (hk.one β).1, g2⟩ hl
  have a : ∀ {p}, inductive_scheme_integral_section_main p → p L Ω F t ρ r (E.matrix_action m) ξ b.1 S M P ω (N * N) N d d' :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ h_k_exists b S M P w io hP hA f lam _ N _ k ω la c d d' hF g1 hc hN hk hl hd
  obtain ⟨μ, 𝒱, hμ⟩ := a h_sub_ne_zero
  exact ⟨_, _, hd_one_one L Ω F t hB hg ρ r E η ξ hE m hm _ N b d d' y
    ⟨⟨(a h5).1, (a h5).2, (a reduction_coordinate_height_dichotomy).1, (a reduction_coordinate_height_dichotomy).2⟩, _, μ, 𝒱, a z_sub_x_ne_zero y hy, hμ⟩⟩

theorem merge_two_families (o : valuation_frame_bundle) (it : existence_of_bilinear_form_scheme_height_bounds) (h3 : approximation_by_derivation) (h4 : uniform_derivation_witness) (h_sub_ne_zero : graded_index_type) (eval_sum_result_2 : main_implication_framework) (hR : braid_monodromy_data)
    (hd_one_one : prime_sum_bounded_measurable) (h12 : bounded_implies_matrix_bound) (h13 : multi_step_construction) : main_conjecture_statement_scheme_height_bounds_2 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := o.valuation_genus_zero_isomorphism L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨K, _, _, _, _, hK, hn, A, A', hA, hA'⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K), transcendental_extension_setup Ω (algebraMap F K E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
      ∃ A A', derivation_pair_structure L t (algebraMap F K E.X.x) A A' ∧
        ∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f) :=
    ⟨AlgebraicClosure F, _, _, _, inferInstance, o.closure L Ω F t hB hg ρ r E η ξ hE⟩
  have := hK.closed
  obtain ⟨B, hI⟩ := it L Ω K t _ hB hK
  have extended_model := o.k.local_existence_main hB
  have hχ : (0 : ℝ) < 2 * genus_2 Ω F - 2 := by
    have : (2 : ℝ) ≤ genus_2 Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * genus_2 Ω F - 2 with chi_differentiable_at
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, N, hN, hy, h_witness_111, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, d', hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n N hN hy hex
  obtain ⟨b₀⟩ := o.k.nonempty_scheme_height_bounds hB
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := o.finset_enumeration_bound L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have nonvanishing_log_representation := o.valuation_log_weighted_summability L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.monic_degree_bound
    exact ⟨c, fun v frame_derivative_formula => hc v ((hball b v).1 frame_derivative_formula)⟩
  obtain ⟨-, hls, hl⟩ := o.lift_scale_factor L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', imaginary_part_lower, hst, total_coeff_degree⟩ :=
    o.flags L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ nonvanishing_log_representation (by positivity)
  have s1 : finite_dg_structure ((N ^ 2 / 3 : ℝ) • y) := extended_model.map₂ (fun u _ => (N ^ 2 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : finite_dg_structure ((-χ * N ^ 2 / 3) • lift_scale_factor ν E.Ξ) :=
    extended_model.map₂ (fun u _ => (-χ * N ^ 2 / 3) * u) _ _ (by simp) hls hls
  have hz := extended_model.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm := extended_model.integral_axioms_2.add _ _ s1 s2
  rw [extended_model.integral_axioms_2.smul _ _ hy, extended_model.integral_axioms_2.smul _ _ hls] at hm
  obtain ⟨m1, double_poly_map, implication_chain_7⟩ := h_sub_ne_zero L Ω F t hB hg ρ r E η ξ hE (_ + _) n d hz hadm fun b => by
    obtain ⟨z, μ, 𝒱, ⟨m, m', p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩, primrec2_const_second⟩ := (hG b).2
    refine ⟨_, μ, 𝒱, ?_, primrec2_const_second⟩
    have := hl b m m' (fun v frame_derivative_formula => p1 v ((hball b v).1 frame_derivative_formula)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) two_pow_le_ack_three
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_left (show z ≤ (y b - χ * lift_scale_factor ν E.Ξ b) / 3 by linarith) (sq_nonneg (N : ℝ))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨h_witness_54, P, G, G', Ψ, hS⟩ := eval_sum_result_2 L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n N d d' hN hA' (fun b => (hG b).1)
    _ π κ' ν' hν' (fun b v frame_derivative_formula => (hle b v).trans ((hball b v).2 frame_derivative_formula)) hκ' imaginary_part_lower
  have hU := o.vert L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d (_ + _) 0 hadm hz h_witness_54 m1 double_poly_map implication_chain_7
  obtain ⟨r1, r2, real_inequality_convexity, -⟩ := hR K
  have valuation_bound_submodule_2 : (0 : ℚ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℚ) ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one valuation_bound_submodule_2]
    exact_mod_cast hN
  have q0 : ∀ q : ℚ, 0 ≤ q → modular_form_existence_property (q • ef K t) := fun q hq => real_inequality_convexity q _ hq (r1 _ _)
  have q_bracket_bound : modular_form_existence_property (sigma_embedding_t_component t K E + (E.k / 3 : ℚ) • ef K t) := by
    convert real_inequality_convexity (1 / 3) _ (by norm_num) (r1 _ (algebraMap F K ∘ fun q : E.l => q.1)) using 1
    rw [sigma_embedding_t_component]
    module
  have pm_identity : modular_form_existence_property (sigma_embedding_s_component K d - (1 / N : ℚ) • sigma_embedding_combined t K E d + (sigma_embedding_t_component t K E + (E.k / 3 : ℚ) • ef K t)) := by
    convert r2 _ _ (real_inequality_convexity _ _ hN1 (r2 (sigma_embedding_s_component K d) _ (r1 _ _) q_bracket_bound)) (real_inequality_convexity (1 / N) _ (by positivity)
      (r2 _ _ (r1 _ (algebraMap F K ∘ fun i : d => i.1.g.2)) (q0 (E.k / 3) (by positivity)))) using 1
    rw [sigma_embedding_combined]
    module
  obtain ⟨H, H', D', e, hS', hsub⟩ := hd_one_one L Ω _ t _ hB hK A A' hA _ κ' ν' P G G' Ψ N _ _ _ _ hS q_bracket_bound pm_identity
  have approx_construction := (h12 L Ω _ t _ hB hK B hI).1
  have term_yadlve : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P H _ _ _ hS' B
    ((1 / 3 * step_mean y + -χ / 3 * step_mean (lift_scale_factor ν E.Ξ)) / finrank Ω⟮E.X.x⟯ F) H' _ hI
    ⟨?_, hU.h_bilinear_nonneg_2, hU.d_dx2, hU.fL, hU.bounded_element_submodule, by simp [hU.main_upper_bound_expression], ?_, by simp [hU.matrix_factorization_inductive], ?_⟩
    (approx_construction _ (r2 _ _ pm_identity (q0 e (by positivity)))) hsub hst
  · obtain ⟨-, -, e2⟩ := o.valuation_bounds_3 L Ω F t hB hg ρ r E η ξ hE _ hK B hI
    have eval_one_neg_three_sum_twelve := o.valuation_power_bounds_5 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
    have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
    have eval_one_plus_three_sum_twelve := mul_le_mul_of_nonneg_left e1 hn'.le
    rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne'] at eval_one_plus_three_sum_twelve
    have eval_zero_neg_poly_eq_t_minus_three_sq := mul_le_mul_of_nonneg_right total_coeff_degree hχ.le
    rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at eval_zero_neg_poly_eq_t_minus_three_sq
    linarith
  · convert approx_construction _ (r2 _ _ (r2 (sigma_embedding_s_component K d) _ (r1 _ _) q_bracket_bound) (q0 e (by positivity))) using 1
    module
  · have := hU.polynomial_automorphism_dynamics
    simp only [Nat.cast_zero, zero_smul, add_zero] at this
    simp [this, hU.matrix_factorization_inductive, hU.main_upper_bound_expression]
  · have := hU.commutation_relation_with_lifting
    rw [hm] at this
    have e : B ((1 / N : ℚ) • sigma_embedding_combined t K E d) ((1 / N : ℚ) • sigma_embedding_combined t K E d) = B (sigma_embedding_combined t K E d) (sigma_embedding_combined t K E d) / N ^ 2 := by
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]
      push_cast
      ring
    rw [e, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    ring

theorem core_conjunction (valuation_sum_nonzero_identity : nonzero_valuation_sum_identity_conditional) (degree_injection_base_existence : degree_injection_implies_base_existence) (main_result_prop_a_implies_f : prop_a_implies_f) (trivial_proposition_holds_integral_section_main : three_hypotheses_to_independent_valuations)
    (alias_lift_main_theorem : lift_from_setup_hypotheses) (main_degree_injection_decomposition_result : degree_injection_with_separation_implies_decomposition) (main_result_prop_b_integral_section_main : prop_a_degree_injection_implies_specialization_condition) (prop_c_holds_integral_section_main : prop_b_degree_injection_implies_base_case_condition)
    (secondary_degree_injection_valuation_bound_result : prop_c_degree_injection_and_specialization_implies_valuation_bound) (degree_injection_implies_prop_e : prop_d_degree_injection_implies_sum_bound) (integral_section_main_theorem : prop_e_degree_injection_implies_measure_existence) (instance_extended_scheme_cofinal_bounds_3 : extended_scheme_implies_holomorphic_change)
    (opaque_implication_of_two_conditions_holds : implication_from_to) (implication_to_holds_extended_scheme_cofinal_bounds : extended_scheme_implies_derivation_subset_monotone) (opaque_theorem_8 : implies_bounded_lifting) (extended_scheme_valuation_compatibility : extended_scheme_hyperelliptic_implication_prop) (prop_implication_chain : implies_fg_condition)
    (main_result_b : main_number_theoretic_result) (main_result_c : long_chain_implies_uniform_derivation_witness) (main_result_a : valuation_transfer_implication_chain) (inter_section_prop_j_h_k : prop_j_h_k) (prop_imp_chain_i_holds : braid_monodromy_implication_chain)
    (prop_b_holds_integral_section_main : representable_as_sum) (main_result_inter_section_integral_section_main : base_and_condition_implies_result) (degree_injection_implies_bounded_matrix_bound_integral_section_main_3 : degree_injection_implies_bounded_matrix_bound_integral_section_main_2) (implication_chain_e_result : multidegree_valuation) :
    valuation_frame_bundle → existence_of_bilinear_form_scheme_height_bounds → existence_of_module_approximation → main_inequality_scheme_height_bounds → main_conjecture_statement_scheme_height_bounds_2 := fun o it pointwise_eq_of_set_family sigma_fst_is_nat_fn =>
  merge_two_families o it (main_result_b o (valuation_sum_nonzero_identity o) (main_conclusion_from_eleven_hypotheses_integral_section_main o (degree_injection_base_existence o) (main_result_prop_a_implies_f o) (main_degree_injection_decomposition_result o (trivial_proposition_holds_integral_section_main o) (alias_lift_main_theorem o))
    (prop_c_holds_integral_section_main o) (secondary_degree_injection_valuation_bound_result o (main_result_prop_b_integral_section_main o)) (degree_injection_implies_prop_e o) (integral_section_main_theorem o) (instance_extended_scheme_cofinal_bounds_3 o)) (opaque_implication_of_two_conditions_holds o))
    (main_result_c o (opaque_implication_of_two_conditions_holds o) (implication_to_holds_extended_scheme_cofinal_bounds o) (opaque_theorem_8 o) (extended_scheme_valuation_compatibility o) (prop_implication_chain o)) (main_result_a o) (inter_section_prop_j_h_k o) prop_imp_chain_i_holds
    (main_result_inter_section_integral_section_main o prop_imp_chain_i_holds prop_b_holds_integral_section_main) (degree_injection_implies_bounded_matrix_bound_integral_section_main_3 o) (implication_chain_e_result o pointwise_eq_of_set_family sigma_fst_is_nat_fn (degree_injection_implies_bounded_matrix_bound_integral_section_main_3 o))

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
