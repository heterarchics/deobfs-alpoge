import Proofs.analytic_bound_iteration

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.transcendental_witness
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.Z.transcendental_witness Matrix Complex MvPolynomial Filter Topology Metric almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up image_density_property)
variable {s : ℕ} {w : algebraic_element s} {D : data_bundle_almost_complex_lattice_automorphic} {c : chart_data_structure D} {k : ℕ}
section
variable {G x y z t u v j R : ℕ}
lemma degree_triple (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) : x + y + z * t ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul c d, Nat.zero_le (G ^ 3)]
lemma sum_cubic_bound (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + z ≤ (G + 3) ^ 3 := by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]
lemma shift_two (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : 2 * (x * (1 + 2 * y) + z) ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]
lemma square_cubic_bound (a : x ≤ G) : 8 * x ^ 2 ≤ (G + 3) ^ 3 := by nlinarith [Nat.pow_le_pow_left a 2, Nat.zero_le (G ^ 3)]
lemma triple_product_cubic_bound (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) (e : u ≤ G) : x * y * z + t + u * z ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul a b) c, Nat.mul_le_mul e c]
lemma product_bound_cubic_analytic_iteration_bounds (a : x ≤ G + 3) (b : y ≤ G) (c : z ≤ G) : x * (y * z) ≤ (G + 3) ^ 3 :=
  (Nat.mul_le_mul a (Nat.mul_le_mul (b.trans le_self_add) (c.trans le_self_add))).trans_eq (pow_three _).symm
lemma combined_param (h : x ≤ (A j R + 3) ^ 3) : x ≤ A (j + 1) R := (trace_nilpotency_bound h).trans_eq (tower_law_A j R).symm
lemma shift_le_x {k : ℕ} (h : x ≤ A j y) (l : y ≤ A k R) : x ≤ A (j + k) R := h.trans ((ackermann_monotone_in_level j l).trans_eq (tower_additivity j k R))
lemma cast_vec_to_field {F : ℕ → ℕ} (g : fast_growing_structure F) (h : x ≤ (F^[j] R + 3) ^ 3) : x ≤ F^[j + 1] R := iterate_bound_step_independence_tower g ((trace_nilpotency_bound h).trans (ackermann_level_ordering (by omega) _))
end
attribute [local irreducible] A
lemma rational_num_bound {F : ℕ → ℕ} (g : fast_growing_structure F) {R X n s ρ m k e e₁ τ : ℕ} (hn : n ≤ R) (hs : s ≤ R) (hk : k ≤ R) (he : e ≤ R) (hτ : τ ≤ R) (hρ : ρ ≤ A 1 n)
    (hm : m ≤ A 1 (s + ρ)) (h1 : e₁ ≤ A 2 (s + ρ + n)) {q e' : ℕ} (hq : q + e' ≤ F^[3] (R + ρ + e₁ * (k * (1 + 2 * τ) + e))) :
    F (R + q) ≤ F^[9] R ∧ ∀ j, j ≤ 8 * (2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) ^ 2 →
      m * (2 * (k * (1 + 2 * τ) + e)) * j + ρ + e' * j ≤ F^[9] (R + X) := by
  have a1 : ρ ≤ A 1 R := hρ.trans (ackermann_monotone_in_level 1 hn)
  have a2 : s + ρ + n ≤ A 2 R := combined_param (sum_cubic_bound (hs.trans (bound_A_monotone 1 R)) a1 (hn.trans (bound_A_monotone 1 R)))
  have a_le_t_minus_invR_times_J_with_Q : m ≤ A 3 R := shift_le_x hm (le_self_add.trans a2)
  have ackermann_bound_by_A : 2 * (k * (1 + 2 * τ) + e) ≤ A 1 R := trace_nilpotency_bound (shift_two hk hτ he)
  have iterate_ack_four_le_ack_six : A 1 R ≤ A 4 R := ackermann_level_ordering (by omega) R
  have a7 : q + e' ≤ F^[4] R := hq.trans (g.mono.iterate 3 ((combined_param (degree_triple (bound_A_monotone 4 R) (a1.trans iterate_ack_four_le_ack_six) (shift_le_x h1 a2)
    (((Nat.le_mul_of_pos_left _ two_pos).trans ackermann_bound_by_A).trans iterate_ack_four_le_ack_six))).trans (iterate_bound_by_F_independence_tower g (by omega) R)))
  refine ⟨(g.mono (cast_vec_to_field g (sum_cubic_bound (iterate_monotone_in_steps g (Nat.zero_le 4) R) (le_self_add.trans a7) (Nat.zero_le _)))).trans
    ((Function.iterate_succ_apply' F 5 R).ge.trans (iterate_monotone_in_steps g (by omega) R)), fun j hj => ?_⟩
  have y : ∀ j, R ≤ A j (R + X) := fun j => le_self_add.trans (bound_A_monotone j _)
  have k_leq_R_bound : (X + 2) * (R * (X + 2) ^ R) ≤ A 2 (R + X) :=
    combined_param (product_bound_cubic_analytic_iteration_bounds (Nat.add_le_add (le_add_self.trans (bound_A_monotone 1 _)) (by omega)) (y 1) (nat_poly_bound_growth_bound_predicates (by omega) (by omega)))
  have block_matrix_assembly : 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R ≤ A 4 (R + X) := (mul_assoc _ _ _).trans_le (combined_param (product_bound_cubic_analytic_iteration_bounds (by omega) (y 3)
    ((nat_poly_bound_growth_bound_predicates (k_leq_R_bound.trans le_self_add) ((y 2).trans le_self_add)).trans_eq (tower_law_A 2 _).symm)))
  have up : ∀ {a j}, j ≤ 9 → a ≤ A j (R + X) → a ≤ F^[4] (R + X) := fun h l => l.trans ((iterate_bound_by_F_independence_tower g h _).trans (iterate_monotone_in_steps (j := 1) g (by omega) _))
  exact (cast_vec_to_field g (triple_product_cubic_bound (up (by omega) (a_le_t_minus_invR_times_J_with_Q.trans (ackermann_monotone_in_level 3 le_self_add))) (up (by omega) (ackermann_bound_by_A.trans (ackermann_monotone_in_level 1 le_self_add)))
    (up (by omega) (hj.trans (combined_param (square_cubic_bound block_matrix_assembly)))) (up (by omega) (a1.trans (ackermann_monotone_in_level 1 le_self_add)))
    (le_add_self.trans (a7.trans (g.mono.iterate 4 le_self_add))))).trans (iterate_monotone_in_steps g (by omega) _)

theorem pair_compat (product_height : group_action_analytic_solution.m_property) (cn : image_density_property) (norm_determinant_invariance_under_action : polynomial_growth_in_theta) (complement_mul_mu : strong_lift_property) (main_result_placeholder_analytic_dependence_and_polynomial_lifts : analytic_dependence_on_tube) (tag_of : subring_containment_property) : main_theorem_hypotheses_to_conclusion := by
  intro pow wn omega_matrix_def tb cons_vector_def D C c F R to_onnf_abbrev compact_in_large_ball p₁ hp₁ c₁ s X I n₁ span_of_bilinear_pair h_witness_17
  obtain ⟨-, sz, k, nat_abs_le_sup, theta_specialization⟩ := compact_in_large_ball.sz
  have ex : ∀ {p}, p ∈ D.X → C.θ 3 p c₁ ≠ 0 → analytic_set_structure (proportional_entries_from (C.θ 3) c₁ p) I → ∀ {M a} {𝒜 : Fin (a + 1) → sq_matrix D.n ℚ}, filtration_pair M 𝒜 → 𝒜 0 = 1 →
      ∃ c₀, C.θ M p c₀ ≠ 0 ∧ ∃ β z, AnalyticAt ℂ β (proportional_entries_from (C.θ 3) c₁ p ∘ I) ∧ morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β (proportional_entries_from (C.θ 3) c₁ p ∘ I) ∧
        special_point_condition c (C.θ 3) c₁ p I z := fun {p} hp p1 bas {M a 𝒜} L mem_A_zero_iff => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((base_instance_from_chart L C).model.ne p hp)
    have b : analytic_set_structure (inv_sq C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [analytic_set_structure, show (inv_sq C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (embedding_composition_identity_analytic_sections_and_group_actions mem_A_zero_iff c₁ p)]
      exact ⟨bas.1, fun j => ((tag_of D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, f_i_nonzero, hf⟩ := almost_complex_lattice_automorphic.Z.A.main_result s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ eta_in_zariski_closure f_i_nonzero
    obtain ⟨e, z, l, r⟩ := section_existence_from_embedding (c := c) complement_mul_mu tag_of L mem_A_zero_iff hp p0 h (v.self_of_nhds eta_in_zariski_closure).symm
    rw [e] at h l
    exact ⟨c₀, p0, β, z, h.1, l, r⟩
  obtain ⟨_, _, _, l1, -⟩ := compact_in_large_ball.fin 1 one_pos
  obtain ⟨-, -, -, z, -, -, commutator_x⟩ := ex hp₁ n₁ h_witness_17 l1.lv.1 l1.lv.2
  obtain ⟨v1, v2, -⟩ := c.bij.2 p₁ hp₁
  have matrix_int_cast : z (proportional_entries_from (C.θ 3) c₁ p₁ ∘ I) ∈ c.Ω := commutator_x.2.1 ▸ v1
  obtain ⟨U, top_divides_y0, h_alg_dependence, bounded_of_succ⟩ := main_result_placeholder_analytic_dependence_and_polynomial_lifts D 3 _ _ _ three_pos dvd_rfl (card_le_two_pow_T C) c s _ I z c₁ p₁ hp₁ h_witness_17 commutator_x.1 commutator_x.2.1 n₁ commutator_x.2.2
  obtain ⟨ρ, hρ, g, ind, tb⟩ := tb D c U p₁ top_divides_y0
  have good : ∀ᶠ w in 𝓝 (proportional_entries_from (C.θ 3) c₁ p₁ ∘ I), AnalyticAt ℂ z w ∧ z w ∈ c.Ω ∧ (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.shifted_set U p₁) ∧
      poly_degree_bound_structure (proportional_entries_from (C.θ 3) c₁ p₁) I (fun w => proportional_entries_from (C.θ 3) c₁ (c.pt (z w))) w ∧ C.θ 3 (c.pt (z w)) c₁ ≠ 0 ∧ ‖c.pt (z w)‖ ≤ X + 1 :=
    commutator_x.1.eventually_analyticAt.and ((commutator_x.1.continuousAt.eventually (c.op.1.mem_nhds matrix_int_cast)).and (h_alg_dependence.eventually_nhds.and (commutator_x.2.2.ev.and
      (((analytic_composition_with_chart product_height ((card_le_two_pow_T C).jet_implies c₁) commutator_x.1 matrix_int_cast).continuousAt.eventually_ne (by simpa only [commutator_x.2.1, v2] using n₁)).and
        (((c.analytic.1 _ matrix_int_cast).continuousAt.comp commutator_x.1.continuousAt).norm.eventually_le_const (by
          simpa only [Function.comp_apply, commutator_x.2.1, v2] using span_of_bilinear_pair.trans_lt (lt_add_one _)))))))
  obtain ⟨q₀, ⟨ρ', σ, P, w_is_grade_zero⟩, int_vec_to_rat⟩ := ((wn s c.N ρ (fun a w => D.twisted_determinant (g a) (c.pt (z w))) z _
    (fun a => analytic_composition_with_chart product_height (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn _) commutator_x.1 matrix_int_cast) commutator_x.1 (section_fderiv_injective product_height (card_le_two_pow_T C) hp₁ n₁ commutator_x) fun b h => ind b (bounded_of_succ ρ g b h)).and_eventually
      good.eventually_nhds).exists
  obtain ⟨w, ⟨⟨complex_norm_bound, matrix_int_cast, h_alg_dependence, sc, p1, span_of_pair⟩, w_is_grade_zero⟩, semiconj_submodule⟩ := den h_witness_17.1 (int_vec_to_rat.and ((sum_family_analytic_at analyticAt_const
    (analytic_at_section_map_analytic_sections_and_group_actions (g := g) (P := P) (σ := σ) product_height cn int_vec_to_rat.self_of_nhds.1 int_vec_to_rat.self_of_nhds.2.1)).continuousAt.eventually_ne w_is_grade_zero))
  obtain ⟨p, term_soudpy⟩ : ∃ p, c.pt (z w) = p := ⟨_, rfl⟩
  obtain ⟨one_le_y_x, embed_torsion⟩ := sc.2.self_of_nhds
  have hp := pt_maps_omega_to_X matrix_int_cast
  have z_in_valuation_subring := (c.bij.1 _ matrix_int_cast).2.symm
  have w_is := h_alg_dependence.self_of_nhds
  beta_reduce at one_le_y_x embed_torsion
  rw [term_soudpy] at one_le_y_x embed_torsion hp z_in_valuation_subring w_is p1 span_of_pair
  subst embed_torsion
  obtain ⟨y2, bas⟩ := gen h_witness_17 one_le_y_x semiconj_submodule
  have re := rel_scaled_via_approx one_le_y_x y2
  have commutator_x : special_point_condition c (C.θ 3) c₁ p I z := ⟨complex_norm_bound, z_in_valuation_subring, by rw [poly_degree_bound_structure, local_index_type, re]; exact sc⟩
  have h_finset_exists : D.shifted_set U p₁ = D.shifted_set U p := Set.ext fun y => and_congr_right fun _ =>
    ⟨fun h => sub_sub_sub_cancel_right y p p₁ ▸ sub_mem h w_is.2, fun h => sub_add_sub_cancel y p p₁ ▸ add_mem h w_is.2⟩
  obtain ⟨C₁, e₁, h1, tb⟩ := tb p w_is s ρ ρ' σ P
  rw [h_finset_exists] at tb h_alg_dependence
  obtain ⟨T, hT, t0⟩ := (card_le_two_pow_T C).model.Z_F_family p hp
  obtain ⟨e, he, u₀, trace_zero_sl2_subalgebra, hs, hu⟩ := compact_in_large_ball.mul
  obtain ⟨m, hm, omega_matrix_def⟩ := omega_matrix_def s ρ
  obtain ⟨q, e', C', q0, hq, cons_vector_def⟩ := cons_vector_def D C c F R to_onnf_abbrev compact_in_large_ball _ (c.bij.2 p hp).1 ρ (e₁ * (k * (1 + 2 * T.card) + e))
  have K := bound_composed (c₁ := c₁) product_height cn (card_le_two_pow_T C) hp hT omega_matrix_def tb cons_vector_def
  obtain ⟨n1, shift_two⟩ := rational_num_bound (X := X) to_onnf_abbrev (le_self_add.trans sz) (by
    simpa using (Fintype.card_le_of_injective I (.of_comp semiconj_submodule.injective)).trans ((Fintype.card_fin _).trans_le (le_add_self.trans sz)))
    nat_abs_le_sup he ((card_finset_fin_le T).trans (le_add_self.trans sz)) hρ hm h1 hq
  obtain ⟨u, J⟩ := three_p_pow_j_pos cn norm_determinant_invariance_under_action theta_specialization trace_zero_sl2_subalgebra hu (1 + 2 * T.card) (|C₁| ^ (k * (1 + 2 * T.card) + e) * |C'|) (by positivity)
  generalize |C₁| ^ (k * (1 + 2 * T.card) + e) * |C'| = C₀, 2 * (k * (1 + 2 * T.card) + e) = n at K J shift_two
  obtain ⟨M, a, 𝒜, structure_factorization_bound, block_to_move_alt⟩ := compact_in_large_ball.fin q q0
  obtain ⟨L, mem_A_zero_iff⟩ := structure_factorization_bound.lv
  obtain ⟨c₀, p0, β, z', h, l, b⟩ := ex hp p1 bas L mem_A_zero_iff
  have f1 := theta_product_local_constancy (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have joint_condition_transfer := fun z' (b : special_point_condition c (C.θ 3) c₁ p I z') γ => function_respects_germ_equality (W := D.shifted_set U p) f1
    ((section_local_uniqueness almost_complex_lattice_automorphic.Z.A.main_result complement_mul_mu (card_le_two_pow_T C) hp p1 bas commutator_x b).fun_comp fun v => c.cd (multiplicative_action_instance γ (c.pt v)))
  have smul_zero_is_zero : ∀ z', special_point_condition c (C.θ 3) c₁ p I z' → c.pt (z' (proportional_entries_from (C.θ 3) c₁ p ∘ I)) = p := fun z' b => b.2.1 ▸ (c.bij.2 p hp).2.1
  obtain ⟨_, _, gp, -⟩ := (cn D).2.2.2.2
  have mu : ∀ δ ∈ D.tag_of M, ∀ y ∈ D.X, inner_product_of_Z_up D y ^ e * ‖(D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D δ) y)⁻¹ ^ (2 * e)‖ = inner_product_of_Z_up D (multiplicative_action_instance δ y) ^ e := fun δ d y o => by
    obtain ⟨ring_int_embedding, -, delta_x_expansion_sum⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn (covering_condition_weight_decomposition_proximity.gamma_in_level3_implies_L_property d) o
    rw [← delta_x_expansion_sum, norm_pow, norm_inv, pow_mul, ← mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 ring_int_embedding), one_pow, mul_one]
  have inj : Function.Injective fun γ : D.tag_of M => (⟨γ, set_antitone_in_M (scaled_cardinality L) γ.2⟩ : D.tag_of 3) := fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have g_at_base := fun γ : D.tag_of M => pow_pos (gp _ (scaled_sum_in_lattice γ.2 hp)).1 e
  have s1 := (trace_zero_sl2_subalgebra.comp_injective inj).hasSum.mul_left ((1 + ‖p‖) ^ e)
  have s2 := Summable.of_nonneg_of_le (fun γ => (g_at_base γ).le) (fun γ => hu p hp ⟨γ, set_antitone_in_M (scaled_cardinality L) γ.2⟩) s1.summable
  obtain ⟨x, x1, symplectic_block_from_XZ⟩ := analytic_coefficient_bound_analytic_sections_and_group_actions h ρ
  obtain ⟨δ, j, hj, nz⟩ := real_cast_bound_at_level pow (a := fun γ : D.tag_of M => cutoff_function_def c (D.shifted_set U p) (combined_map_def (C.θ 3) g P σ T c₁ n) (lift_vector_action c γ z) (proportional_entries_from (C.θ 3) c₁ p ∘ I))
    (μ := fun δ γ => (D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D δ⁻¹.1) (multiplicative_action_instance γ.1 p))⁻¹ ^ (2 * e)) (B := x ^ e' * (C₀ * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) p))
    (S := 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) g_at_base (fun γ => by
      have := slice_u K J.1 L mem_A_zero_iff block_to_move_alt l (A := constant_direction_field s) analyticAt_const x1 (fun j _ => symplectic_block_from_XZ.self_of_nhds j) c₁ γ.2
      rw [← l.self_of_nhds.2.2.2, show inv_sq C M 𝒜 c₀ _ _ = _ from congrFun (embedding_composition_identity_analytic_sections_and_group_actions mem_A_zero_iff c₁ _) c₁, smul_zero_is_zero z' b, proportional_entries_from, div_self p1,
        show of (constant_direction_field s _) = 1 from Matrix.ext fun a b => by simp [constant_direction_field, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
        one_mul, mul_one, weight_function_invariance_analytic_sections_and_group_actions cn (card_le_two_pow_T C) theta_specialization (set_antitone_in_M (scaled_cardinality L) γ.2) hp, ← mul_assoc] at this
      exact (congrArg norm (joint_condition_transfer z' b γ).symm).trans_le this) (by
      beta_reduce
      rw [function_respects_germ_equality (z := lift_vector_action c (1 : D.tag_of M) z) (z' := z) f1 ((complex_norm_bound.continuousAt.eventually (c.op.1.mem_nhds matrix_int_cast)).mono fun w h =>
        (congrArg c.cd (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one _)).trans (c.bij.1 _ h).2), cutoff_function_def, if_pos h_alg_dependence, combined_map_def, term_soudpy]
      exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n w_is_grade_zero))
    (fun δ γ => (mu _ δ⁻¹.2 _ (scaled_sum_in_lattice γ.2 hp)).trans (by rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2]; rfl)) s2 (by
      have u0 : ∀ γ, 0 ≤ u₀ γ := fun γ => nonneg_of_mul_nonneg_right ((pow_nonneg (norm_nonneg _) e).trans (hu p hp γ)) (by positivity)
      have c1 := (hasSum_le (fun γ : D.tag_of M => hu p hp ⟨γ, set_antitone_in_M (scaled_cardinality L) γ.2⟩) s2.hasSum s1).trans
        (mul_le_mul_of_nonneg_left ((tsum_comp_le_tsum_of_inj trace_zero_sl2_subalgebra u0 inj).trans hs) (by positivity))
      have c2 : 1 + ‖p‖ ≤ X + 2 := by linarith
      have abs_le_one_cases := (gp p hp).1.le
      have main_result_step_three : (1 + ‖p‖) * 1 ≤ (X + 2) * (R * (X + 2) ^ R * inner_product_of_Z_up D p) := mul_le_mul c2 ((compact_in_large_ball.con p hp).1.trans (by gcongr)) one_pos.le
        (by positivity)
      have linear_bound_coefficient := (pow_le_pow_right₀ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 p) he).trans (pow_le_pow_left₀ (by positivity) ((mul_one _).ge.trans main_result_step_three) R)
      rw [← mul_assoc, mul_pow] at linear_bound_coefficient
      have main_result_final := linear_bound_coefficient.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one abs_le_one_cases (gp p hp).2.1 he) (by positivity))
      rw [show multiplicative_action_instance (1 : D.tag_of M).1 p = p from matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one p]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right main_result_final (Nat.cast_nonneg (α := ℝ) R)])
  obtain ⟨J', bound_iterated⟩ := preservation_of_dominated_bound_under_translation J ⟨_, set_antitone_in_M (scaled_cardinality L) δ⁻¹.2⟩ (pow_nonneg (tsum_nonneg J.2.2.1) j)
  refine ⟨p, hp, p1, re, M, a, 𝒜, c₀, structure_factorization_bound.mono n1, p0, nonvanishing_series_implies_property (power_bound_propagation K (ν := fun y => (D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D δ⁻¹.1) y)⁻¹ ^ (2 * e))
    (Ψ₁ := fun y => C₀ * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) (multiplicative_action_instance δ⁻¹.1 y) * inner_product_of_Z_up D (multiplicative_action_instance δ⁻¹.1 y) ^ e) (fun y o =>
    ⟨?_, J.1 _, bound_iterated y o⟩) j) J' L mem_A_zero_iff block_to_move_alt p1 (shift_two _ hj) complement_mul_mu tag_of hp p0 (fun z z' w e => by rw [f1 z z' w e, e.self_of_nhds])
    (fun z w a o => ((analytic_at_truncated_series product_height cn (card_le_two_pow_T C) n z w a o).mul (((analytic_composition_with_chart product_height (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn _) a o).inv
      (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn (covering_condition_weight_decomposition_proximity.gamma_in_level3_implies_L_property δ⁻¹.2) (pt_maps_omega_to_X o)).1).pow _)).pow _) fun z' b' => (tsum_congr fun γ : D.tag_of M => ?_).trans_ne nz⟩
  · rw [mul_assoc, mu _ δ⁻¹.2 y o, weight_function_invariance_analytic_sections_and_group_actions cn (card_le_two_pow_T C) theta_specialization (set_antitone_in_M (scaled_cardinality L) δ⁻¹.2) o]
  · refine Eq.trans ?_ (congrArg (fun t => (t * _) ^ (j + 1)) (joint_condition_transfer z' b' γ))
    change cutoff_function_def _ _ _ (lift_vector_action c γ z') _ = (cutoff_function_def _ _ _ (lift_vector_action c γ z') _ * _) ^ _
    unfold cutoff_function_def
    split_ifs
    · beta_reduce
      rw [(lifted_action_preserves_omega γ.2 (b'.2.1 ▸ (c.bij.2 p hp).1)).2, smul_zero_is_zero z' b']
    · rw [zero_mul, zero_pow j.succ_ne_zero]
end fast_growing_bounds_algebraic.Z.transcendental_witness
