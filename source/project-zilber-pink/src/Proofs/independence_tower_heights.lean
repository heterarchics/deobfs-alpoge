import Proofs.algebraic_independence_tower
import Proofs.log_height_diophantine_bounds
import Proofs.analytic_weight_functions

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.Z
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.Z.OpSubgroupStructure MvPolynomial
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal proportional_entries_from)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation normalized_log_discriminant_height_bounds_and_theta_series_approximation)
open Module (finrank)
theorem multivariate_polynomial_degree_bound_independence_tower {κ ι : Type} [Fintype κ] {R : ℕ} (b : growth_param_conditions R) (n : Fintype.card κ ≤ R) (e : ι → κ) {T : Finset ι} (c : T.card ≤ R) :
    analytic_path_structure (A 1 R) (∏ j ∈ T, X (e j) : MvPolynomial κ ℂ) := mv_poly_pred_monotone (tower_exp_and_integral_bounds.product_card_bound_analytic_combinatorics n c fun _ _ => tower_exp_and_integral_bounds.variable_satisfies (K.P.iterate_R_ge_two b) _) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k b)
theorem nonvanishing_product_preservation {κ α : Type} {θ : α → κ → ℂ} {p c} {T : Finset κ} (t : ∏ j ∈ T, θ p j ≠ 0) (n : θ p c ≠ 0) : ∏ j ∈ T, proportional_entries_from θ c p j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j m => div_ne_zero (Finset.prod_ne_zero_iff.1 t j m) n
theorem lower_bound_on_sum_independence_tower {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 T p c} {B : ℝ} (m : T ∈ 𝒯) (n : θ p c ≠ 0)
    (t : ∏ j ∈ T, proportional_entries_from θ c p j ≠ 0) (h : ∀ j, ‖proportional_entries_from θ c p j‖ ≤ B) (h' : ‖(∏ j ∈ T, proportional_entries_from θ c p j)⁻¹‖ ≤ B) :
    1 ≤ B ^ (T.card + 1) * product_norm_ratio_sum D θ 𝒯 p := by
  have n0 := norm_pos_iff.2 n
  have n1 := n0.trans_le (norm_le_pi_norm _ c)
  have e_base_sequence := (norm_nonneg _).trans h'
  have a : ‖θ p‖ ≤ B * ‖θ p c‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (div_le_iff₀ n0).1 ((norm_div _ _).ge.trans (h j))
  have b : ‖∏ j ∈ T, proportional_entries_from θ c p j‖ ≤ B ^ T.card * ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖ := by
    rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr with j
    rw [proportional_entries_from, norm_div, ← mul_div_assoc, div_le_div_iff₀ n0 n1]
    nlinarith [mul_le_mul_of_nonneg_left a (norm_nonneg (θ p j))]
  rw [← norm_one (α := ℂ), ← inv_mul_cancel₀ t, norm_mul, pow_succ', mul_assoc]
  exact mul_le_mul h' (b.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun T => ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖)
    (fun _ _ => by positivity) m) (by positivity))) (norm_nonneg _) e_base_sequence
theorem last_active_index {h l r : ℝ} {a b c d : ℕ} (height_zero_real : 0 ≤ r) (h1 : h ≤ a * l) (h2 : l ≤ (d + 2) ^ b * (r + 1)) (e : a + b + 1 ≤ c) :
    h * d ≤ (d + 2) ^ c * (r + 1) := by
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have a1 : (a : ℝ) ≤ (d + 2) ^ a := by exact_mod_cast (Nat.lt_pow_self (by omega)).le
  have := mul_le_mul ((h1.trans (mul_le_mul_of_nonneg_left h2 a.cast_nonneg)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
    (show (d : ℝ) ≤ d + 2 by linarith) d0 (by positivity)
  exact (this.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) e) (by positivity))
theorem identity_map_ofReal {x y z G : ℕ} (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + 1 ≤ A 1 G ∧ x * y ≤ A 1 G ∧ x + (y + 1) * (z * z) ≤ A 1 G :=
  ⟨trace_nilpotency_bound (by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]), trace_nilpotency_bound (by nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]),
    trace_nilpotency_bound (by nlinarith [Nat.mul_le_mul c c, Nat.mul_le_mul b (Nat.mul_le_mul c c)])⟩
theorem lambda_product_bound {F : ℕ → ℕ} (g : fast_growing_structure F) {R i : ℕ} (h : i ≤ 2 ^ R) : F^[25] ((F^[60])^[i] (F^[9] R)) ≤ one_le_pow_2 (iterate_99 F) R := by
  have : 2 ^ R ≤ iterate_99 F R := (nat_poly_bound_growth_bound_predicates (by omega) (by omega)).trans ((iterate_bound_by_F_independence_tower g (by omega) R).trans (iterate_monotone_in_steps (j := 1) g (by omega) R))
  have := @Nat.one_le_two_pow R
  rw [one_le_pow_2, ← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  exact (iterate_monotone_in_steps g (by omega) R).trans_eq (congrFun (Function.iterate_mul F 99 _) R)
attribute [local irreducible] A
theorem weight_function_sieve_bilinear_intersection_axioms (tag_of : subring_containment_property) (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) (l_fixes_vector_c : bilinear_form_shift_operator.uniform_scaling_bound) : main_implication_independence_tower := by
  intro approximation_main_estimate polynomial_factorization_with_bezout_opaque scaled_sum_in_span opaque_composition_claim property_C_monotone analytic_function_constant_on_lifts plus group_property_G cardinality_bound_union_of_parts_analytic_combinatorics D C c F R g compact_in_large_ball
  classical
  refine ⟨_, le_rfl, fun y k _ r hi hr => ?_⟩
  obtain ⟨h_block_diag_support, sz, -⟩ := compact_in_large_ball.sz
  obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne y hi.1)
  obtain ⟨i, hi', s, I, η, pre, witt_index_inl, ind⟩ := approximation_main_estimate _ (proportional_entries_from (C.θ 3) c₁ y) F^[60] (F^[9] R) (delta_pow_lower_bound h_block_diag_support (iterate_monotone_in_steps g (Nat.zero_le 9) R))
    (fun j => IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hi.2.2.2 j c₁⟩ : k)))
    fun n => (iterate_bound_by_F_independence_tower g (by omega) n).trans (iterate_monotone_in_steps (j := 1) g (by omega) n)
  have nat_matrix_to_real : Fintype.card (Fin (C.r 3)) ≤ R := (Fintype.card_fin _).trans_le (le_add_self.trans sz)
  have fin := lambda_product_bound g (hi'.trans (Nat.pow_le_pow_right two_pos nat_matrix_to_real))
  have h_iterate_bound_7 : F^[9] R ≤ (F^[60])^[i] (F^[9] R) := Function.id_le_iterate_of_id_le (iterate_monotone_in_steps g (Nat.zero_le 60)) i _
  rw [Function.iterate_succ_apply'] at ind
  generalize (F^[60])^[i] (F^[9] R) = Y at pre ind fin h_iterate_bound_7
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, F^[j] Y = G j := ⟨_, fun _ => rfl⟩
  have up : ∀ {i j}, i ≤ j → G i ≤ G j := fun h => by rw [← hG, ← hG]; exact iterate_monotone_in_steps g h Y
  have st : ∀ t {k} j {l}, k ≤ 9 * t → t + j ≤ l → A k (G j) ≤ G l := fun t k j l h h' =>
    le_trans (by rw [← hG, ← hG]; exact a_k_r_le_f_r_small_k g t j Y h) (up h')
  have covering_property_fast_growing_bounds_algebraic : Y = G 0 := hG 0
  have h_shift_result : F^[9] (G 4) = G 13 := by rw [← hG, ← hG]; exact (Function.iterate_add_apply F 9 4 Y).symm
  rw [hG] at ind fin
  rw [covering_property_fast_growing_bounds_algebraic] at pre h_iterate_bound_7
  have separation_structure_from_polynomial_data : ∀ j, R ≤ G j := fun j => (iterate_monotone_in_steps g (Nat.zero_le 9) R).trans (h_iterate_bound_7.trans (up j.zero_le))
  have bG := fun j => delta_pow_lower_bound h_block_diag_support (separation_structure_from_polynomial_data j)
  have cr := fun j => nat_matrix_to_real.trans (separation_structure_from_polynomial_data j)
  obtain ⟨_, _, _, l1, -⟩ := compact_in_large_ball.fin 1 one_pos
  have col_dot_symm := tower_pred_monotone (group_property_G D C _ _ _ _ (bG 0) (l1.mono ((g.mono ((identity_map_ofReal le_rfl (Nat.zero_le R) le_rfl).1.trans (iterate_bound_by_F_independence_tower g (by omega) R))).trans
    ((iterate_monotone_in_steps (j := 2) g (by omega) R).trans h_iterate_bound_7))) c₁).1 (st 1 0 (by omega) le_rfl)
  replace pre := pre.mono (st 1 0 (by omega) le_rfl)
  obtain ⟨p₀, hp₀, n₀, rfl⟩ := col_dot_symm _ _ _ _ (opaque_composition_claim s _ η I _ (bG 1) (cr 1) pre _ witt_index_inl (indep_antitone ind (st 1 1 le_rfl (by omega)))) ⟨y, hi.1, n₁, rfl⟩
  obtain ⟨T, hT, t0⟩ := (card_le_two_pow_T C).model.Z_F_family p₀ hp₀
  have c_k_in_T := T.card_le_univ.trans nat_matrix_to_real
  obtain ⟨τ, sc_inv_lam_pow_le_one, h_tau_pow⟩ := property_C_monotone s _ _ _ _ (bG 2) (Fintype.card_sum.trans_le ((identity_map_ofReal (cr 0) (Nat.zero_le _) le_rfl).1.trans (st 1 0 (by omega) (by omega))))
    ((pre.action_preserves_membership polynomial_factorization_with_bezout_opaque (bG 1) (cr 1) (P := fun _ : Unit => ∏ j ∈ T, X j) fun _ => ⟨mv_poly_pred_monotone (multivariate_polynomial_degree_bound_independence_tower (bG 0) (cr 0) id (c_k_in_T.trans (separation_structure_from_polynomial_data 0)))
      (st 1 0 (by omega) le_rfl), by simpa only [map_prod, eval_X] using nonvanishing_product_preservation t0 n₀⟩).mono (st 1 1 (by omega) le_rfl))
  obtain ⟨p', hp', n', e'⟩ := (K.holds_free_lattice_evaluation.complement_mul_mu _ _ _ (bG 1) (cr 1) col_dot_symm).2.2 τ (fun z a => sc_inv_lam_pow_le_one z (algebraic_in_algebraic_closure a)) _ ⟨p₀, hp₀, n₀, rfl⟩
  have h_rho_exists : ∏ j ∈ T, proportional_entries_from (C.θ 3) c₁ p' j = τ (∏ j ∈ T, proportional_entries_from (C.θ 3) c₁ p₀ j) := by rw [e', map_prod]; rfl
  have low := lower_bound_on_sum_independence_tower hT n' (h_rho_exists.trans_ne ((map_ne_zero τ).2 (nonvanishing_product_preservation t0 n₀))) (B := A 1 (G 2)) (fun j => by rw [e']; exact h_tau_pow (.inl j)) (by
    rw [h_rho_exists, ← map_inv₀]; simpa only [Sum.elim_inr, map_prod (eval _), eval_X] using h_tau_pow (.inr ()))
  obtain ⟨γ, hγ, submatrix_2⟩ := (compact_in_large_ball.con p' hp').2
  have pr := theta_proportional_under_action (card_le_two_pow_T C) hγ hp'
  have e1 : coefficient_vanishing_ideal algebraic_closure_Q_in_C (proportional_entries_from (C.θ 3) c₁ (multiplicative_action_instance γ p')) = coefficient_vanishing_ideal algebraic_closure_Q_in_C (proportional_entries_from (C.θ 3) c₁ p₀) := by
    rw [show proportional_entries_from (C.θ 3) c₁ (multiplicative_action_instance γ p') = proportional_entries_from (C.θ 3) c₁ p' from funext (normalize_proportional pr c₁), e', field_aut_fixes_opaque_class τ sc_inv_lam_pow_le_one]
  have x1 : A 1 (G 2) ^ (T.card + 1) * R ≤ G 3 := ((identity_map_ofReal (nat_poly_bound_growth_bound_predicates (b := A 1 (G 2)) le_self_add (Nat.add_le_add ((c_k_in_T.trans (separation_structure_from_polynomial_data 2)).trans (bound_A_monotone 1 _))
    (by omega))) ((separation_structure_from_polynomial_data 2).trans ((bound_A_monotone 1 _).trans (bound_A_monotone 1 _))) le_rfl).2.1.trans_eq (by rw [tower_additivity, tower_additivity])).trans (st 1 2 (by omega) le_rfl)
  obtain ⟨p, hp, p1, e2, M, a, 𝒜, c₀, structure_factorization_bound, p0, factorization_bound_2⟩ := plus D C c F R g compact_in_large_ball _ (scaled_sum_in_lattice hγ hp') c₁ s (G 3) I ((nonzero_equivalence pr c₁).2 n') (by
    refine le_trans ?_ (Nat.cast_le.2 x1)
    push_cast
    exact (le_mul_of_one_le_left (norm_nonneg _) low).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left submatrix_2 (by positivity))))
    (pre.of_exists_and_bound e1).ext_galois_basis
  replace structure_factorization_bound := structure_factorization_bound.mono h_iterate_bound_7
  replace pre := pre.of_exists_and_bound (e2.trans e1)
  obtain ⟨L, mem_A_zero_iff⟩ := structure_factorization_bound.lv
  have h_map_ring_hom_eq := fun x => almost_complex_lattice_automorphic.Z.transcendental_witness.embedding_composition_identity_analytic_sections_and_group_actions (c₀ := c₀) mem_A_zero_iff c₁ x
  have equiv_prod_congr_e6 : (inv_sq C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = proportional_entries_from (C.θ 3) c₁ p ∘ I := congrArg (· ∘ I) (h_map_ring_hom_eq p)
  have pm : main_hypothesis_bundle_derivation_property_equivalence (G 2) (inv_sq C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
    rw [main_hypothesis_bundle_derivation_property_equivalence, equiv_prod_congr_e6]
    exact ⟨pre.1, fun j => (polynomial_factorization_with_bezout_opaque s _ _ I _ (bG 1) (cr 1) pre _ (rank_le_dim ((group_property_G D C _ _ _ _ (bG 0) structure_factorization_bound c₁).2 p hp p1 c₀ j)
      (st 1 0 (by omega) le_rfl))).mono (st 1 1 (by omega) le_rfl)⟩
  have z := structure_factorization_bound.sz.1
  have countable_mv_polynomial : Fintype.card (Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3)) ≤ G 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (identity_map_ofReal (by omega) (by omega) (by omega)).2.2.trans (st 1 0 (by omega) le_rfl)
  obtain ⟨T', hT', t1⟩ := (almost_complex_lattice_automorphic.Z.transcendental_witness.base_instance_from_chart L C).model.Z_F_family p hp
  obtain ⟨y', one_le_y_x, y2, h_zero_set_cover⟩ := pm.ext polynomial_factorization_with_bezout_opaque (bG 2) (countable_mv_polynomial.trans (up (by omega))) (P := fun _ : Unit => ∏ j ∈ T', X (.inl j)) (fun _ =>
    ⟨mv_poly_pred_monotone (multivariate_polynomial_degree_bound_independence_tower (bG 1) countable_mv_polynomial _ ((card_finset_fin_le T').trans (le_trans (by omega) (up (Nat.zero_le 1))))) (st 1 1 (by omega) le_rfl), by
      rw [map_prod]; simp only [eval_X]; exact nonvanishing_product_preservation t1 p0⟩) scaled_sum_in_span (K.P.iterate_R_ge_two (bG 2) (k := 1)) (fun j => .inr (0, c₁, j)) (I' := I) rfl
    (x := proportional_entries_from (C.θ 3) c₁ y) (by rw [h_map_ring_hom_eq, local_index_type, e2.trans e1]; exact witt_index_inl) (indep_antitone ind (st 1 2 (by omega) (by omega)))
  obtain ⟨x, hx, x0, rfl⟩ := (tag_of D C M _ 𝒜 c₀ L p hp p0).1 y' one_le_y_x ⟨T', hT', by simpa only [map_prod, eval_X] using h_zero_set_cover ()⟩
  have def_delta_weighted_term := (h_map_ring_hom_eq x).symm.trans y2
  obtain ⟨k', _, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := cardinality_bound_union_of_parts_analytic_combinatorics D C _ M a 𝒜 (bG 20) (structure_factorization_bound.mono (up (by omega))) y k r hi hr x hx (rel_from_commuting_products n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun def_delta_weighted_term c₁).symm.trans (by rw [proportional_entries_from, u, div_zero])))) (congrFun def_delta_weighted_term)) c₀
  have height_zero_real : 0 ≤ r := by simpa using hr ∅ (by simp)
  obtain ⟨h, Ξ, m, l, e, B, b, factorization_bound_2⟩ := factorization_bound_2
  have key := analytic_function_constant_on_lifts s _ _ _ _ (bG 13) (countable_mv_polynomial.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, matrix_right_inverse j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (h_map_ring_hom_eq p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (identity_map_ofReal (separation_structure_from_polynomial_data 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq h_shift_result), factorization_bound_2⟩ one_le_y_x (independence_equiv_under_embedding.2 (by
        rw [← y2] at ind; exact indep_antitone ind (st 8 13 (by omega) (by omega)))) fun z a => matrix_left_inverse z (elem_pred_monotone a (st 7 13 (by omega) le_rfl))
  exact almost_complex_lattice_automorphic.Z.spectral_gap_data.nonzero_element_existence h0 l_fixes_vector_c hi n₁ (by positivity) (last_active_index height_zero_real ((congrArg minimal_height_height_bounds_and_theta_series_approximation y2).ge.trans key) unit_shift_lemma
    (((identity_map_ofReal (st 8 13 (l := 24) (by omega) (by omega)) (st 4 20 (by omega) le_rfl) le_rfl).1.trans (st 1 24 (by omega) le_rfl)).trans fin))
end fast_growing_bounds_algebraic.Z
