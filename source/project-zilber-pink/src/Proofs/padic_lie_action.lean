import Proofs.padic_matrix_convergence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module Filter Topology almost_complex_lattice_automorphic.transfer_structure_congruence
open almost_complex_lattice_automorphic.E.p_adic_complete_regular hiding map_ad_map ring_hom_map_matVec_mul
open scoped almost_complex_lattice_automorphic.E.p_adic_complete_regular
open E (vector_field_and_frame_conditions rep_pair_admissibility approx_pair_polynomial_approximation_bounds_2 theta_linear_map submodule_extension_structure)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : structure_alt_jac n} {S : zeta_measure_structure}
abbrev ack_monotone_add (l : ℕ) [Fact l.Prime] : ℚ_[l] →+* def_null_condition l := algebraMap ℚ_[l] (def_null_condition l)
omit [Fact l.Prime] in
theorem matrix_product_composition_filtered_ring_approximation (α : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ) (β : algebraic_structure_data_centralizer_adjoin_approximation n r ℚ) (y : vec_2 r ℝ) : integrality_conditions_main (α * β) y = integrality_conditions_main α (integrality_conditions_main β y) :=
  (congrArg (· *ᵥ y) (rat_det_mul α β)).trans (mulVec_mulVec _ _ _).symm
omit [Fact l.Prime] in
theorem action_of_embedding (γ : gl_int n) (y : vec_2 n ℝ) : integrality_conditions_main (frobenius_lift_framework.map_int_to_rat γ.1) y = multiplicative_action_instance γ y := congrArg (· *ᵥ y) (E.mod_three_cancellation_stabilizer.int_matrix_map_naturality γ)
omit [Fact l.Prime] in
theorem lie_element_map_ring_hom {K K' : Type} [Field K] [Field K'] (f : K →+* K') {g : sq_matrix n K} (h : Lie.is_good_transform L g) : Lie.is_good_transform L (g.map f) :=
  ⟨h.1.map f.mapMatrix, matrix_set_preserved_under_ring_hom f h.2⟩
omit [Fact l.Prime] in
theorem stability_inverse {K : Type} [Field K] {g : sq_matrix n K} (h : Lie.is_good_transform L g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ Lie.is_good_transform L g⁻¹ :=
  have d := (isUnit_iff_isUnit_det g).1 h.1
  ⟨mul_nonsing_inv g d, nonsing_inv_mul g d, .of_mul_eq_one _ (nonsing_inv_mul g d), parabolic_automorphism_structure.action_preserves_membership h.2 (mul_nonsing_inv g d)⟩
omit [Fact l.Prime] in
theorem times_four_le_min {D₀ D : data_bundle_almost_complex_lattice_automorphic} {ι N N' X X'} (h : theta_functoriality D₀ D ι N X) (a : N ≤ N') (b : X ≤ X') : theta_functoriality D₀ D ι N' X' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans a, q.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 b), h.2.2.2.2.2⟩
variable {D : data_bundle_almost_complex_lattice_automorphic} {U₀ 𝔱 : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ} {k : vector_field_and_frame_conditions} {p E : ℕ} {v : frobenius_lift_framework.rule_entry p} {w : ℕ → gl_int D.n} {W : sq_matrix D.n ℚ_[l]}
  {ε : sq_matrix D.n (def_null_condition l)}
omit [Fact l.Prime] in
theorem commutator_power_relation (poly_size_bound : central_element_commutation_transfer_structure_congruence) (C : D.galois_descent_data_approximation_admissibility) {γ : gl_int D.n} (h : γ ∈ D.tag_of 3) (z : sq_matrix D.n ℤ) (q : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z)
    (N : ℕ) (p : 0 < N) : congruent_mod_n N (γ.1 * z) (z * γ.1) :=
  poly_size_bound D C _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => congruent_mod_N_refl⟩) z q N p
theorem convergent_sequence_implies_lie (h : ∀ j, w j ∈ D.tag_of 3 ∧ congruent_mod_n (l ^ j) (w j).1 (w (j + 1)).1) (t : padic_matrix_convergence (fun j => (w j).1) W) : unitary_condition D.L W := by
  obtain ⟨W', t'⟩ := cauchy_sequence_exists_limit (l := l) (x := fun j => (w j)⁻¹.1) fun j => by
    have := approx_cong_mul (approx_cong_mul (congruent_mod_N_refl (A := (w j)⁻¹.1)) (h j).2) (congruent_mod_N_refl (A := (w (j + 1))⁻¹.1))
    rw [Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one] at this
    exact relation_M_symmetric this
  exact mem_via_pairing (t.ad_mul_vec_swap_right fun j a => (((field_property_instance D 3).1 _).1 (h j).1).1.1 a ▸ congruent_mod_N_refl)
    (((t'.mul t).eq (.const 1) fun j => (w j).inv_mul ▸ congruent_mod_N_refl).trans padic_matrix_one_map) t.extract_witness_from_existential_bounded_field_degree_framework t'.extract_witness_from_existential_bounded_field_degree_framework
theorem construction_yields_convergent_sequence (h : full_setup_structure S U₀ y k v E x w 𝔱 W) : padic_matrix_convergence (fun j => (w j).1) W := h.lim.congr fun _ => integral_matrix_cast_to_l_adic _
theorem construction_yields_lie_element (h : full_setup_structure S U₀ y k v E x w 𝔱 W) : unitary_condition D.L W := convergent_sequence_implies_lie (fun j => ⟨(h.span_of_algebra_map_image j).1, (h.span_of_algebra_map_image j).2.1⟩) (construction_yields_convergent_sequence h)
theorem construction_yields (poly_size_bound : central_element_commutation_transfer_structure_congruence) (h : full_setup_structure S U₀ y k v E x w 𝔱 W) : linear_constraints D W :=
  commutation_implies_admissibility (construction_yields_convergent_sequence h) fun z q j => commutator_power_relation poly_size_bound (S.C D) (h.span_of_algebra_map_image j).1 z q _ (one_le_pow_2 j)
omit [Fact l.Prime] in
theorem implies_e7_padic_matrix_and_dense_action_3 (h : matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D) : irreducibility_and_nonzero D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.cut.exists_decomposition.1
theorem span_bound_via_scaled_vectors {V : Set (vec_2 D.n ℚ_[l])} {N : is_symplectic_form D.n (def_null_condition l)} (h : ∀ a ∈ V, ε *ᵥ (ack_monotone_add l ∘ a) ∈ N) : span_eps_image ε V ≤ N :=
  Submodule.span_le.2 fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem scaled_vector_in_span_e7_padic_matrix_and_dense_action {V : Set (vec_2 D.n ℚ_[l])} {a} (h : a ∈ V) : ε *ᵥ (ack_monotone_add l ∘ a) ∈ span_eps_image ε V := Submodule.subset_span ⟨a, h, rfl⟩
theorem inverse_map_in_span_of_torsion (c : ε ∈ compose_single D.L (def_null_condition l)) (e : D.exists_commute 𝔱 = 𝔱) (h : Lie.is_good_transform D.L W) {a} (m : a ∈ span_eps_image ε (W.mulVec '' (option_elim_nat '' (𝔱 : Set _)))) :
    (W.map (ack_monotone_add l))⁻¹ *ᵥ a ∈ Submodule.span (def_null_condition l) (p_adic_val (def_null_condition l) '' (𝔱 : Set _)) := by
  rw [← mulVecLin_apply, ← Submodule.mem_comap]
  refine span_bound_via_scaled_vectors ?_ m
  rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
  rw [Submodule.mem_comap]
  obtain ⟨-, i, a'⟩ := stability_inverse (lie_element_map_ring_hom (ack_monotone_add l) h)
  rw [← e]
  refine annihilated_vector_in_span_of_ad_images fun t' u' => ?_
  rw [← one_mulVec (p_adic_val _ t'), ← i, ← mulVec_mulVec, mulVecLin_apply, ← parabolic_automorphism_structure.commutator_x a'.2, ← ad_commutes_with_embed c, ring_hom_map_matVec_mul, ← parabolic_automorphism_structure.commutator_x (lie_element_map_ring_hom (ack_monotone_add l) h).2,
    show ack_monotone_add l ∘ option_elim_nat t = _ from vector_map_field_hom _ t, ad_commutes_with_cast, matrix_rat_cast_vec_mul, mem_iff_ad_zero.1 (e.ge u) t' u', show p_adic_val (def_null_condition l) 0 = 0 from funext fun _ => Rat.cast_zero,
    mulVec_zero, mulVec_zero, mulVec_zero]

theorem implies_e7_padic_matrix_and_dense_action_4 (S : zeta_measure_structure) : main_theorem_hypotheses_chain_lie_adjugation_intertwining S := by
  intro w_of_WEx_identity finite_type_embedding_into_complex reduction_existence_secondary_result loc main_result_eigenspace_valuation_conjugation block_to_move_alt engel_subalgebra_maximality main_bounded_result D₀ U₀ y k l _ ε ite_choice cr mt basis_product integrable_fderiv_smul pr h_extended_model_2 I
  obtain ⟨k', p, v, E, x, w, 𝔱, W, w_exists, a, ⟨a0, a1⟩, st, le, nz, p_adic_prime_nonzero, l1, block_extract_lower_right, ht, max_bound_bounded_arithmetic_instances_3_2⟩ := finite_type_embedding_into_complex D₀ U₀ y k l ε ite_choice cr mt basis_product integrable_fderiv_smul pr
  refine or_iff_not_imp_left.2 fun ne => ?_
  have c := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 pr.2.1
  have kw := (construction_yields_lie_element st).1
  obtain ⟨h, witness_lie, hl⟩ := reduction_existence_secondary_result _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 w_exists (lt_of_le_of_ne (l1.trans inf_le_left) fun e => ne (stabilizer_forces_range_equality c pr.1 pr.2.2 nz
    (p_adic_prime_nonzero.trans_eq e) fun x => (l1 (e.ge ⟨x, rfl⟩)).2)) a (p_adic_prime_nonzero a0) block_extract_lower_right (fun e => nz (le_bot_iff.1 (p_adic_prime_nonzero.trans_eq e)))
    (minpoly_separable_from_torus_condition st.pt.2.2.1 st.pt.2.2.2 (lie_element_map_ring_hom (ack_monotone_add l) kw) (inverse_map_in_span_of_torsion c st.pt.2.2.2 kw a1)) max_bound_bounded_arithmetic_instances_3_2
  refine ⟨w_exists, a, h, witness_lie, p_adic_prime_nonzero, l1.trans inf_le_right, a0, ht, hl, fun pa => ?_⟩
  obtain ⟨D, ι, ε', t, W', 𝔥, 𝔰, h', Z, choice_b_le_T, M_of, gen⟩ := loc D₀ U₀ y k' l p v E x w 𝔱 W st ε w_exists a h witness_lie pr (le ▸ ⟨a0, a1⟩) (le ▸ nz)
    (le ▸ ne) (le ▸ p_adic_prime_nonzero) (le ▸ p_adic_prime_nonzero.trans (l1.trans inf_le_right)) hl pa
  obtain ⟨M, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ : ∃ M, M ∣ 15 ∧ 3 ≤ M ∧ M.Coprime l ∧ 3 ∣ M * l := by
    by_cases e : l = 3
    · exact ⟨5, by decide, by decide, by rw [e]; decide, by rw [e]; decide⟩
    · exact ⟨3, by decide, le_rfl, (Nat.coprime_primes Nat.prime_three Fact.out).2 (Ne.symm e), dvd_mul_right _ _⟩
  obtain ⟨submatrix_2, ⟨X₀, quarter_min⟩, pl, -⟩ := choice_b_le_T.quarter_min
  have sl : Top.is_zero_or_monomial D₀ := let ⟨_, E, p, a, _⟩ := ite_choice; ⟨E, p, a⟩
  obtain ⟨c₀, r, z, hw⟩ := w_of_WEx_identity D₀ cr D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := hw D ι (X₀ + 3) 3 submatrix_2 le_rfl (times_four_le_min quarter_min (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨-, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, -⟩ := choice_b_le_T.opaque_triple_implication
  obtain ⟨c₁, hz⟩ := main_bounded_result D l M ε' submatrix_2 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation pl Z w₀ _ _ _ em (main_result_eigenspace_valuation_conjugation D l M ε' submatrix_2 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation pl (.inr ⟨D₀, ι, X₀, sl, quarter_min⟩) M_of)
    (t1 Z (.inr t2)).1 sum_bounded_by_next_growth opaque_implication_3
  obtain ⟨c₂, he⟩ := engel_subalgebra_maximality D₀ D ι sl cr
  obtain ⟨k₂, matrix_right_inverse, matrix_left_inverse, hc⟩ := block_to_move_alt D₀ U₀ y k' l p v E x w 𝔱 W st D ι ε' t W' 𝔥 𝔰 h' Z M choice_b_le_T m1 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation
  have alg_independent_y := condition_k_monotone_in_k st.pt.1 matrix_right_inverse matrix_left_inverse.2.1
  have fintype_index := condition_k_monotone_in_k st.pt.2.1 matrix_right_inverse matrix_left_inverse.2.1
  obtain ⟨η, hy⟩ := condition_k_implies_exists_eta alg_independent_y
  obtain ⟨η', hx⟩ := condition_k_implies_exists_eta fintype_index
  obtain ⟨X, xl, Γ, N, j, A, B, d, α₀, u₀, s0, lv, dvd_map, fiber_norm_scaling, ad_orthogonality, left_inclusion_is_embedding, sign_form, matrix_map_subtype⟩ := hc ((c₂ + 1) * c₁ + c₂)
    (max (max η η') (finrank ℚ k₂ + E + p))
  rw [ge_iff_le, max_le_iff, max_le_iff] at xl
  have c0_prime_bound : 2 ≤ X := s0.2.2.2.1
  obtain ⟨w', f, wl, theta_specialization, frobenius_lift_degree_bound_result, fa⟩ := he X Γ N _ A k₂ _ y p v E d s0 lv dvd_map (by
      rintro b (rfl | rfl)
      exacts [map_preserves_both_conditions (st.span_of_algebra_map_image _).1 fintype_index (abs_le_mul_height_one hx xl.1.2), ⟨alg_independent_y, abs_le_mul_height_one hy xl.1.1⟩]) matrix_left_inverse xl.2
    (Nat.Coprime.mul_left (st.exists_decomposition.2.2.2.2.coprime_mul_right_right).symm (st.exists_decomposition.2.2.2.2.coprime_mul_left_right.symm.pow_left j))
    (st.span_of_algebra_map_image j).2.2 fiber_norm_scaling ad_orthogonality (lt_of_le_of_lt (by gcongr <;> [linarith; omega]) left_inclusion_is_embedding)
  have := hz _ w' f B (gen M double_poly_map ad_J_is_idempotent_cubed α₀ u₀) theta_specialization frobenius_lift_degree_bound_result fun s α u b fiber_norm_scaling => by
    obtain ⟨γ, g, β, m, e⟩ := matrix_map_subtype s α u b fiber_norm_scaling
    obtain ⟨_, _, -, -, q⟩ := s0.2.2.2.2.2.2
    rw [← matrix_product_composition_filtered_ring_approximation, ← Matrix.mul_assoc, e, matrix_product_composition_filtered_ring_approximation, action_of_embedding, theta_specialization.2 γ g _ ((q β (Finset.mem_insert_of_mem m)).1.2.2.2.1 y alg_independent_y.1), fa β m,
      mul_zero]
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have one_le_y_x : (1 : ℝ) ≤ (N + X + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have y2 : (w' : ℝ) ≤ (N + X + 2) ^ c₂ := wl.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  refine sign_form.not_ge ((show (l : ℝ) ^ B ≤ (w' + 2) ^ c₁ by exact_mod_cast this).trans ?_)
  rw [pow_add, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (le_mul_of_one_le_right (by positivity) one_le_y_x)
  rw [pow_succ]
  nlinarith
end almost_complex_lattice_automorphic.E7
