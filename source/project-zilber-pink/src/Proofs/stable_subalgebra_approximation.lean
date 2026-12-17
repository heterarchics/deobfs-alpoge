import Proofs.p_adic_local_solvability

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.bounded_prime_existence
open Matrix Finset almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.A Filter Topology
variable {D : data_bundle_almost_complex_lattice_automorphic} {U V : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ}
theorem dual_space_antitone (h : U ≤ V) : D.exists_commute V ≤ D.exists_commute U := orthogonal_symmetry (h.trans (orthogonal_symmetry le_rfl))
theorem Q_to_B (le_H_plus_one_times_pi : F.gram_matrix_determinant) (h : D.compatible_tau_lie U y) {e} (n : ∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) : ∃ a ∈ U, e - a ∈ D.exists_commute U := by
  obtain ⟨N, triangular_action_conditions, bounded_of_succ⟩ := (le_H_plus_one_times_pi D U y h).1
  obtain ⟨d, A, -, d0, q, -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_vectors e e
  obtain ⟨b, m, o⟩ := bounded_of_succ A
  have k := U.smul_mem (N * d : ℚ)⁻¹ m
  refine ⟨_, k, mem_iff_ad_zero.2 fun u p => bounded_lattice_approximation.lie_module_property h (mulVec_sub _ e _ ▸ sub_mem (n u p) (h.2.1 u p _ k)) fun u' p' => ?_⟩
  rw [ad_skew_orthogonality, ← inv_smul_smul₀ (a := (N * d : ℚ)) (by positivity) e, ← smul_sub, mul_smul, ← q, smul_dotProduct, o _ (h.2.1 u p u' p'),
    smul_zero, neg_zero]
theorem sl2_weight_integer (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (field_special_element_in_closure : F.special_element_in_closure) (M_of : transfer_structure_congruence.step_2_commutator_property) (Y : y ∈ D.X) : ∃ U x, D.stewart_theorem_identity U y ∧ x ∈ D.shifted_set U y ∧ D.matrix_entrywise_bounded_analytic x ∧
    D.minimal_sub_object x ≤ D.minimal_sub_object y ∧ U ≤ D.minimal_sub_object y ∧ D.minimal_sub_object y ≤ U ⊔ D.minimal_sub_object x ∧ D.minimal_sub_object y ≤ twist_unit y ⊔ U ∧ ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.exists_commute (D.exists_commute (D.minimal_sub_object y)) → (∀ s ∈ D.exists_commute (D.minimal_sub_object y) ⊓ D.exists_commute (D.exists_commute (D.minimal_sub_object y)), e ⬝ᵥ transpose_relation D.L ℚ *ᵥ s = 0) → e ∈ U := by
  have A := projection_satisfies_relation Y
  obtain ⟨U, le, t, w⟩ := (field_descent_valuation_3 D _ y).1 (strong_implies_weak_condition A)
  obtain ⟨x, m, c⟩ := Set.Nonempty.of_closure ⟨y, (field_special_element_in_closure D).2.2 _ y A⟩
  have lx : D.minimal_sub_object x ≤ D.minimal_sub_object y := sInf_le ⟨A.2.1, sub_add_cancel x y ▸ add_mem m.2 A.2.2⟩
  rw [← w] at m
  obtain ⟨s1, s2, cancellation_mod_three⟩ := (M_of D).2 y Y
  have o : ∀ a ∈ U, ∀ c ∈ D.exists_commute U, a ⬝ᵥ transpose_relation D.L ℚ *ᵥ c = 0 := fun a p c q => Rat.cast_eq_zero.1
    ((bounded_lattice_approximation.dot_prod_coe_commute a c).symm.trans (cancellation_mod_three U ((field_descent_valuation_3 D U y).2 t).2.1 _ (coe_mem_real_span p) _ (coe_mem_real_span q)))
  have fiber_norm_scaling : ∀ a ∈ D.minimal_sub_object y, ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := fun a p => by
    have k : ∀ {a}, a ∈ ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := by simp
    exact k.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ real_span_lie U}) ⟨fun a p b q => k.2 fun u r => by
      rw [twisted_discriminant, ad_antisymmetric_simultaneous_diagonalization_lie a]
      exact add_mem (k.1 q _ (k.1 p u r)) (neg_mem (k.1 p _ (k.1 q u r))), toR_mem_span_toR.2 fun φ => k.2 fun u r => by
        rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq]; exact neg_mem (toR_mem_span_toR.1 (t.1.2.2 u r) φ)⟩ p)
  have commutator_x : ∀ a ∈ U ⊔ D.minimal_sub_object x, ∀ b ∈ U ⊔ D.minimal_sub_object x, ad D.L ℚ a *ᵥ b ∈ U := fun a p b q => by
    obtain ⟨u, z, a, p', rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, q', b, r, rfl⟩ := Submodule.mem_sup.1 q
    rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add (ad D.L ℚ a), mem_iff_ad_zero.1 (trivial_kernel_implies_ordering c.2 r) a p', add_zero, ad_antisymmetric_simultaneous_diagonalization_lie a]
    exact add_mem (fiber_norm_scaling _ (sup_le le lx q) u z) (neg_mem (fiber_norm_scaling _ (lx p') v q'))
  have l1 : D.minimal_sub_object y ≤ U ⊔ D.minimal_sub_object x := sInf_le ⟨fun a p b q => Submodule.mem_sup_left (commutator_x a p b q), by
    rw [real_span_sup]
    simpa using Submodule.add_mem_sup (neg_mem m.2) (projection_satisfies_relation c.1).2.2⟩
  have choice_q_H_pi_bound : D.minimal_sub_object y ≤ twist_unit y ⊔ U := fun a p => by
    obtain ⟨u, q, r⟩ := Q_to_B le_H_plus_one_times_pi t.1 (fiber_norm_scaling a p)
    have k := sub_mem p (le q)
    refine sub_add_cancel a u ▸ Submodule.add_mem_sup ⟨k, mem_iff_ad_zero.2 fun b s => bounded_lattice_approximation.lie_module_property t.1 (commutator_x b (l1 s) _ (l1 k)) fun v z => ?_⟩ q
    rw [ad_skew_orthogonality, dot_product_symmetry, ad_antisymmetric_simultaneous_diagonalization_lie, o _ (neg_mem (fiber_norm_scaling b s v z)) _ r, neg_zero]
  refine ⟨U, x, t, m, c, lx, le, l1, choice_q_H_pi_bound, fun e n k z => ?_⟩
  obtain ⟨u, q, r⟩ := Q_to_B le_H_plus_one_times_pi t.1 n
  have matrix_right_inverse := sub_mem k (orthogonal_symmetry le_rfl (le q))
  have matrix_left_inverse : e - u ∈ D.exists_commute (D.minimal_sub_object y) := orthogonal_symmetry (choice_q_H_pi_bound.trans (sup_le (inf_le_right.trans (orthogonal_symmetry inf_le_left)) (orthogonal_symmetry inf_le_right))) ⟨matrix_right_inverse, r⟩
  have := s2 _ ((s1 _).1 matrix_left_inverse) ((bounded_lattice_approximation.dot_prod_coe_commute _ _).trans (by rw [sub_dotProduct, z _ ⟨matrix_left_inverse, matrix_right_inverse⟩, o u q _ r]; simp)).ge
  exact sub_eq_zero.1 (_root_.funext fun i => Rat.cast_eq_zero.1 (congrFun this i) : e - u = 0) ▸ q
variable {l : ℕ} [Fact l.Prime] (theta_log_map : p_adic_log_spectrum_bound) (P : transcendental_witness l) (t1 : ring_homomorphism_properties) (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) {S : zeta_measure_structure} {σ : fixed_weight_structure} {g g' : sq_matrix D.n ℚ_[l]} {X X' : vec_2 D.n ℚ_[l]}
include theta_log_map t1 unit_l_adic_element
theorem combined_gauge_map (r : TransferData (S.C D) y σ g X) (t : D.stewart_theorem_identity U y) (φ : ℂ →ₗ[ℚ] ℚ) : (∀ u ∈ U, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) ∈ U) ∧
    φ ∘ P.j ∘ X ∈ D.exists_commute (D.exists_commute (D.minimal_sub_object y)) := by
  have d := digit_weighted_with_piecewise_gamma theta_log_map P r.2
  have e : ∀ u, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) = _ := fun u => (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (congrArg _ (linear_form_commutes_adjugate (φ ∘ₗ P.j.toRatAlgHom.toLinearMap) X u).symm)
  obtain ⟨u, m, s⟩ := r.1
  exact ⟨fun a p => e a ▸ neg_mem (span_rational_characterization.1 (d.int d (B := 1) (fun a p => ⟨s.eval_shift_hom (unit_l_adic_element D _ σ y u U m t) a p, by simp⟩)
    (Submodule.subset_span ⟨a, p, rfl⟩)).1 _), mem_iff_ad_zero.2 fun a p => by rw [e, d.map_complement (r.1.span_implies t1 a p), epsilon_lift_property, neg_zero]⟩
theorem main_result_step_one (pl : arith_frob_at_existence) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (lv : F.theta_abelian_variety_heights) (c2 : F.main_rank_bound) (abs_le_one_cases : F.ring_hom_commutes) (m0 : transfer_structure_congruence.galois_analytic_division_framework) (r : TransferData (S.C D) y σ g X) (r' : TransferData (S.C D) x σ g' X')
    (t : D.stewart_theorem_identity U y) (m : x ∈ D.shifted_set U y) {s} (s1 : s ∈ D.exists_commute U) (s2 : s ∈ D.exists_commute (D.minimal_sub_object y)) (cancellation_mod_three : s ∈ D.exists_commute (D.minimal_sub_object x)) {π} (p : good_pair_structure_good_pair_approximation π)
    (c : ∀ Z, Commute Z (ad D.L ℂ (smul_linear_map ℂ s)) → Commute π Z) : (ad D.L ℂ (P.j ∘ X) * π).trace = (ad D.L ℂ (P.j ∘ X') * π).trace := by
  obtain ⟨v, boolean_component_weight⟩ := (pl l).2 P (.refl ℂ)
  obtain ⟨F, _, e, he⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), ∀ a, ‖e a‖ = v.ν a :=
    ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, fun _ => rfl⟩
  have vec_to_int := (AddMonoidHomClass.isometry_of_norm (e.comp P.j) fun a => (he _).trans (boolean_component_weight a)).continuous
  have n1 : ‖(l : F)‖ < 1 := by rw [← map_natCast e, he]; exact units_map_uniformizer v
  have := charZero_of_injective_ringHom e.injective
  have cm : ∀ G : sq_matrix D.n ℚ_[l], parabolic_automorphism_structure D.L G → G *ᵥ smul_linear_map _ s = smul_linear_map _ s → π * G.map P.j = G.map P.j * π := fun G h f => c _ (by
    have := congrArg (·.map P.j) (h (smul_linear_map _ s))
    simp only [f, Matrix.map_mul, good_filter, alg_hom_rename] at this
    exact this)
  have cF : ∀ G : sq_matrix D.n ℚ_[l], π * G.map P.j = G.map P.j * π → π.map e * G.map (e.comp P.j) = G.map (e.comp P.j) * π.map e := fun G h =>
    (Matrix.map_mul.symm.trans (congrArg (·.map e) h)).trans Matrix.map_mul
  have i : π.map e * π.map e = π.map e := by rw [← Matrix.map_mul, p.1]
  have d1 : ∀ γ ∈ D.tag_of 3, zeta_eval_triple l γ.1 *ᵥ smul_linear_map _ s = smul_linear_map _ s → (predicate_monotone_in_radius_v2 (π.map e) ((zeta_eval_triple l γ.1).map (e.comp P.j))).det = 1 := fun γ h f => by
    obtain ⟨a, b⟩ := ((lv D 3).1 γ).1 h
    have z : (zeta_eval_triple l γ.1).map P.j = γ.1.map Int.cast := Matrix.ext fun _ _ => map_intCast P.j _
    rw [← map_one e, ← det_is_involution b (M_nonsingular D.mem) (M_invariant_under_int_symplectic a) p.1 (z ▸ cm _ (ad_int_equivariance a) f) p.2, det_map_x, ← z]; rfl
  have f := r.1.span_implies t1 s s2
  have f' := r'.1.span_implies t1 s cancellation_mod_three
  have a := cF _ (cm _ r.1.ad_mul_vec_swap_right f)
  have a' := cF _ (cm _ r'.1.ad_mul_vec_swap_right f')
  obtain ⟨u, k, T⟩ := r.1
  obtain ⟨u', k', T'⟩ := r'.1
  obtain ⟨U', -, bound_iterated, k_leq_R_bound, -, card_le_two_pow_T⟩ := (matrix_conjugate S D σ y y u k).2.2 U t
  have block_matrix_assembly := (abs_le_one_cases D _ σ y y u U _ k ((abs_le_one_cases D _ σ y y u U U k (unit_l_adic_element D _ σ y u U k t)).2.1 U' bound_iterated)).1
  obtain rfl : U = U' := (Submodule.eq_of_le_of_finrank_le inf_le_left block_matrix_assembly).symm.trans (Submodule.eq_of_le_of_finrank_le inf_le_right (k_leq_R_bound.trans_le block_matrix_assembly))
  obtain ⟨x', -, v, a1_2, le_two_pow_T⟩ := card_le_two_pow_T x m
  choose! γ g1 g2 eta2_over_eta3_cubed using le_two_pow_T
  obtain ⟨β, poly_struct_invariance, -, p_adic_quotient_comp⟩ := (m0 D (transfer_structure_congruence.transfer_from_class (S.C D)) σ x x u' k').2.1 1 (one_mem _) x' v (by rwa [bounded_lattice_approximation.gl_rep_one])
  obtain ⟨w, kw, semiconj_submodule⟩ := (S.C D).inv _ _ _ _ k
  obtain ⟨h, structure_equiv_lift⟩ := subsequence_convergence_exists (l := l) ((S.C D).wf _ _ _ _ kw).2.2.2.1
  have hg : h * g = 1 := tendsto_nhds_unique ((structure_equiv_lift.mul T).congr_pred (u' := fun _ => 1) semiconj_submodule)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  have h_subseq_convergence : subsequence_convergence (fun N => (γ N).1) (zeta_eval_triple l β.1 * g' * h) := ((subsequence_convergence.mul (u := fun _ => β.1) tendsto_const_nhds T').mul structure_equiv_lift).congr_pred fun N triangular_action_conditions =>
    transfer_structure_congruence.p_adic_density_averaging.zmod_matrix_equiv_iff.2 (by
      have := transfer_structure_congruence.p_adic_density_averaging.zmod_matrix_equiv_iff.1 (semiconj_submodule N triangular_action_conditions)
      rw [map_mul, map_one, mul_eq_one_comm] at this
      rw [map_mul, ← transfer_structure_congruence.p_adic_density_averaging.zmod_matrix_equiv_iff.1 (p_adic_quotient_comp N triangular_action_conditions), Units.val_one, mul_one, transfer_structure_congruence.p_adic_density_averaging.zmod_matrix_equiv_iff.1 (eta2_over_eta3_cubed N triangular_action_conditions), map_mul, mul_assoc, this, mul_one])
  have fγ : ∀ k, zeta_eval_triple l (γ (l ^ k)).1 *ᵥ smul_linear_map _ s = smul_linear_map _ s := fun k => by
    conv_rhs => rw [← (c2 D U y _ (g1 _ (span_of_algebra_map_image (l := l) k)) t (g2 _ (span_of_algebra_map_image (l := l) k))).2 s s1, ← lift_matvec_compat]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have paired_weight_bracket_h_e_op_o := tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h_subseq_convergence) (tendsto_const_nhds.congr fun k => (fγ k).symm)
  have exists_valuation_ratio_hom := tendsto_nhds_unique ((((continuous_const.add (((continuous_id.matrix_map vec_to_int).sub continuous_const).matrix_mul
    continuous_const)).matrix_det).tendsto _).comp h_subseq_convergence) (tendsto_const_nhds.congr fun k => (d1 _ (g1 _ (span_of_algebra_map_image (l := l) k)) (fγ k)).symm)
  have q : zeta_eval_triple l β.1 * g' * h * g = zeta_eval_triple l β.1 * g' := by rw [mul_assoc, hg, mul_one]
  have := congrArg (fun G : sq_matrix D.n ℚ_[l] => (predicate_monotone_in_radius_v2 (π.map e) (G.map (e.comp P.j))).det) q
  rw [Matrix.map_mul, mul_padic_convergence_and_perturbation i a, det_mul, show (predicate_monotone_in_radius_v2 (π.map e) ((zeta_eval_triple l β.1 * g' * h).map (e.comp P.j))).det = 1 from exists_valuation_ratio_hom,
    Matrix.map_mul, mul_padic_convergence_and_perturbation i a', det_mul, d1 β poly_struct_invariance (by
    rw [← f', mulVec_mulVec, ← q, ← mulVec_mulVec, f, f']; exact paired_weight_bracket_h_e_op_o), one_mul, one_mul] at this
  have L := det_tendsto_scaled_minus_one n1 ((digit_weighted_with_piecewise_gamma theta_log_map P r.2).map vec_to_int) i a
  rw [this] at L
  refine e.injective ?_
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← good_filter, ← good_filter, Matrix.map_mul, Matrix.map_mul]
  exact tendsto_nhds_unique L (det_tendsto_scaled_minus_one n1 ((digit_weighted_with_piecewise_gamma theta_log_map P r'.2).map vec_to_int) i a')
theorem tau_difference_formula (pl : arith_frob_at_existence) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (lv : F.theta_abelian_variety_heights) (field_descent_valuation_3 : F.field_descent_valuation) (c2 : F.main_rank_bound) (abs_le_one_cases : F.ring_hom_commutes) (m0 : transfer_structure_congruence.galois_analytic_division_framework) (sep : uniqueness_via_bilinear_form) (property_N : unit_eigenvalue_condition)
    (a : TransferData (S.C D) y σ g X) (a' : TransferData (S.C D) x σ g' X') (t : D.stewart_theorem_identity U y) (m : x ∈ D.shifted_set U y) (lx : D.minimal_sub_object x ≤ D.minimal_sub_object y) (le : U ≤ D.minimal_sub_object y)
    (max_bound_bounded_arithmetic_instances_3_2 : filtration_structure_module_map_teichmuller_2.is_maximal_toroidal_subalgebra D V x) (lt : D.exists_commute (D.minimal_sub_object y) ⊓ D.exists_commute (D.exists_commute (D.minimal_sub_object y)) ≤ V) (col_dot_symm : ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.exists_commute (D.exists_commute (D.minimal_sub_object y)) → (∀ s ∈ D.exists_commute (D.minimal_sub_object y) ⊓ D.exists_commute (D.exists_commute (D.minimal_sub_object y)), e ⬝ᵥ transpose_relation D.L ℚ *ᵥ s = 0) → e ∈ U) :
    P.j ∘ X - P.j ∘ X' ∈ cons_bit U := lie_algebra_galois_descent.2 fun φ => by
  obtain ⟨R, f, ω, r, f1, f2, l_fixes_vector_c⟩ := param_matrix sep property_N max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := combined_gauge_map theta_log_map P t1 unit_l_adic_element a t φ
  obtain ⟨card_le_two_pow_T, block_matrix_assembly⟩ := combined_gauge_map theta_log_map P t1 unit_l_adic_element a' (((field_descent_valuation_3 D U y).2 t).1 x m) φ
  have e : φ ∘ (P.j ∘ X - P.j ∘ X') = φ ∘ P.j ∘ X - φ ∘ P.j ∘ X' := _root_.funext fun _ => map_sub φ _ _
  refine col_dot_symm _ (fun u p => by rw [e, mulVec_sub]; exact sub_mem (bound_iterated u p) (card_le_two_pow_T u p)) (e ▸ sub_mem k_leq_R_bound (dual_space_antitone (dual_space_antitone lx) block_matrix_assembly)) fun s p => ?_
  have q := image_of_element_in_subalgebra (lt p)
  have z : (P.j ∘ X - P.j ∘ X') ⬝ᵥ transpose_relation D.L ℂ *ᵥ smul_linear_map ℂ s = 0 := by
    rw [ad_trace_bilinear_form, ← mul_one (ad D.L ℂ (smul_linear_map ℂ s)), ← f1, ← sum_fiberwise_of_maps_to (g := (ω · (smul_linear_map ℂ s))) fun b => mem_image_of_mem _,
      mul_sum, mul_sum, trace_sum]
    refine sum_eq_zero fun v _ => ?_
    obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := l_fixes_vector_c _ (filter_subset (ω · (smul_linear_map ℂ s) = v) R)
    rw [mul_sum, sum_congr rfl fun b n => ((f2 b (mem_filter.1 n).1).2.2.2 _ q).1.trans (congrArg (· • f b) (mem_filter.1 n).2), ← smul_sum,
      mul_smul_comm, trace_smul, ad_subtractive_simultaneous_diagonalization_lie, sub_mul, trace_sub, main_result_step_one theta_log_map P t1 unit_l_adic_element pl matrix_conjugate lv c2 abs_le_one_cases m0 a a' t m (dual_space_antitone le p.1) p.1
        (dual_space_antitone lx p.1) i_two_ge_one fun Z n => inv_gamma_mul_eq_one Z fun b u c w o => ⟨_, q, fun e => o (mem_filter.2 ⟨w, e ▸ (mem_filter.1 u).2⟩), n⟩,
      sub_self, smul_zero]
  rw [show transpose_relation D.L ℂ = mod_p_map ℂ (transpose_relation D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, lift_matvec_compat, dotProduct_comm] at z
  rw [← map_zero φ, ← z, dotProduct_comm]
  simp [dotProduct, ← Rat.smul_def]
omit t1 unit_l_adic_element theta_log_map
theorem property_S_holds (pl : arith_frob_at_existence) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (field_special_element_in_closure : F.special_element_in_closure) (c2 : F.main_rank_bound) (abs_le_one_cases : F.ring_hom_commutes) (m0 : transfer_structure_congruence.galois_analytic_division_framework) (opaque_implication_3 : transfer_structure_congruence.diophantine_approximation_and_covering)
    (M_of : transfer_structure_congruence.step_2_commutator_property) (sep : uniqueness_via_bilinear_form) (property_N : unit_eigenvalue_condition) (fin : exists_torsion_bound) (h_mu_property : expressible_by_small_shifted_circuit.base_data_existence_prop) (ln : good_matrix_product_closure) (S : zeta_measure_structure) : stable_subalgebra_implication S := by
  intro theta_log_map matrix_conjugate _ t1 unit_l_adic_element en rc D y k l _ P h
  classical
  refine ⟨?_, lies_in_lie_subalgebra theta_log_map P, fun k' a _ => independence_of_extension theta_log_map P a⟩
  obtain ⟨U, x, t, m, c, lx, le, l1, choice_q_H_pi_bound, col_dot_symm⟩ := sl2_weight_integer le_H_plus_one_times_pi field_descent_valuation_3 field_special_element_in_closure M_of h.1
  obtain ⟨k', h', -⟩ := (h_mu_property D (S.C D)).2 x c
  obtain ⟨H1, H2⟩ := opaque_triple_implication theta_log_map t1 opaque_implication_3 fin h_mu_property M_of en ln rc D x k' l P h' c
  obtain ⟨𝔱, max_bound_bounded_arithmetic_instances_3_2, lt⟩ := torus_extension_existence c.1 (U := D.minimal_sub_object x ⊔ D.exists_commute (D.minimal_sub_object y) ⊓ D.exists_commute (D.exists_commute (D.minimal_sub_object y))) (real_span_mono.2 le_sup_left (projection_satisfies_relation c.1).2.2)
    (orthogonal_sup (trivial_kernel_implies_ordering c.2) (inf_le_right.trans (dual_space_antitone inf_le_left)) (lx.trans (orthogonal_symmetry inf_le_left)))
  obtain ⟨R, f, ω, r, f1, f2, l_fixes_vector_c⟩ := param_matrix sep property_N max_bound_bounded_arithmetic_instances_3_2
  have relation_monotone_zero_level : ∀ {σ g X g' X'}, TransferData (S.C D) y σ g X → TransferData (S.C D) x σ g' X' → P.j ∘ X - P.j ∘ X' ∈ cons_bit U := fun a a' =>
    tau_difference_formula theta_log_map P t1 unit_l_adic_element pl matrix_conjugate lv field_descent_valuation_3 c2 abs_le_one_cases m0 sep property_N a a' t m lx le max_bound_bounded_arithmetic_instances_3_2 (le_sup_right.trans lt) col_dot_symm
  have h_main_conjunction : h_nonzero (S.C D) k y P ≤ cons_bit (D.minimal_sub_object y) := both theta_log_map P opaque_implication_3 fin h h' fun σ g X g' X' a a' q =>
    sub_add_cancel (P.j ∘ X) (P.j ∘ X') ▸ add_mem (orthogonal_antitone le (relation_monotone_zero_level a a')) (orthogonal_antitone lx (H1 q))
  refine ⟨h_main_conjunction, fun s n w η hw hz => ?_⟩
  have epsilon_M : cons_bit (twist_unit y) ≤ cons_bit 𝔱 := orthogonal_antitone ((le_inf inf_le_right (inf_le_left.trans (orthogonal_symmetry le_rfl))).trans (le_sup_right.trans lt))
  have block_embed : cons_bit (D.minimal_sub_object x) ≤ cons_bit 𝔱 := orthogonal_antitone (le_sup_left.trans lt)
  obtain ⟨T, image_in_domain⟩ : ∃ T : Fin s → Finset ℂ, ∀ {i c}, c ∈ T i ↔ c ∈ R ∧ ∀ z ∈ cons_bit (twist_unit y), ω c z = η i z := ⟨_, Finset.mem_filter⟩
  have p0 : ∀ i, ((∑ c ∈ T i, r c : ℕ) : ℂ) ≠ 0 := fun i => by
    obtain ⟨b, p, q⟩ := exists_ne_zero_of_sum_ne_zero (s := R) (f := (f · *ᵥ w i)) (by rw [← sum_mulVec, f1, one_mulVec]; exact (hw i).1)
    exact Nat.cast_ne_zero.2 (sum_pos (fun c u => (f2 c (image_in_domain.1 u).1).2.1) ⟨b, image_in_domain.2 ⟨p, fun z u => smul_left_injective ℂ q (by
      dsimp only
      rw [← smul_mulVec, ← ((f2 b p).2.2.2 z (epsilon_M u)).2, ← mulVec_mulVec, show ad D.L ℂ z *ᵥ _ = _ from (hw i).2 z u, mulVec_smul])⟩⟩).ne'
  obtain ⟨Λ, ev⟩ : ∃ Λ : vec_2 D.n ℂ →ₗ[ℂ] ℂ, ∀ t, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * (ad D.L ℂ t * ∑ c ∈ T i, f c).trace :=
    ⟨∑ i, (_ : ℂ) • traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (∑ c ∈ T i, f c) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ, fun t => LinearMap.sum_apply _ _ _⟩
  have e1 : ∀ t ∈ cons_bit 𝔱, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * ∑ c ∈ T i, r c * ω c t := fun t p => (ev t).trans (sum_congr rfl fun i _ => by
    rw [mul_sum (T i) f, trace_sum]
    exact congrArg _ (sum_congr rfl fun c u => by
      rw [((f2 c (image_in_domain.1 u).1).2.2.2 t p).1, trace_smul, (f2 c (image_in_domain.1 u).1).2.2.1, smul_eq_mul, mul_comm]))
  have e2 : ∀ z ∈ cons_bit (twist_unit y), Λ z = ∑ i, n i * η i z := fun z p => (e1 z (epsilon_M p)).trans (sum_congr rfl fun i _ => by
    rw [sum_congr rfl fun c u => congrArg ((r c : ℂ) * ·) ((image_in_domain.1 u).2 z p), ← sum_mul, ← Nat.cast_sum, ← mul_assoc, div_mul_cancel₀ _ (p0 i)])
  have is_unit_det_of_is_unit : U ≤ D.shift_deriv (D.minimal_sub_object y) := ((field_descent_valuation_3 D U y).2 t).2.1.ge.trans (Submodule.span_mono fun _ ⟨a, p, b, q, e⟩ => ⟨a, le p, b, le q, e⟩)
  have g_inverse_lipschitz : cons_bit U ≤ LinearMap.ker Λ := span_le_iff fun a p => Submodule.span_le (p := (Submodule.restrictScalars ℚ (LinearMap.ker Λ)).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _)).2 (by
    rintro _ ⟨a, -, b, q, rfl⟩
    refine (ev (smul_linear_map ℂ _)).trans (sum_eq_zero fun i _ => ?_)
    rw [← lift_matvec_compat, mod_p_map, good_filter, ad_antisymmetry_lie_algebra_adjoint_properties, sub_mul, trace_sub, mul_assoc _ (ad D.L ℂ (smul_linear_map ℂ b)), ← ((l_fixes_vector_c _ fun _ u => (image_in_domain.1 u).1).2 _ fun c u c' u' o => ?_).eq,
      ← mul_assoc, trace_mul_comm, ← mul_assoc, sub_self, mul_zero]
    obtain ⟨z, v, e⟩ : ∃ z ∈ cons_bit (twist_unit y), ω c' z ≠ η i z := by_contra fun e => o (image_in_domain.2 ⟨u', fun z v => by_contra fun n => e ⟨z, v, n⟩⟩)
    exact ⟨z, epsilon_M v, fun e' => e (e' ▸ (image_in_domain.1 u).2 z v), commute_via_all_linear_maps (ad_orthogonality_under_ordering inf_le_right (image_of_element_in_subalgebra q) v)⟩) (is_unit_det_of_is_unit p)
  choose v boolean_component_weight using fun c : R => not_forall.1 (mt Matrix.ext_iff_mulVec.2 (f2 c c.2).1)
  have eventually_property_c_at_top : ∀ t ∈ cons_bit (D.minimal_sub_object x), (∑ j : Σ i, T i, (((n j.1 / (∑ c ∈ T j.1, r c : ℕ)) * r j.2 : ℚ) : ℂ) • ω j.2) t = Λ t := fun t p => by
    rw [e1 t (block_embed p), LinearMap.sum_apply, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_coe_sort (T i)]
    exact sum_congr rfl fun c _ => by simp [mul_assoc]
  have := H2 (Σ i, T i) _ (fun j => f j.2 *ᵥ v ⟨j.2, (image_in_domain.1 j.2.2).1⟩) (fun j => ω j.2) (fun j _ => ⟨fun z =>
      boolean_component_weight ⟨j.2, _⟩ (z.trans (zero_mulVec _).symm), fun z p => by
      rw [mulVec_mulVec, ((f2 _ (image_in_domain.1 j.2.2).1).2.2.2 z (block_embed p)).1, smul_mulVec]⟩)
    (fun a p => (eventually_property_c_at_top a (H1 p)).trans (both theta_log_map P opaque_implication_3 fin h' h (W := LinearMap.ker Λ) (fun σ g' X' g X a' a q => by
      obtain ⟨z, p1, u, p2, e⟩ := Submodule.mem_sup.1 (span_sup_distributive (orthogonal_antitone choice_q_H_pi_bound (h_main_conjunction q)))
      refine sub_sub_cancel (P.j ∘ X) (P.j ∘ X') ▸ sub_mem (e ▸ add_mem ((e2 z p1).trans (hz z ⟨p1, ?_⟩)) (g_inverse_lipschitz p2)) (g_inverse_lipschitz (relation_monotone_zero_level a a'))
      exact eq_sub_of_add_eq e ▸ sub_mem (Submodule.mem_sup_left q) (Submodule.mem_sup_right (orthogonal_antitone is_unit_det_of_is_unit p2))) p))
  exact fun z p => (e2 z p).symm.trans (sup_le g_inverse_lipschitz (fun t q => (eventually_property_c_at_top t q).symm.trans (this q)) (span_sup_distributive (orthogonal_antitone (inf_le_left.trans l1) p)))
theorem property_S_holds_variant (pl : arith_frob_at_existence) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (field_special_element_in_closure : F.special_element_in_closure) (c2 : F.main_rank_bound) (abs_le_one_cases : F.ring_hom_commutes) (l_fixes_vector_c : transfer_structure_congruence.uniform_scaling_bound) (m0 : transfer_structure_congruence.galois_analytic_division_framework) (k : transfer_structure_congruence.K)
    (matrix_entry_bound_conjTranspose : transfer_structure_congruence.pair_zmod_function_space) (direct_sum_submodule_correspondence_instance : transfer_structure_congruence.direct_sum_submodule_correspondence) (pc : transfer_structure_congruence.expressible_by_small_circuit) (opaque_implication_3 : transfer_structure_congruence.diophantine_approximation_and_covering) (M_of : transfer_structure_congruence.step_2_commutator_property) (sep : uniqueness_via_bilinear_form) (property_N : unit_eigenvalue_condition) (fin : exists_torsion_bound) (h_mu_property : expressible_by_small_shifted_circuit.base_data_existence_prop) (S : zeta_measure_structure) :
    stable_subalgebra_implication S := property_S_holds pl lv le_H_plus_one_times_pi field_descent_valuation_3 field_special_element_in_closure c2 abs_le_one_cases m0 opaque_implication_3 M_of sep property_N fin h_mu_property (fixed_point_transfer l_fixes_vector_c le_H_plus_one_times_pi m0 k matrix_entry_bound_conjTranspose direct_sum_submodule_correspondence_instance pc) S

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.bounded_prime_existence
