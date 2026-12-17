import Proofs.polynomial_closure_idempotent
import Proofs.matrix_entry_bounds_3
import Proofs.complex_embedding_compat

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module Filter Topology almost_complex_lattice_automorphic.transfer_structure_congruence MvPolynomial
open almost_complex_lattice_automorphic.E.p_adic_complete_regular hiding map_ad_map ring_hom_map_matVec_mul
open scoped almost_complex_lattice_automorphic.E.p_adic_complete_regular
open E (vector_field_and_frame_conditions rep_pair_admissibility approx_pair_polynomial_approximation_bounds_2 theta_linear_map submodule_extension_structure)
open scoped IntermediateField
variable {l : ℕ} [Fact l.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {k : vector_field_and_frame_conditions} {S : zeta_measure_structure} {C : D.galois_descent_data_approximation_admissibility} {U 𝔱 : nat_le_mul_class D.n} {ε : sq_matrix D.n (def_null_condition l)}
  {g : sq_matrix D.n ℚ_[l]}
omit [Fact l.Prime] in
theorem fixed_point_implies_relation_simple_lie_algebra_realization (c : D.exists_commute 𝔱 = 𝔱) {z} (u : z ∈ real_span_lie 𝔱) : ∀ a ∈ 𝔱, spectral_sl2_analytic D z a := fun a v =>
  mem_span_iff_ad_zero.1 (c.symm ▸ coe_mem_real_span v : int_to_rat_coe a ∈ real_span_lie (D.exists_commute 𝔱)) z u
omit [Fact l.Prime] in
theorem eigenvector_fixed_point_uniqueness (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) {δ : sq_matrix D.n ℚ} (h : D.good_sequence_properties 𝔱 x) (c : D.exists_commute 𝔱 = 𝔱) (f : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∀ z ∈ D.X, W.integrality_conditions_main δ z = z ↔ z = x := by
  have a : ∀ z, W.integrality_conditions_main δ z = z ↔ z ∈ real_span_lie 𝔱 := fun z => ⟨fun e => toR_mem_span_toR.2 fun φ => (f _).2 ((qlinear_map_matrix_vecMul_commute φ δ z).symm.trans
    (congrArg _ e)), fun u => (real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (coe_matrix_vecMul_commute δ b).trans (congrArg int_to_rat_coe ((f b).1 v))) u⟩
  have b : ∀ z ∈ real_span_lie 𝔱, transfer_structure_congruence.root_data_structure D 𝔱 0 z := fun z u => ⟨embedding_zero_transfer_structure_congruence ▸ zero_mem _, fun c' v _ => fixed_point_implies_relation_simple_lie_algebra_realization c u c' v⟩
  exact fun z u => (a z).trans ⟨fun v => bounded_approximation_properties.injectivity_on_fiber galois_gl_finite_fiber_3 (strong_implies_weak_condition h) ⟨u, sub_mem v h.2.2⟩ (b z v) (b x h.2.2), fun e => e ▸ h.2.2⟩
theorem commutation_with_map (h : linear_constraints D g) {X} (c : X ∈ compose_single D.L (def_null_condition l)) : g.map (ack_monotone_add l) * X = X * g.map (ack_monotone_add l) := commute_with_rational_scalars_implies_commute_with_field (fun ω w => by
  rw [← rational_matrix_map_field_hom (ack_monotone_add l), ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (·.map (ack_monotone_add l)) (h ω (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w))) c
theorem span_membership_preserved {V : Set (vec_2 D.n ℚ_[l])} {a} (h : a ∈ Submodule.span ℚ_[l] V) : ε *ᵥ (ack_monotone_add l ∘ a) ∈ span_eps_image ε V :=
  (Submodule.span_le (p := ((span_eps_image ε V).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (def_null_condition l)).compLeft _))).2 (fun _ => scaled_vector_in_span_e7_padic_matrix_and_dense_action) h
omit [Fact l.Prime] in
theorem theta_nonzero_equiv_under_relation (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (s : W.irreducibility_and_nonzero D) {K : Type} [Field K] [CharZero K] {ε : sq_matrix D.n K} (c : ε ∈ compose_single D.L K) (z : ε ≠ 0)
    (σ₀ : ℂ ≃+* K) {v : vec_2 D.n ℂ} (h : ∀ σ : ℂ ≃+* K, ε *ᵥ (σ ∘ v) = 0) : v = 0 := by
  have c' := central_element_map_field_hom σ₀.symm.toRingHom c
  let f := (ε.map σ₀.symm).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft (Fin D.n)
  have q : ∀ x, f (cast_vec_int_to_rat x) = ε.map σ₀.symm *ᵥ LT.A.integer_cast_bound_at_level x := fun x => congrArg _ (funext fun _ => Rat.cast_intCast _)
  refine LT.A.hensel_lemma_style a2 (Θ := ε.map σ₀.symm) (fun a b e => embedding_injective_transfer_structure_congruence (LinearMap.ker_eq_bot (f := f).1 ((s.2 _ fun a b (u : _ *ᵥ p_adic_val ℂ b = 0) =>
    show _ *ᵥ p_adic_val ℂ _ = 0 from ?_).resolve_right fun t => z (Matrix.map_injective σ₀.symm.injective ?_))
      ((q a).trans (e.trans (q b).symm)))) v fun σ => ?_
  · rw [← matrix_rat_cast_vec_mul, ← ad_commutes_with_cast]
    exact (ad_commutes_with_embed c' _ _).trans ((congrArg _ u).trans (mulVec_zero _))
  · refine (ext_iff_mulVec.2 fun w => ?_).trans (Matrix.map_zero _ (map_zero _)).symm
    exact (universal_membership_in_submodule (V := LinearMap.ker (ε.map σ₀.symm).mulVecLin) (fun v => t.ge (Submodule.mem_top (x := v))) w).trans (zero_mulVec w).symm
  · have := (ring_hom_map_matVec_mul σ₀.symm.toRingHom _ _).symm.trans (congrArg _ (h (σ.trans σ₀)))
    exact (congrArg _ (funext fun i => (σ₀.symm_apply_apply _).symm)).trans (this.trans (funext fun _ => map_zero _))
variable (ε C k y) in
def pure_shimura_bounds_composite_structure : Set (sq_matrix D.n (def_null_condition l)) := {s | ∃ g ∈ good_p_adic_elements l C k y, s = term_soudpy ε (g.map (ack_monotone_add l))}
theorem relation_image_theta_series_lie_algebra (zero_set_periodic_point_existence : preconnected_periodic_point) (spectrum_cardinality_limit_preservation_polynomial_approximation_bounds_2 : spectrum_cardinality_limit_preservation_lie_adjugation_intertwining) (approx_norm : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (poly_size_bound : central_element_commutation_transfer_structure_congruence) (ht : uniform_diophantine_structural_data.unipotent_approximation_property S) (h : (S.C D).monotone_predicate_le k y) (pr : unit_coefficient_in_valuation_ring D ε)
    (theta_specialization : Top.complex_structure_matrix D (D.shift_deriv (D.minimal_sub_object y))) {m : ℕ} (hm : ∀ s ∈ pure_shimura_bounds_composite_structure y k (S.C D) ε, (spectrum (def_null_condition l) s).ncard ≤ m) :
    ∃ w_exists, span_eps_image ε (p_adic_span_submodule l (S.C D) k y) ≤ w_exists ∧ w_exists ≤ LinearMap.range ε.mulVecLin ⊓ top_divides_y0 D.L (span_eps_image ε (p_adic_span_submodule l (S.C D) k y)) ∧ Lie.Sub D.L w_exists ∧
      (∀ σ : ℂ ≃+* def_null_condition l, ∃ (s : ℕ) (Z : Fin s → vec_2 D.n ℂ) (b : _), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
        b = ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • unit_conjugate y))) ∧ b ∈ w_exists ∧ ad D.L _ b ^ 3 = ad D.L _ b) ∧
      ∀ b ∈ w_exists, (spectrum (def_null_condition l) (ad D.L _ b)).ncard ≤ m := by
  have c := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 pr.2.1
  have i := pr.1
  have cm := fun g (u : g ∈ good_p_adic_elements l (S.C D) k y) => commutation_with_map (implies_e7_padic_matrix_and_dense_action_2 poly_size_bound u) c
  obtain ⟨𝒮, h_reversed_hasse⟩ := zero_set_periodic_point_existence (def_null_condition l) D.n ⟨⟨pure_shimura_bounds_composite_structure y k (S.C D) ε, by
    rintro _ _ ⟨g, u, rfl⟩ ⟨g', u', rfl⟩
    exact ⟨_, approximation_subgroup_closed_under_mul u u', by rw [Matrix.map_mul, idempotent_interp_multiplicative i (cm g u)]⟩⟩, 1, identity_in_approximation_subgroup h.1, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), idempotent_interp_at_one]⟩
  replace h_reversed_hasse : ∀ g, g ∈ 𝒮 ↔ polynomial_closure (pure_shimura_bounds_composite_structure y k (S.C D) ε) g := h_reversed_hasse
  let 𝒢 : Submonoid (sq_matrix D.n (def_null_condition l)) := ⟨⟨{s | parabolic_automorphism_structure D.L s ∧ s * ε = ε * s ∧ s ∈ 𝒮 ∧ ∃ s' ∈ 𝒮, s * s' = 1},
    fun {a b} ⟨a1, a2, a3, a', a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, b', block_matrix_assembly, le_two_pow_T⟩ => ⟨a1.mul bound_iterated, Commute.mul_left a2 k_leq_R_bound, mul_mem a3 card_le_two_pow_T, _, mul_mem block_matrix_assembly a_le_t_minus_invR_times_J_with_Q,
      by rw [mul_assoc, ← mul_assoc b, le_two_pow_T, one_mul, ackermann_bound_by_A]⟩⟩, (nilpotent_ad_submonoid D.L).one_mem.2, Commute.one_left ε, one_mem _, 1, one_mem _, mul_one 1⟩
  let T : Set (vec_2 D.n (def_null_condition l)) := {b | ε *ᵥ b = b ∧ ∃ g : ℕ → _, (∀ j, g j ∈ 𝒢) ∧
    Tendsto (fun j => (ack_monotone_add l (l ^ (j + 1)))⁻¹ • (g j - 1)) atTop (𝓝 (ad D.L _ b))}
  have iterate_f_bound : ∀ V : is_symplectic_form D.n (def_null_condition l), (∀ s ∈ 𝒢, ∀ v ∈ V, s *ᵥ v ∈ V) → Submodule.span _ T ≤ top_divides_y0 D.L V := fun V e =>
    Submodule.span_le.2 fun b ⟨_, g, u, t⟩ => predicate_iff.2 fun v w => tendsto_smul_diff_implies_action_in_submodule t fun j => sub_mem (e _ (u j) v w) w
  have g1 : ∀ g ∈ good_p_adic_elements l (S.C D) k y, term_soudpy ε (g.map (ack_monotone_add l)) ∈ 𝒢 := fun g u => by
    obtain ⟨g', u', e⟩ := approximation_subgroup_has_inverses u
    exact ⟨idempotent_preserves_unitary c i (matrix_set_preserved_under_ring_hom (ack_monotone_add l) (approximation_subgroup_elements_dense u)), (idempotent_interp_right_absorb i (cm g u)).trans (idempotent_interp_left_absorb i).symm, (h_reversed_hasse _).2 fun Q q => q _ ⟨g, u, rfl⟩, _,
      (h_reversed_hasse _).2 fun Q q => q _ ⟨g', u', rfl⟩, by
        rw [← idempotent_interp_multiplicative i (cm g u), ← Matrix.map_mul, mul_eq_one_comm.1 e, Matrix.map_one _ (map_zero _) (map_one _), idempotent_interp_at_one]⟩
  refine ⟨Submodule.span _ T, span_bound_via_scaled_vectors (le_V (V := ((Submodule.span _ T).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (def_null_condition l)).compLeft _)) fun ω w g u a ⟨e, e0, t⟩ => show ε *ᵥ (ack_monotone_add l ∘ _) ∈ Submodule.span _ T from ?_),
    le_inf (Submodule.span_le.2 fun b u => ⟨b, u.1⟩) (iterate_f_bound _ fun s u => ?_), fun a u => predicate_iff.1 (iterate_f_bound _ (fun s u => ?_) u),
    fun σ => ?_, fun b u => ?_⟩
  · obtain ⟨z, q⟩ := idempotent_times_element_is_scalar_multiple D.mem c i pr.2.2 (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w))
    rw [ring_hom_map_matVec_mul, mulVec_mulVec, show (theta_linear_map ω).map _ = _ from rational_matrix_map_field_hom _ ω, q, smul_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨by rw [mulVec_mulVec, i], fun j => term_soudpy ε ((g ^ (e * l ^ (j + 1))).map (ack_monotone_add l)),
      fun j => g1 _ (pow_mem (S := (⟨⟨good_p_adic_elements l (S.C D) k y, approximation_subgroup_closed_under_mul⟩, identity_in_approximation_subgroup h.1⟩ : Submonoid _)) u _), ?_⟩)
    rw [ad_embed_eq_mapMatrix c, ← map_ad_map]
    refine (tendsto_matrix_product tendsto_const_nhds ((((continuous_id.matrix_map ring_hom_continuous).tendsto _).comp t).comp (tendsto_add_atTop_nat 1))).congr fun j => ?_
    beta_reduce
    rw [term_soudpy, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg, ← mul_sub_one, ← mul_smul_comm]
    exact congrArg _ (Matrix.ext fun p q => by simp [one_apply, apply_ite (ack_monotone_add l)])
  · refine show s ∈ E.mod_three_cancellation_stabilizer.compatible_embedding_structure _ _ from ((h_reversed_hasse s).1 u.2.2.1).linear_combination_of_evaluations ?_
    rintro _ ⟨g, u, rfl⟩
    refine fun v m => Submodule.mem_comap.1 (span_bound_via_scaled_vectors (N := Submodule.comap (mulVecLin (term_soudpy ε (g.map (ack_monotone_add l)))) _) (fun a w => ?_) m)
    rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, idempotent_interp_right_absorb i (cm g u), ← mulVec_mulVec, ← ring_hom_map_matVec_mul]
    exact scaled_vector_in_span_e7_padic_matrix_and_dense_action (stable_under_g poly_size_bound u a w)
  · obtain ⟨a1, a2, a3, s', a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := id u
    have iterate_ack_four_le_ack_six := mul_eq_one_comm.1 ackermann_bound_by_A
    refine (Submodule.span_le (s := T) (p := Submodule.comap s.mulVecLin (Submodule.span _ T))).2 fun b ⟨e, g, v, t⟩ => Submodule.subset_span ⟨by
      rw [mulVecLin_apply, mulVec_mulVec, ← a2, ← mulVec_mulVec, e], fun j => s * g j * s', fun j => mul_mem (mul_mem u (v j))
        ⟨a1.action_preserves_membership ackermann_bound_by_A, by rw [← mul_one (s' * ε), ← ackermann_bound_by_A, ← mul_assoc, mul_assoc s', ← a2, ← mul_assoc, iterate_ack_four_le_ack_six, one_mul], a_le_t_minus_invR_times_J_with_Q, s, a3, iterate_ack_four_le_ack_six⟩, ?_⟩
    rw [mulVecLin_apply, a1.ad_linear_expansion ackermann_bound_by_A]
    refine (tendsto_matrix_product (tendsto_matrix_product tendsto_const_nhds t) tendsto_const_nhds).congr fun j => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, ackermann_bound_by_A]
  · obtain ⟨s, Z, b, one_point_weighted_sum_probabilistic_independence_bounds, e, card_le_two_pow_T, H⟩ := main_approximation_existence_e7_padic_matrix_and_dense_action ht h σ
    obtain ⟨A, A1, A2⟩ := height_range_card (D.shift_deriv (D.minimal_sub_object y))
    choose f hf using fun j => universal_membership_in_submodule (V := gamma_existence_2 D.L (map_int_poly_to_rat (def_null_condition l) A)) (fun v => span_membership_in_submodule (by
      rintro _ ⟨ω, w, a, u, rfl⟩
      rw [← A2 a u, ← matrix_rat_cast_vec_mul, ← matrix_rat_cast_vec_mul]
      exact central_element_mulvec_in_stabilizer (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w)) _) v (theta_specialization.2 trivial)) (Pi.single j 1)
    let F := LinearMap.mulLeft _ ε ∘ₗ (transposeLinearEquiv _ _ (def_null_condition l) _).toLinearMap ∘ₗ (ofLinearEquiv (def_null_condition l)).toLinearMap ∘ₗ LinearMap.pi f
    have hF : ∀ g, (∀ X ∈ compose_single D.L (def_null_condition l), g * X = X * g) → F (g * map_int_poly_to_rat _ A) + (1 - ε) = term_soudpy ε g := fun g q =>
      congrArg (ε * · + (1 - ε)) (Matrix.ext fun p j => (congrFun (hf j g q) p).trans (by simp))
    have h_weighted_homogeneous : ad D.L _ (ε *ᵥ b) ^ 3 = ad D.L _ (ε *ᵥ b) := by
      rw [ad_embed_eq_mapMatrix c, Commute.mul_pow (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c b), card_le_two_pow_T, pow_three, i, i]
    have m : ∀ z ≠ 0, filter_mul_step (ad D.L _ (ε *ᵥ b)) z ∈ 𝒮 := fun z z0 => (h_reversed_hasse _).2 (by
      rw [ad_embed_eq_mapMatrix c, ← involutory_matrix_idempotent_compat i (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c b), ← hF _ fun X q => involutory_matrix_commutes (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 q b).symm]
      exact (H A A1 z z0).map F _ fun _ ⟨g, u, e⟩ => ⟨g, u, e ▸ hF _ fun X => commutation_with_map (implies_e7_padic_matrix_and_dense_action_2 poly_size_bound u)⟩)
    exact ⟨s, Z, _, fun i => (one_point_weighted_sum_probabilistic_independence_bounds i).2, congrArg _ e, Submodule.subset_span ⟨by rw [mulVec_mulVec, i], _, fun j => ⟨involutory_ad_unitary h_weighted_homogeneous (drop_prefix_x j).2,
      involutory_matrix_commutes (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c _).symm, m _ (drop_prefix_x j).2, _, m _ (inv_ne_zero (drop_prefix_x j).2), involutory_matrix_inverse h_weighted_homogeneous (drop_prefix_x j).2⟩, taylor_log_derivative_converges_to_H _ drop_prefix_x ring_hom_powers_tendsto_zero⟩, h_weighted_homogeneous⟩
  · obtain ⟨𝒬, q⟩ := approx_norm D.n m
    refine spectrum_cardinality_limit_preservation_polynomial_approximation_bounds_2 _ _ m 𝒢 _ (fun j => (drop_prefix_x j).1) ring_hom_powers_tendsto_zero (fun s u => (q _ s).2 fun Q v => ?_) _
      (Submodule.span_mono (Set.image_subset_iff.2 fun _ u => u.2) (Submodule.apply_mem_span_image_of_mem_span (ad_linear_map_simultaneous_diagonalization_lie D.L _) u))
    simp only [aeval_def, eval₂_eq_eval_map] at q ⊢
    exact (h_reversed_hasse s).1 u.2.2.1 _ fun a w => (q _ a).1 (hm a w) Q v
theorem spectrum_cardinality_monotonicity (approx_norm : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (g₀ : sq_matrix D.n ℚ_[l]) : ∃ J, ∀ g : sq_matrix D.n ℚ_[l], ‖g - g₀‖ ≤ ‖(l : ℚ_[l])‖ ^ J →
    (spectrum (def_null_condition l) (term_soudpy ε (g₀.map (ack_monotone_add l)))).ncard ≤ (spectrum (def_null_condition l) (term_soudpy ε (g.map (ack_monotone_add l)))).ncard := by
  rcases e : (spectrum (def_null_condition l) (term_soudpy ε (g₀.map (ack_monotone_add l)))).ncard with _ | m
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩
  obtain ⟨𝒬, q⟩ := approx_norm D.n m
  simp only [aeval_def, eval₂_eq_eval_map] at q
  obtain ⟨Q, u⟩ := not_forall.1 ((q _ _).not.1 (m.lt_succ_self.trans_eq e.symm).not_ge)
  obtain ⟨r, p, b⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun ((continuous_eval (map (algebraMap ℤ (def_null_condition l)) Q)).comp (continuous_pi
    fun i : Fin D.n × Fin D.n => (((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map ring_hom_continuous)).add
      (continuous_const (y := 1 - ε))).matrix_elem i.1 i.2)) (continuous_const (y := 0))) g₀ (Classical.not_imp.1 u).2
  obtain ⟨J, j⟩ := (reversed_projection (l := l) 1 p).exists
  exact ⟨J, fun g d => not_le.1 fun w => b (mem_ball_iff_norm.2 (d.trans_lt (mul_one (‖(l : ℚ_[l])‖ ^ J) ▸ j)))
    ((q _ _).1 w Q (Classical.not_imp.1 u).1)⟩
theorem spectrum_bound_via_adjoint (c : ε ∈ compose_single D.L (def_null_condition l)) (i : ε * ε = ε) {a v} (m : g ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a}) (z : v ≠ 0)
    (e : g *ᵥ v = v) (e' : ad D.L ℚ_[l] a *ᵥ v = 0) :
    (spectrum (def_null_condition l) (term_soudpy ε (g.map (ack_monotone_add l)))).ncard ≤ (spectrum (def_null_condition l) (ad D.L _ (ε *ᵥ (ack_monotone_add l ∘ a)))).ncard := by
  obtain ⟨P, t, e1, e2⟩ : ∃ (P : Polynomial (def_null_condition l)) (t : ℚ_[l]), g *ᵥ v = t • v ∧
      ε * g.map (ack_monotone_add l) + ack_monotone_add l t • (1 - ε) = Polynomial.aeval (ε * ad D.L _ (ack_monotone_add l ∘ a)) P ∧ g.map (ack_monotone_add l) * ε = ε * g.map (ack_monotone_add l) := by
    clear e
    induction m using Algebra.adjoin_induction with
    | mem g m => exact ⟨.X, 0, by rw [m, e', zero_smul], by rw [m, map_ad_map, map_zero, zero_smul, add_zero, Polynomial.aeval_X],
        by rw [m, map_ad_map, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c]⟩
    | algebraMap t =>
      have : (algebraMap ℚ_[l] (sq_matrix D.n ℚ_[l]) t).map (ack_monotone_add l) = ack_monotone_add l t • 1 := Matrix.ext fun p q => by
        rw [map_apply, algebraMap_matrix_apply, Matrix.smul_apply, one_apply]
        split_ifs
        exacts [(mul_one _).symm, (map_zero _).trans (mul_zero _).symm]
      exact ⟨Polynomial.C (ack_monotone_add l t), t, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by
        rw [this, Polynomial.aeval_C, mul_smul_comm, ← smul_add, mul_one, add_sub_cancel, Algebra.algebraMap_eq_smul_one (ack_monotone_add l t)],
        by rw [this, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]⟩
    | add a b _ _ p q =>
      obtain ⟨P, t, p1, p2, two_pow_le_ack_three⟩ := p
      obtain ⟨Q, s, q_bracket_bound, pm_identity, ev_negation_identity⟩ := q
      rw [Matrix.map_add _ (map_add _)]
      exact ⟨P + Q, t + s, by rw [add_mulVec, p1, q_bracket_bound, add_smul], by rw [map_add, map_add, ← p2, ← pm_identity, mul_add, add_smul]; abel,
        by rw [add_mul, mul_add, two_pow_le_ack_three, ev_negation_identity]⟩
    | mul a b _ _ p q =>
      obtain ⟨P, t, p1, p2, two_pow_le_ack_three⟩ := p
      obtain ⟨Q, s, q_bracket_bound, pm_identity, ev_negation_identity⟩ := q
      have h : ε * a.map (ack_monotone_add l) * ε = ε * a.map (ack_monotone_add l) := by rw [mul_assoc, two_pow_le_ack_three, ← mul_assoc, i]
      rw [Matrix.map_mul]
      refine ⟨P * Q, t * s, by rw [← mulVec_mulVec, q_bracket_bound, mulVec_smul, p1, smul_smul, mul_comm], ?_, Commute.mul_left two_pow_le_ack_three ev_negation_identity⟩
      rw [map_mul, map_mul, ← p2, ← pm_identity]
      simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      module
  obtain rfl : t = 1 := smul_left_injective _ z (e1.symm.trans (e.trans (one_smul _ v).symm))
  haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 z).choose⟩
  rw [map_one, one_smul] at e2
  rw [term_soudpy, e2.1, ad_embed_eq_mapMatrix c, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)]
  exact Set.ncard_image_le (finite_spectrum _)

theorem finite_type_embedding_into_complex (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (opaque_implication_3 : diophantine_approximation_and_covering) (poly_size_bound : central_element_commutation_transfer_structure_congruence) (zero_set_periodic_point_existence : preconnected_periodic_point) (spectrum_cardinality_limit_preservation_polynomial_approximation_bounds_2 : spectrum_cardinality_limit_preservation_lie_adjugation_intertwining) (approx_norm : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (theta_log_map : p_adic_log_spectrum_bound)
    (product_at_index_definition : invariant_element_integral_closure) (fr : approximation_by_cyclotomic) (f_preserves_bound : uniform_diophantine_structural_data.prime_existence_in_cover) (span_of_algebra_map_image : diophantine_valuation_approximation.existence_with_prime_r0 S) (ht : uniform_diophantine_structural_data.unipotent_approximation_property S) (h_mu_property : E.base_data_existence_prop S) (iso : def_conjecture_hypothesis_coercions_4 S) : existence_of_descent_subspace S := by
  intro D U₀ y k l _ ε ite_choice cr mt basis_product integrable_fderiv_smul pr h_extended_model_2
  have c := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 pr.2.1
  have base_step : l.Prime := Fact.out
  obtain ⟨r₀, _, r2, submatrix_2⟩ := f_preserves_bound D U₀ ite_choice
  obtain ⟨c₀, c', ζ, -, az, H⟩ := span_of_algebra_map_image D (let ⟨_, E, p, a, _⟩ := ite_choice; ⟨E, p, a⟩) r₀ r2
  have := integrable_fderiv_smul.2.1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨k₁, matrix_right_inverse, i_two_ge_one, n1⟩ := product_at_index_definition D _ (k ⊔ ℚ⟮ζ⟯) y (r₀ * l ^ 2) (condition_k_monotone_in_k integrable_fderiv_smul le_sup_left inferInstance) (Nat.mul_pos (by omega) (one_le_pow_2 2))
  obtain ⟨g₀, ⟨u₀, ⟨σ₀, f₀, m₀⟩, t₀⟩, e₀⟩ := Nat.sSup_mem (s := (fun g => (spectrum (def_null_condition l) (term_soudpy ε (g.map (ack_monotone_add l)))).ncard) '' good_p_adic_elements l (S.C D) k₁ y)
    ⟨_, 1, identity_in_approximation_subgroup integrable_fderiv_smul.1, rfl⟩ ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ matrix_spectrum_cardinality_bound _⟩
  obtain ⟨w_exists, h1, h2, h3, h4, h5⟩ := relation_image_theta_series_lie_algebra zero_set_periodic_point_existence spectrum_cardinality_limit_preservation_polynomial_approximation_bounds_2 approx_norm poly_size_bound ht i_two_ge_one pr (by rw [mt, ((field_descent_valuation_3 D U₀ y).2 basis_product.1.1).2.1]; exact ite_choice.1)
    fun _ ⟨g, u, e⟩ => e₀.ge.trans' (le_csSup ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ matrix_spectrum_cardinality_bound _⟩ ⟨g, u, congrArg (fun s => (spectrum (def_null_condition l) s).ncard) e.symm⟩)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := spectrum_cardinality_monotonicity (ε := ε) approx_norm g₀
  obtain ⟨k₂, matrix_left_inverse, inv_gamma_mul_eq_one, shift_two⟩ := product_at_index_definition D _ k₁ y (l ^ J) i_two_ge_one (one_le_pow_2 J)
  obtain ⟨η, hη⟩ := condition_k_implies_exists_eta i_two_ge_one
  obtain ⟨r, height_zero_real, -, hg⟩ := (h_mu_property D).choose_spec y k₁ η i_two_ge_one hη
  obtain ⟨p, v, cp, pd, integrated_slice_measure⟩ := fr k₂ σ₀ (r * (c'.factorial * (15 * l))) inv_gamma_mul_eq_one.2.1 (by have := base_step.pos; positivity)
  rw [v.hp.1.dvd_mul, v.hp.1.dvd_mul, not_or, not_or, v.hp.1.dvd_factorial, ← v.hp.1.coprime_iff_not_dvd (n := 15 * l)] at pd
  have fv1 : ∀ a ∈ k₁, v.σ a = a := fun a u => (integrated_slice_measure a (matrix_left_inverse u)).trans (f₀ a u)
  obtain ⟨γ, mγ⟩ := (opaque_implication_3 D _ k₁ y i_two_ge_one).2.1 v.σ fv1
  obtain ⟨g, tg⟩ := coherent_sequence_yields_group_element (l := l) mγ
  have gg : g ∈ good_p_adic_elements l (S.C D) k₁ y := ⟨γ, ⟨_, fv1, mγ⟩, tg⟩
  have W_cubed_zero := ((S.C D).wf _ _ _ _ mγ).2.2.2.1
  obtain ⟨E, e, x, w, 𝔱, δ₀, δ, L, -⟩ := H p v y γ cp (submatrix_2 y integrable_fderiv_smul.1 (mt ▸ (projection_satisfies_relation integrable_fderiv_smul.1).2.2)) (relation_M_transitive (W_cubed_zero _ _ (Nat.mul_pos (by omega)
    (one_le_pow_2 2)) (dvd_mul_right _ _)) (approx_cong_of_dvd (dvd_mul_right _ _) (n1 γ ⟨_, fv1, mγ⟩))) (not_le.1 pd.2.1)
    (fv1 ζ (matrix_right_inverse (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ ζ)))) (hg p v pd.1 fv1) mγ
  have matrix_entry_bound_conjTranspose : D.exists_commute 𝔱 = 𝔱 := Submodule.ext fun b => mem_iff_ad_zero.trans (L.tor.2.1 b).symm
  have lv : ∀ i, frobenius_lift_framework.OpSubgroupStructure p (15 ^ 3 * l ^ i) := fun i => ⟨Nat.mul_pos (by norm_num) (one_le_pow_2 i), Dvd.dvd.mul_right (by decide) _,
    Nat.Coprime.mul_left (pd.2.2.coprime_mul_right_right.symm.pow_left 3) (pd.2.2.coprime_mul_left_right.symm.pow_left i)⟩
  have matrix_to_complex : ∀ j, w (15 ^ 3 * l ^ j) ∈ D.tag_of 3 ∧ congruent_mod_n (l ^ j) (w (15 ^ 3 * l ^ j)).1 (w (15 ^ 3 * l ^ (j + 1))).1 := fun j =>
    ⟨(L.galois_equivariant_pair_implies_approx_sequence _ (lv j)).1, approx_cong_of_dvd (dvd_mul_left _ _) ((L.galois_equivariant_pair_implies_approx_sequence _ (lv j)).2 _ (lv _) (mul_dvd_mul_left _ (pow_dvd_pow l j.le_succ)))⟩
  obtain ⟨W, exists_niilpotent_element_with_eigenvalue_condition⟩ := cauchy_sequence_exists_limit (l := l) fun j => (matrix_to_complex j).2
  have mul_W_is_zero := (convergent_sequence_implies_lie matrix_to_complex exists_niilpotent_element_with_eigenvalue_condition).1
  obtain ⟨ring_homomorphism_composition_special_vectors_and_weights, h_in_w_prime, scaled_height⟩ := stability_inverse mul_W_is_zero
  obtain ⟨N, -, diagonal_twist⟩ := L.reg.2
  obtain ⟨k₃, iterate_three_eq_compose, -⟩ := (iso D cr).choose_spec x δ₀ N L.reg.1 diagonal_twist L.tor.1.1 (eigenvector_fixed_point_uniqueness galois_gl_finite_fiber_3 L.tor.1 matrix_entry_bound_conjTranspose L.tor.2.2)
  have := i_two_ge_one.2.1
  have := iterate_three_eq_compose.2.1
  have le : ∀ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' → p_adic_span_submodule l (S.C D) k' y = p_adic_span_submodule l (S.C D) k y := fun k' f =>
    (monotone_in_k_e7_padic_matrix_and_dense_action_3 theta_log_map integrable_fderiv_smul.2.1).antisymm (monotone_in_k_e7_padic_matrix_and_dense_action_3 theta_log_map f)
  rw [le k₁ i_two_ge_one.2.1] at h1 h2
  obtain ⟨⟨a, la⟩, lq⟩ := theta_log_map _ D.L l g ⟨_, D.mem⟩ (g_is_admissible gg)
  have fx : ∀ t ∈ 𝔱, g *ᵥ W *ᵥ option_elim_nat t = W *ᵥ option_elim_nat t := fun t u => (mulVec_mulVec _ _ _).trans (padic_matrix_convergence.on (padic_matrix_convergence.mul tg exists_niilpotent_element_with_eigenvalue_condition) exists_niilpotent_element_with_eigenvalue_condition (fun A q j i => by
    have := dvd_add (approx_cong_vec_mul (W_cubed_zero _ _ (lv j).1 (dvd_mul_left _ _)) ((w (15 ^ 3 * l ^ j)).1 *ᵥ A) i)
      ((Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (L.fix _ (lv j) A q i))
    rwa [← Pi.add_apply, sub_add_sub_cancel, mulVec_mulVec] at this) u)
  obtain ⟨t, u, t0⟩ := (Submodule.ne_bot_iff 𝔱).1 fun z => basis_product.1.2 (eq_bot_iff.2 fun b _ => z.le ((L.tor.2.1 b).2 fun a u => by
    rw [(Submodule.mem_bot ℚ).1 (z.le u), ad_zero_simultaneous_diagonalization_lie, zero_mulVec]))
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ b ∈ w_exists, (spectrum (def_null_condition l) (ad D.L _ b)).ncard ≤ (spectrum (def_null_condition l) (ad D.L _ (ε *ᵥ (ack_monotone_add l ∘ a)))).ncard := fun b q => by
    obtain ⟨u', m', e'⟩ := (S.C D).inv _ _ _ _ m₀
    obtain ⟨g', t'⟩ := coherent_sequence_yields_group_element (l := l) m'
    have i' := mul_eq_one_comm.1 (((padic_matrix_convergence.mul t' t₀).eq (.const 1) fun j => e' _ (one_le_pow_2 j)).trans padic_matrix_one_map)
    refine ((h5 b q).trans (left_kernel_of_one_minus_eps g ?_)).trans (spectrum_bound_via_adjoint c pr.1 ((lq a la).2.2 (norm_bound_implies_convergence (j := 0) (norm_bound_by_l_power_j (fun u q =>
      ⟨_, Nat.mul_pos (by omega) (one_le_pow_2 2), dvd_mul_left _ _, n1 u q⟩) gg))) (fun z => t0 (funext fun i => Rat.cast_eq_zero.1
        (congrFun (show option_elim_nat (l := l) t = 0 by rw [← one_mulVec (option_elim_nat t), ← h_in_w_prime, ← mulVec_mulVec, z, mulVec_zero]) i))) (fx t u)
          (ad_annihilates_fixed_vector la (fx t u)))
    rw [show g - g₀ = g₀ * (g' * g - 1) by rw [mul_sub, ← mul_assoc, i', one_mul, mul_one]]
    exact (coordinate_cell ((nat_le_pow_T zero_le_one).2 (padic_matrix_convergence.extract_witness_from_existential_bounded_field_degree_framework t₀)) _).trans ((nat_le_pow_T (by positivity)).2 (norm_bound_by_l_power_j (fun u q => ⟨_, one_le_pow_2 J, dvd_rfl, shift_two u q⟩)
      ⟨_, ⟨v.σ.trans σ₀.symm, fun z q => σ₀.symm_apply_eq.2 (integrated_slice_measure z q), (S.C D).mul _ _ _ _ _ _ _ mγ m'⟩, padic_matrix_convergence.mul t' tg⟩))
  have a0 : ε *ᵥ (ack_monotone_add l ∘ a) ∈ h_extended_model_2 := scaled_vector_in_span_e7_padic_matrix_and_dense_action (le k₁ i_two_ge_one.2.1 ▸ lie_mem' gg la)
  refine ⟨k₁ ⊔ k₃, p, v, E, x, fun j => w (15 ^ 3 * l ^ j), 𝔱, W, w_exists, _, ⟨a0, ?_⟩, ⟨⟨ite_choice, cr, mt, basis_product, pd.2.2⟩,
    ⟨condition_k_monotone_in_k i_two_ge_one le_sup_left inferInstance, condition_k_monotone_in_k iterate_three_eq_compose le_sup_right inferInstance, L.tor.1, matrix_entry_bound_conjTranspose⟩, fun j => ⟨(matrix_to_complex j).1, (matrix_to_complex j).2, by
      rw [mul_pow, ← pow_mul, mul_comm j]; exact (L.step _ (lv _)).2⟩, exists_niilpotent_element_with_eigenvalue_condition.congr fun _ => (integral_matrix_cast_to_l_adic _).symm⟩, le _ inferInstance,
    fun z => ?_, h1, h2, h3, fun σ => let ⟨s, Z, _, a, b, c, _⟩ := h4 σ; ⟨s, Z, a, b ▸ c⟩, max_bound_bounded_arithmetic_instances_3_2⟩
  · have := annihilated_vector_in_span_of_ad_images (U := 𝔱) (y := W⁻¹ *ᵥ a) fun t u => by
      rw [← one_mulVec (p_adic_val _ t), ← h_in_w_prime, ← mulVec_mulVec, ← parabolic_automorphism_structure.commutator_x scaled_height.2, ad_antisymmetric_simultaneous_diagonalization_lie, show _ *ᵥ W *ᵥ p_adic_val _ t = 0 from ad_annihilates_fixed_vector la (fx t u),
        neg_zero, mulVec_zero]
    rw [← one_mulVec a, ← ring_homomorphism_composition_special_vectors_and_weights, ← mulVec_mulVec]
    rw [matrix_entry_bound_conjTranspose] at this
    generalize W⁻¹ *ᵥ a = b at this
    exact span_membership_preserved (Submodule.apply_mem_span_image_of_mem_span W.mulVecLin this)
  · rw [(Submodule.mem_bot _).1 (z.le a0), ad_zero_simultaneous_diagonalization_lie] at max_bound_bounded_arithmetic_instances_3_2
    haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 t0).choose⟩
    rw [spectrum.zero_eq, Set.ncard_singleton] at max_bound_bounded_arithmetic_instances_3_2
    have y0_in_domain_X := theta_nonzero_equiv_under_relation a2 (implies_e7_padic_matrix_and_dense_action_3 cr) c (fun z => pr.2.2.1.1 (by simp [z])) (almost_complex_lattice_automorphic.E.ultrametric_frobenius_embedding.complex_padic_algcl_ring_equiv l).some (v := -I • unit_conjugate y) fun σ => by
      obtain ⟨s, Z, b, one_point_weighted_sum_probabilistic_independence_bounds, e, m, card_le_two_pow_T⟩ := h4 σ
      have index_three : b = 0 := by_contra fun z => by
        have u : ∀ t : def_null_condition l, t ≠ 0 → IsUnit (algebraMap _ _ t - ad D.L _ b) := fun t t0 => by_contra fun q => t0
          ((Set.ncard_le_one (finite_spectrum _)).1 (max_bound_bounded_arithmetic_instances_3_2 b m) t q 0 (spectrum.zero_mem _ fun q => z
            ((mulVec_injective_iff_isUnit.2 q) ((ad_self_zero b).trans (mulVec_zero _).symm))))
        refine z (ad_trivial_kernel D.mem (((u 1 one_ne_zero).mul (u (-1) (by simp))).mul_right_eq_zero.1 ?_))
        rw [map_neg, map_one, ← sub_eq_zero.2 card_le_two_pow_T]
        noncomm_ring
      have q := prod_nilpotent_elements_in_submonoid one_point_weighted_sum_probabilistic_independence_bounds (P := nilpotent_ad_submonoid D.L ⊓ Submonoid.centralizer (compose_single D.L ℂ)) fun i a => ⟨a, fun X q => ((Commute.one_right X).add_right
        (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 q (Z i))).add_right ((Commute.pow_right (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 q (Z i)) 2).smul_right _)⟩
      have pm_identity := congrArg (·.map σ.toRingHom) (q.2 _ (central_element_map_field_hom σ.symm.toRingHom c))
      simp only [Matrix.map_mul] at pm_identity
      rw [show (ε.map σ.symm.toRingHom).map σ.toRingHom = ε from Matrix.ext fun _ _ => σ.apply_symm_apply _] at pm_identity
      refine mulVec_injective_iff_isUnit.2 (lie_element_map_ring_hom σ.toRingHom q.1).1 ?_
      rw [mulVec_zero, mulVec_mulVec, ← pm_identity, ← mulVec_mulVec, ← index_three, e]
      exact congrArg _ (ring_hom_map_matVec_mul σ.toRingHom _ _).symm
    refine basis_product.1.2 (mt ▸ le_bot_iff.1 (sInf_le ⟨(bounded_lattice_approximation.trivial_submodule_point_properties integrable_fderiv_smul.1).2.1, ?_⟩))
    rw [show y = 0 from funext fun i => by simpa [unit_conjugate] using congrFun y0_in_domain_X i]
    exact zero_mem _
end almost_complex_lattice_automorphic.E7
