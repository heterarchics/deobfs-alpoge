import Proofs.adic_lift_induction
import Proofs.poly_resultant_compat

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Matrix Filter almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
variable {n l m p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}

theorem main_result : def_covering_existence := fun p _ _ _ _ _ _ _ _ _ V _ hp pa P complex_coeq_id proper_subgroup_existence _ etale_and_subring n d u =>
  have := pa.2
  fderiv_norm_bound hp pa.1 P (fun c => complex_coeq_id.ne (by simpa using (V.valuation_eq_one_iff _).1 c)) proper_subgroup_existence etale_and_subring n d u
theorem approximation_lift_adic_completion_fundamentals (G : hypothesis_structure_nonzero_weights H μ S) (i : Function.Injective η) {g : sq_matrix n R} (a : weight_condition_and_lattice_diff H Λ (g.map η)) : weight_condition_and_lattice_diff H Λ g := by
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (.of_mul_eq_one g.det (i ?_)), fun x => Matrix.map_injective i ?_⟩,
    fun r c e => a.2 r c ((map_ne_zero_iff _ i).2 e)⟩
  · have := congrArg (fun M => (M * g.map η).det) (transpose_times_L_equals_L_times_inverse a)
    simp only [nonsing_inv_mul_cancel_right _ _ (bounded_det_F a), det_mul, det_transpose] at this
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply]
    exact G.k.mul_left_cancel (by linear_combination this)
  · simpa only [Matrix.map_mul, ← map_ad_map, ← phi_mul_vec_compat] using a.1.2 (η ∘ x)
theorem regularity_lift (G : hypothesis_structure_nonzero_weights H μ S) (r : IsRegular (p : S)) (sat : ∀ z, (p : S) ∣ η z → (p : R) ∣ z) (i : Function.Injective η)
    {M : sq_matrix n R} (a : index_type_third_coproduct p H μ Λ (M.map η)) : index_type_third_coproduct p H μ Λ M := by
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := a
  choose g hg using fun i j => dvd_lift_of_regular r sat _ (M i j) ⟨k i j, (congrFun₂ matrix_left_inverse i j).trans (diagonal_mul _ k i j)⟩
  have e : M = weight_condition_commute_frobenius p H μ R * of g := Matrix.ext fun i j => by rw [weight_condition_commute_frobenius, diagonal_mul]; exact hg i j
  rw [e, Matrix.map_mul, map_weight_support_and_adic_conditions_4] at matrix_left_inverse
  exact ⟨_, approximation_lift_adic_completion_fundamentals G i (regular_element_cancellation_weight_support_and_adic_conditions r matrix_left_inverse ▸ matrix_right_inverse), e⟩
theorem automorphism_property_from_embedding_extension : algebra_extension_step := fun _ _ H s => by
  obtain ⟨c, c0, g⟩ := lift_preserves_property_probabilistic_independence_bounds s
  obtain ⟨c', -, g'⟩ := special_theta_set _ _ H s
  refine ⟨c + c', by omega, fun Λ p μ hp l w m R S _ _ a b η o global_lift_condition r h galois_span lc e => ?_⟩
  have o' := lift_condition_for_members galois_span
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨two_pow_le_ack_three, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := regular_implies_property_adic_completion_fundamentals hp p2 o.pad.1
  have T' := regular_implies_property_adic_completion_fundamentals hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, fiber_norm_scaling⟩ := main_result_inductive_hypothesis p m R a.t hp r
  obtain ⟨r', inj, -⟩ := fiber_norm_scaling S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.error_bound_for_injective_evaluation pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (map_ad_map η _)
  have hj : ∀ u, o'.small_nats_distinct_mod_p_private.cons_vector u = (o.small_nats_distinct_mod_p_private.cons_vector u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [differential_matrix_data.cons_vector, differential_matrix_data.cons_vector, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := galois_span.wn
  have gamma_existence_2 : ∀ E, 0 < E → ∀ j, o.small_nats_distinct_mod_p_private.abs_val_le_pow p j (8 * E + j / E) := fun E mu_prime_at_base j I y u v =>
    (max_distance T' o'.small_nats_distinct_mod_p_private o'.etale_and_subring o'.dt (fun f => Ideal.mem_span_singleton.1 (galois_span.pad.2 f)) (fun i => o'.error_bound_for_injective_evaluation pS (b.d i))
      (fun i => (galois_span.flat i).trans (congrArg (· * b.G) (ad_sum_linearity _))) (G' := k⁻¹ * weight_condition_commute_frobenius p H (-μ) S) (by
        have := G.neg_2.product_mu_neg_mu (p := p)
        rw [neg_neg] at this
        rw [matrix_left_inverse, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (bounded_det_F matrix_right_inverse),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E mu_prime_at_base j I y u v).elim fun Q q => hensel_lemma_style hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E mu_prime_at_base => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ p_lifts_to_ring => ?_⟩
  · choose Q q using gamma_existence_2 E mu_prime_at_base _ I rfl
    exact ⟨of Q, o.coincidence _ ▸ Matrix.ext q⟩
  obtain ⟨φ', h_conj_witness_2, cm⟩ := lift_conjugation_transfer hp r' o.etale_and_subring r'.etale_and_subring p_lifts_to_ring
  have bounded_index_implies_property : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', h_eq_8, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b galois_span S φ' (.id S) o'.pad h_conj_witness_2
  obtain ⟨wn, fl, -⟩ := f2 G' h_eq_8
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [derivation_compatibility_condition_p_adic_valuation_galois_2, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← bounded_index_implies_property, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.list_to_fin_function k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have gamma_bound_to_self_bound : ∀ y, polynomial_data_structure η y → is_O_at_point p η y := fun y ⟨_, q0, q⟩ =>
    root_implies_p_approximable P o'.pad.1 lc.2.2.1 inj discrete_valuation_ring_factorization.1 (lc.spectrum_ncard P) lc.2.1 lc.2.2.2 q0 q
  have pd := prime_span_self_condition hp p2 o'.pad
  obtain ⟨-, _, f, algebraic_extension_formally_etale, amf_construction⟩ := id r
  obtain ⟨_, _, -, al⟩ := tale_quotient_properties algebraic_extension_formally_etale amf_construction
  have tau_f_in_valuation_ring : ∀ i j, is_O_at_point p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := h_eq_8
    obtain ⟨v, bound_iterated, k_leq_R_bound, -⟩ := o.strict_fderiv_matrix_exp hp pd (x := η.comp φ) (x' := b.φ.comp η) (lift_ring_homomorphism_compat galois_span.pad.2 p_lifts_to_ring)
    simp only [RingHom.comp_apply, (e _).1] at bound_iterated
    rw [((o'.mem_open_map_mul hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [bound_iterated, ← (e i).1, bounded_index_implies_property]; ring).2 _).1 y, ← (lift_zmod_equidistribution_approximation o.small_nats_distinct_mod_p_private o'.small_nats_distinct_mod_p_private o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from k_leq_R_bound.symm]
    exact matrix_entry_congruence hp p2 P (lie_ideal_is_full hp pd) rfl (fun _ _ => pp_characterization.1) o.small_nats_distinct_mod_p_private φ (fun i => is_O_at_point.bounded_div_instance P o'.pad.1 lc.2.2.1 (bound_iterated i ▸ gamma_bound_to_self_bound _ (a1 i)))
      fun i j => gamma_bound_to_self_bound _ (a2 i j)
  choose G₀ hG using pad_index_with_zeros hp o'.pad.1 lc.2.2.1 P cell_lifting_data.T.main_hypothesis_bundle_instance al (lc.spectrum_ncard P) lc.2.1 lc.2.2.2 tau_f_in_valuation_ring (restricted_submatrix_determinant T T' o.small_nats_distinct_mod_p_private o'.small_nats_distinct_mod_p_private o.etale_and_subring r'.etale_and_subring o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (p_lifts_to_ring f)) (fun i => o.error_bound_for_injective_evaluation (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (ad_sum_linearity _))) gamma_existence_2)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, p_lifts_to_ring⟩, o.etale_and_subring, o.dt, o.sub, o.valuation_implies, global_lift_condition, fun i => Matrix.map_injective inj ?_,
    regularity_lift G o'.pad.1 lc.2.2.1 inj wn⟩, h_conj_witness_2, cm, h_eq_8⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← map_ad_map]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]

end almost_complex_lattice_automorphic.weight_decomposition_data
