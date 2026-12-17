import Proofs.projection_homogeneous_poly

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.zeta_theta_valuation_subring
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.cell_lifting_data.T
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is parabolic_automorphism_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ε : m.κ ≃ Fin (C.r 3)} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : vec_2 D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} (A : W.main_axioms_valuation_subring_equivalence H N)
section
include A
theorem mem_subring_gen_when_zeta_vanishes (n : W.ζ 1 i = 0) (h : b ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z V.toSubring i)) : b ∈ integral_extension_automorphism.ring_hom_agreement_on_vanishing_elements W.F V.toSubring := by
  have : IsAlgClosed algebraic_closure_Q_in_C := IsAlgClosure.isAlgClosed ℚ
  replace h := integral_closure_monotone_of_subset (Z_O_i_le_S le_rfl fun l => by rw [arithmetic_data_bundle_integral_extension_automorphism.f, n, div_zero]; exact zero_mem _) h
  obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := algebraic_closure_Q_in_C) (K := integralClosure algebraic_closure_Q_in_C W.F)).2 ⟨b, isIntegral_trans
    (A := integralClosure algebraic_closure_Q_in_C W.F) b (is_integral_mono_integral_extension_automorphism (S' := (integralClosure algebraic_closure_Q_in_C W.F).toSubring) (integral_closure_le_of_mem fun c _ => Subalgebra.algebraMap_mem _ c) h)⟩
  obtain rfl : algebraMap _ _ c = b := congrArg Subtype.val e
  obtain ⟨y, k, -⟩ := A.den ∅
  exact integral_extension_automorphism.coeq_mem_span ((A.equiv_algebraMap k c).int (S := integral_extension_automorphism.ring_hom_agreement_on_vanishing_elements _ _) (fun _ ⟨c', a, e⟩ => ⟨_, a, e ▸ A.equiv_algebraMap k c'⟩) h)
theorem theta_nonvanishing_condition (n : W.ζ 1 i ≠ 0) (k : y ∈ D.X) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 :=
  let ⟨l, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y k)
  (div_ne_zero_iff.1 ((A.theta_ratio_membership k z i).spectrum_ncard (div_ne_zero n ((A.reg y k l).1 z).1) (by rw [arithmetic_data_bundle_integral_extension_automorphism.f, inv_div]; exact h l))).1
variable (t : auxiliary_data_weight_decomposition_proximity o m ε W ψ) (from_a : submodule_correspondence_property)
include t from_a
theorem zeta_ratio_in_subring_gen {d} (h : ∀ g, multiplier_structure D D d (o.mat g) → m.matroid_isomorphism V m g) (α) (k : multiplier_structure D D d α) (i r : Fin (C.r 3)) :
    W.ζ α r / W.ζ 1 i ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z V.toSubring i) := by
  by_cases n : W.ζ 1 i = 0
  · rw [n, div_zero]; exact zero_mem _
  obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, k⟩
  exact (from_a D C s K T o m ε W ψ l H N t V i n _).2.1.2 ⟨1, _, ((h g k).1 _).1 (by rw [rho_inv]; exact m.integral_closure_top_le_B bot_le (m.z_in_A_V_K _ _)),
    rho_invariant (m.integer_matrix_one (ε.symm r)), by rw [pow_one]; exact coeff_is_integral t n g r⟩
theorem p_adic_norm_formula (h_mu_property : derivations_valuations_frobenius.hypothesis_structure_nonzero_weights m V p) (i : Fin (C.r 3)) : W.B V.toSubring 3 i ≤ W.Z V.toSubring i := fun b h => by
  by_cases n : W.ζ 1 i = 0
  · exact le_sup_left (a := integral_extension_automorphism.ring_hom_agreement_on_vanishing_elements _ _) (mem_subring_gen_when_zeta_vanishes A n h.2)
  have d := from_a D C s K T o m ε W ψ l H N t V i n b
  obtain ⟨j, f, a, e⟩ := (d.2.2 3 m.Γ three_is_positive_and_divisible_by_three t.is.1.tag_of).1 h
  obtain ⟨-, _, _, _, -, g⟩ := h_mu_property
  exact d.1.2 ⟨j, f, g.action_preserves_membership (m.mem_B_iff_mem_Galois_and_integral.1 a).1 (m.mem_B_iff_mem_Galois_and_integral.1 a).2, e⟩
theorem iterated_f_final_property (approx_norm : derivations_valuations_frobenius.cross_sum_definition) (h_mu_property : derivations_valuations_frobenius.hypothesis_structure_nonzero_weights m V p) {σ u Φ Ψ} (lv : chain_threshold_structure M) (L : measurable_bounded_measurable_bounded_integrability.filtration_pair (D' := D) o 1 M B) (q : m.OpSubgroupStructure B) (power_p_minus_one_in_closure : σ (C.ζ 3) = C.ζ 3)
    (mk : C.is_Galois_equivariant_pair σ y y' u) (cg : congruent_mod_n (3 * M) (u (3 * M)) 1) (epsilon_lift_satisfies_predicate : T.approximation_property_teichmuller_lift_congruence σ Φ) (mv : ∀ x x' w, C.is_Galois_equivariant_pair σ (measurable_bounded_measurable_bounded_integrability.scaled_y0 o 1 x) (measurable_bounded_measurable_bounded_integrability.scaled_y0 o 1 x') w →
      congruent_mod_n (3 * M) (w (3 * M)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.projector_pair_structure σ Φ B x x')
    (st : ∀ f ∈ m.B V B, Φ f ∈ m.B V B ∧ ∀ w, m.height_bound_system V w → w.valuation (T.ι (Φ f - f)) < 1) (pt : m.triplet_structure V x) (act : W.group_action_on_matroid σ u Ψ)
    (hb : b ∈ W.B V.toSubring M i) : ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B V.toSubring M i := by
  by_cases n : W.ζ 1 i = 0
  · obtain ⟨c, a, rfl⟩ := mem_subring_gen_when_zeta_vanishes A n hb.2
    have hf := m.integral_closure_top_le_B q.le (m.coeq_mem_span a)
    obtain ⟨k, g, hg, e, -⟩ := prime_power_divisibility_in_valuation_ring approx_norm h_mu_property (sub_mem (st _ hf).1 hf) (st _ hf).2
    refine ⟨k, A.Z_leq_B_when_three_divides lv.2 (le_sup_left (a := integral_extension_automorphism.ring_hom_agreement_on_vanishing_elements _ _) ⟨(e_is_idempotent σ c - c) ^ k / p, ?_, by
      rw [act.cs c (e_is_idempotent σ c) rfl, map_div₀, map_pow, map_sub, map_natCast]⟩)⟩
    replace e := congrArg (T.ev x) e
    rw [map_mul, map_natCast, map_pow, map_sub, epsilon_lift_satisfies_predicate.1, AlgHom.commutes] at e
    change algebraMap algebraic_closure_Q_in_C ℂ _ ∈ V
    rw [map_div₀, map_pow, map_sub, map_natCast, show algebraMap algebraic_closure_Q_in_C ℂ (e_is_idempotent σ c) = σ c from rfl, ← e,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h_mu_property.1.ne_zero)]
    exact m.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev x : T.R →+* ℂ) V (m.ev_preserves_valuation_on_integral_closure pt.1) (m.mem_B_iff_mem_Galois_and_integral.1 hg).2
  have col_dot_symm := fun b => (from_a D C s K T o m ε W ψ l H N t V i n b).2.2 M B lv L
  obtain ⟨j, f, hf, d, e⟩ := (col_dot_symm b).1 hb
  have d' := epsilon_lift_satisfies_predicate.2.1 j f d
  obtain ⟨b', e'⟩ := phi_compatibility ψ ((zeta_nonzero_iff_z_ne_zero t).1 n) d'
  have step_function_half : chain_threshold_structure (3 * M) := ⟨Nat.mul_pos three_pos lv.1, dvd_mul_right _ _⟩
  obtain ⟨b', rfl⟩ := Ψ.surjective b'
  have matrix_conjugate := (act.lv _ step_function_half b').2 ((act.lv _ step_function_half b').1.1 (fixed_field_antitone (dvd_mul_left _ _) ((col_dot_symm _).2 ⟨j, _, (st f hf).1, d', e'⟩).1))
  obtain rfl : b = b' := by
    classical
    refine A.ext' (Finset.univ.image (W.f i)) fun y z z' h a a' => σ.injective ?_
    have k := theta_nonvanishing_condition A n a.1 fun l => (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).elim fun _ r => r.1.lift_zero_mem
    obtain ⟨y', w, mk', matrix_to_complex⟩ := C_relation_eval_divisibility mk step_function_half.1 step_function_half.2 a.1
    obtain ⟨-, r, c, c0, hc⟩ := (C.ex 3 σ three_pos dvd_rfl power_p_minus_one_in_closure).2 _ _ _ mk' (C.wf _ _ _ _ mk').2.2.1
    obtain ⟨x₁, rfl⟩ := o.im.1.ge a.1
    obtain ⟨x₂, rfl⟩ := o.im.1.ge r
    obtain ⟨c₁, n₁, h₁⟩ := linear_combination_of_evaluations t x₁
    obtain ⟨c₂, n₂, h₂⟩ := linear_combination_of_evaluations t x₂
    have hz : ∀ k, T.ev (Units.mk0 _ (div_ne_zero ((map_ne_zero σ).2 n₁) (mul_ne_zero n₂ c0)) • x₂) (m.z k) = σ (T.ev x₁ (m.z k)) :=
      fun k => by rw [ev_smul_eq_mul_valuation_integral_closure_galois, h₁, h₂, hc, map_mul, Units.val_mk0, Pi.smul_apply, smul_eq_mul]; field_simp
    replace k := (ev_nonzero_iff_theta_nonzero_zeta_theta_valuation_subring t x₁).2 k
    have := ev_injective_second t d' e' ((hz _).trans_ne ((map_ne_zero σ).2 k))
    rw [mv x₁ _ w (by rwa [normalize_unit_evaluation, normalize_unit_evaluation, pr_scalar_invariance]) (relation_M_transitive matrix_to_complex cg) hz f (m.mem_B_iff_mem_Galois_and_integral.1 hf).1, hz, pr_scalar_invariance, ← map_pow, ← map_div₀,
      (ev_injective_second t d e k).is_lift_unique a] at this
    exact this.is_lift_unique (matrix_conjugate _ _ _ _ mk' matrix_to_complex a')
  obtain ⟨k, g, hg, r, dg⟩ := prime_power_divisibility_in_valuation_ring approx_norm h_mu_property (sub_mem (st _ hf).1 hf) (st _ hf).2
  refine ⟨k, (col_dot_symm _).2 ⟨_, g, hg, dg j fun c x => by simp only [map_sub, d c x, d' c x, mul_sub], ?_⟩⟩
  simp only [map_div₀, map_pow, map_sub, map_natCast]
  rw [pow_mul, div_mul_eq_mul_div, ← mul_pow, sub_mul, e', e, ← map_sub, ← map_pow, ← r, map_mul, map_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h_mu_property.1.ne_zero)]
end

theorem d_dx2 (implies_prop_c_from : measurable_bounded_measurable_bounded_integrability.prime_valuation_condition_subgroup_valuation_equivalence) (to_witness : measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) (star : measurable_bounded_measurable_bounded_integrability.equivariance_valuation_approximation) (commutator_x : measurable_bounded_measurable_bounded_integrability.main_conjunction_property_power_series_valuation_galois) (triple_y_one_one_y_inv : measurable_bounded_measurable_bounded_integrability.m_def_4) (approx_norm : derivations_valuations_frobenius.cross_sum_definition) (five_hypotheses_imply_coprime_valuation_property : valuation_frobenius_approximation.coprime_valuation_property) (level3_fixes_c : valuation_frobenius_approximation.galois_symmetry)
    (nat_literal_bound : valuation_frobenius_approximation.basis_diagonalization) (off : valuation_compatibility_integral_extension_automorphism) (from_a : submodule_correspondence_property) (a1 : tree_edge) (a2 : differential_order) (a3 : coeff_map_ideal_image) (ackermann_bound_by_A : etale_subring_valuation) (valuation_integral_condition_unconditional : galois_analytic_division_framework.valuation_integral_condition) (S : zeta_measure_structure) (all : is_valid_section S) : combined_map_def S := by
  intro D 𝔱 T o m x tower_one_lower_bound is rat ε li N K₁ n0 fd
  obtain ⟨N₁, n1, h_mu_property⟩ := implies_prop_c_from T m o.can.1
  obtain ⟨N₂, shift_two, iterate_f_bound⟩ := five_hypotheses_imply_coprime_valuation_property D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨N₃, degree_triple, al⟩ := all D D
  obtain ⟨N₄, square_cubic_bound, up⟩ := combine_2 m x
  obtain ⟨K₂, h_k2, a2⟩ := a2 D _ T o m is
  obtain ⟨K₃, h_k3, A_factorial_bound⟩ := level3_fixes_c D (S.C D) _ 3 (nat_literal_bound D _ 𝔱 tower_one_lower_bound).1 three_pos dvd_rfl
  obtain ⟨ζ, az, triple_y_one_one_y_inv⟩ := triple_y_one_one_y_inv T D D o 1 _ m ⟨1, positive_d⟩ is
  obtain ⟨field_data_2, h_finite_dim_10, four_vector_interleave, delta_le_v0_times_two_pow_T⟩ : ∃ field_data_2 : filtration_structure_filtration_weight_decomposition, FiniteDimensional ℚ field_data_2 ∧ ζ ∈ field_data_2 ∧ m.rational_point_def field_data_2 x :=
    ⟨.adjoin ℚ (insert ζ (.range fun k => T.ev x (m.z k))), IntermediateField.finiteDimensional_adjoin (by
      rintro _ (rfl | ⟨k, rfl⟩); exacts [az.isIntegral, mem_algebraicClosure_iff'.1 (rat k)]),
      IntermediateField.subset_adjoin _ _ (.inl rfl), fun k => IntermediateField.subset_adjoin _ _ (.inr ⟨k, rfl⟩)⟩
  obtain ⟨s, l, H, μ, N₀, K, W, ψ, sh, dvd_map, le, t, un, ackermann_bound_by_A⟩ := ackermann_bound_by_A T D o _ m is _ ε is li
    (N * (3 * Nat.card (GL (Fin D.n) (ZMod 3)) * (N₁ * N₂) * (N₃ * N₄))) (K₁ ⊔ K₂ ⊔ (K₃ ⊔ field_data_2))
    (by have := Nat.card_pos (α := GL (Fin D.n) (ZMod 3)); positivity) inferInstance
  simp only [sup_le_iff] at le
  obtain ⟨f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero, G_property_6, G_property_7, g_satisfies_property_8⟩ := ackermann_bound_by_A id
  obtain ⟨g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain, g_ge_ten, ad_level_one_maps_to_level_two, span_of_algebra_map_image⟩ := a1 D _ s K T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s K ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s K T o m ε W ψ l H N₀ t f1 f2
  have A : W.main_axioms_valuation_subring_equivalence H N₀ := ⟨f1, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain, g_ge_ten, ad_level_one_maps_to_level_two, h1, h3, f2, l_fixes_vector_c, h2, bracket_mul_vec_commute_phi, bracket_c_a_zero, G_property_6, G_property_7, g_satisfies_property_8⟩
  clear f1 f2 l_fixes_vector_c bracket_mul_vec_commute_phi bracket_c_a_zero G_property_6 G_property_7 g_satisfies_property_8 g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result existence_bound_lie_auxiliary main_hypotheses_implication_lie_lattice_entry_bounds secondary_hypotheses_implication esymm_small_valuation_identity_gaussian_sum_period_domain g_ge_ten ad_level_one_maps_to_level_two h1 h2 h3 ackermann_bound_by_A
  have b := commutator_x T D D o 1 _ m ⟨1, positive_d⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ¬ p ∣ N₁ ∧ ¬ p ∣ N₂) ∧ ¬ p ∣ N₃ ∧ ¬ p ∣ N₄ :=
    fun p hp n => by
      have := mt (fun h : p ∣ _ => (h.mul_left N).trans dvd_map) n
      rwa [hp.dvd_mul, hp.dvd_mul, hp.dvd_mul (m := N₁), hp.dvd_mul (m := N₃), not_or, not_or, not_or, not_or] at this
  have m_divisible_by_three : ∀ d, 0 < d → chain_threshold_structure (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, μ, N₀, K, W, sh, (dvd_mul_right _ _).trans dvd_map, le.1.1, A, fun p hp n v d hd => ?_, span_of_algebra_map_image, fun p hp n v r m₀ δ e2_product_positive => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, two_pow_le_ack_three, pow_four_le_two_pow⟩ := nd p hp n
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (m_divisible_by_three d hd.1).1 (m_divisible_by_three d hd.1).2
    exact ⟨a3 _ _ B (m_divisible_by_three d hd.1) (valuation_of_coprime_integer_zeta_theta_valuation_subring hp v.lt n) L (to_witness T m _ p (h_mu_property p hp p1 _ v.lt) B q (u p hp ⟨(m_divisible_by_three d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      zeta_ratio_in_subring_gen A t from_a fun g k => (iterate_f_bound p hp p2 _ v.lt v.lt (al p hp two_pow_le_ack_three v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have ad_H_is_diagonalizable : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have abs_le_one_cases := (hp.coprime_iff_not_dvd.2 ad_H_is_diagonalizable).symm
  have etale_and_subring : ∀ (M : ℕ) B, M.Coprime p → measurable_bounded_measurable_bounded_integrability.filtration_pair (D' := D) o 1 M B → m.OpSubgroupStructure B → m.frame_structure_pade_approximation_main v.V B := fun M B c L q =>
    e2_product_positive.existence_bounded_morphism.etale_and_subring M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, chain_threshold_structure M → M.Coprime p → W.frame_structure_pade_approximation_main v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (valuation_of_coprime_integer_zeta_theta_valuation_subring hp v.lt n) L (etale_and_subring M _ c L q)
  have pr : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (approximation_by_integer_mod_prime hp v.lt k (e2_product_positive.one a h k)).imp fun z =>
    un p hp n _ v.lt _ (sub_mem h (intCast_mem K z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim ad_H_is_diagonalizable n, e2_product_positive.int_to_rat_coe.1, pr⟩, et', fun d c => ⟨et' _ (m_divisible_by_three d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (abs_le_one_cases.mul_left (c.pow_left 2)), zeta_ratio_in_subring_gen A t from_a fun g => e2_product_positive.existence_bounded_morphism.iso d g c⟩, p_adic_norm_formula A t from_a e2_product_positive.existence_bounded_morphism.h_mu_property,
    (al p hp two_pow_le_ack_three v).2.1, modular_product_norm_decay_bound t commutator_x from_a A v, extract_witness_from_exists_bounded_complexity_and_field_extension t commutator_x from_a A valuation_integral_condition_unconditional e2_product_positive.existence_bounded_morphism.h_mu_property (up p hp pow_four_le_two_pow _ v.lt) etale_and_subring, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' e2_product_positive.int_to_rat_coe.1, fun b _ => lift_zmod_equidistribution_approximation e2_product_positive.int_to_rat_coe.2 b⟩
  have := A.fin.1
  have fx := galois_fixed_by_valuation_condition hp.ne_zero e2_product_positive.int_to_rat_coe.1 pr i
  obtain ⟨power_p_minus_one_in_closure, ⟨u, mk⟩, -⟩ := A_factorial_bound σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := e2_product_positive.existence_bounded_morphism.commutator_x
  have cg : ∀ M : ℕ, M.Coprime p → congruent_mod_n M (u M) 1 := fun M c => ((e2_product_positive.M_of.sub_fin_succ M 0 c).2.1 algebraic_closure_Q_in_C σ _ u (fun i i' => by
    simpa only [normalize_unit_evaluation] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (valuation_implies t commutator_x pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, epsilon_lift_satisfies_predicate, frobenius_lift_degree_bound_result, co, mv⟩ := triple_y_one_one_y_inv σ _ _ u M B (fx _ (le.2.2 four_vector_interleave)) mk lv.1 L q (cg _ (abs_le_one_cases.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => iterated_f_final_property A t from_a approx_norm e2_product_positive.existence_bounded_morphism.h_mu_property lv L q power_p_minus_one_in_closure mk (cg _ (abs_le_one_cases.mul_left c)) epsilon_lift_satisfies_predicate mv (fun f h =>
    (star T m _ p e2_product_positive.existence_bounded_morphism.h_mu_property B σ Φ x q (etale_and_subring M B c L q) epsilon_lift_satisfies_predicate (fun a k h => i a h k) frobenius_lift_degree_bound_result co pt rat (mv x x u (by rwa [normalize_unit_evaluation])
      (cg _ (abs_le_one_cases.mul_left c)) fun k => (fx _ (le.2.2 (delta_le_v0_times_two_pow_T k))).symm) f h).imp_right And.left) pt act⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.zeta_theta_valuation_subring
