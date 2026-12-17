import Proofs.galois_twist_admissible
import Proofs.valuation_arithmetic_laws

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.P hiding tower_10_pow_100
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2 norm_injective)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat map_matrix_adjoint_commutes congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class zero_ring_subsingleton set_antitone_in_M)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data growth_param_conditions le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli has_good_index multiplicative_submultiplicative)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d M N j e : ℕ} {v : transcendental_witness p} {V : ValuationSubring ℂ} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {g g' : T.G}
  {γ γ' : gl_int D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ} {E : sq_matrix D.n ℂ} {c y y' : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n}

theorem valuation_unit_preserves_property {I τ} (c : bounded_spectrum_degree m V x I τ) {t : ℂˣ} (u : V.valuation t.1 = 1) :
    ∃ τ', bounded_spectrum_degree m V (t • x) I τ' := by
  obtain ⟨θ, h⟩ := val_eval_in_subring (block_extract_lower_right (a := fun b => (t.1⁻¹ • MvPowerSeries.X b : analytic_path_structure T ℂ)) (fun b => by simp) τ) (MvPowerSeries.C t.1)
  obtain ⟨d, k, n⟩ := c.2.1
  have e : ∀ f, MvPowerSeries.constantCoeff (θ f) = T.ev (t • x) f := fun f => by
    rw [eq_sum_co f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h j _ (graded_map_coeff_is_graded f j), map_mul, map_pow, subst_alg_hom_preserves_constant_coeff, c.2.2.1, MvPowerSeries.constantCoeff_C, mul_comm]; exact (graded_map_coeff_is_graded f j t x).symm
  refine ⟨θ, unit_scaling_preserves_property_valuation_bound_substitution c.1 u, ⟨d, k, ?_⟩, e, fun b => by
    rw [h 1 _ (m.integer_matrix_one _), subst_alg_hom_const_plus_X _ _ (c.2.2.2 b), show T.ev (t • x) _ = _ from m.integer_matrix_one _ t x, pow_one, pow_one, add_mul, ← map_mul, mul_comm,
      mul_comm _ (MvPowerSeries.C _), ← MvPowerSeries.smul_eq_C_mul, smul_inv_smul₀ t.ne_zero]⟩
  rw [show T.ev (t • x) _ = _ from derivations_valuations_frobenius.P.val_poly_degree d I t x, map_mul, map_pow, u, one_pow, one_mul, n]
theorem main_result_part2 (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) : hypotheses_chain_d_implies_full_conclusion := by
  intro _ inverse_determinant_scalar transfer_prop_b _ _ inj main_injectivity_result tor spectral_projection_implies_hypothesis_chain_three f_preserves_bound derive_transcendence_axioms_from_chain A_factorial_bound nat_literal_bound t1 rec h_matrix_eval matrix_eval_at_one h_main_result_15 hypothesis_2 S al D c 𝔱 tower_one_lower_bound m₀ m0'
  obtain ⟨T, o, m, is⟩ := sub_fin_succ inverse_determinant_scalar (S.C D)
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := f_preserves_bound D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨x, rfl, r⟩ := bound_iterated c (nat_literal_bound D c 𝔱 tower_one_lower_bound).1
  obtain ⟨E, P, predicate_from_base_condition⟩ := existence_of_commuting_projection term_soudpy e2 poly_size_bound D
  obtain ⟨f1, f2⟩ := X_in_W_level_set derive_transcendence_axioms_from_chain A_factorial_bound is r (nat_literal_bound D _ 𝔱 tower_one_lower_bound).1
  have R := rec D (S.C D) _ 𝔱 ⟨S⟩ tower_one_lower_bound
  refine ⟨(h_main_result_15 S al D _ 𝔱 tower_one_lower_bound).1, isUnit'_monotone (isUnit'_conj (isUnit'_conj (matrix_eval_at_one S al D _ 𝔱 tower_one_lower_bound m₀ m0') (h_matrix_eval S al D _ 𝔱 3 T o m tower_one_lower_bound three_pos dvd_rfl is))
    (unit_predicate_implies_finite_dim_field_lift (dense_coprime_condition three_pos))) fun l _ lp ⟨⟨d1, d2⟩, m_divisible_by_three⟩ => isUnit'_monotone (isUnit'_conj (isUnit'_conj (isUnit'_conj (isUnit'_conj d1 (tor D _ 𝔱 (3 * m₀) tower_one_lower_bound
      (by positivity))) (isUnit'_conj (h_main_result_15 S al D _ 𝔱 tower_one_lower_bound).2 (hypothesis_2 S al D _ 𝔱 3 T o m tower_one_lower_bound three_pos dvd_rfl is rfl)))
      (isUnit'_conj (isUnit'_conj R.1.2 R.2) (isUnit'_conj f2 (spectral_projection_implies_hypothesis_chain_three D _ 3 T o m three_pos dvd_rfl is _ 𝔱 l tower_one_lower_bound R lp (lp.coprime_iff_not_dvd.1 m_divisible_by_three.symm) d2))))
      (unit_predicate_implies_finite_dim_field_lift (dense_intersection (dense_intersection (dense_intersection k_leq_R_bound predicate_from_base_condition) (dense_coprime_condition three_pos)) (dense_intersection f1 (ab_iff_val_membership ((transfer_prop_b T m m).2 x r)))))) ?_⟩
  rintro p v hp ⟨⟨⟨⟨bounded_of_succ, tr⟩, iterated_power_tower_bounded_height_finiteness, fr⟩, ⟨rc, monomial_to_poly⟩, f2, quarter_min⟩, ⟨⟨⟨G, pair_relation_preserves_integrality, -, card_le_two_pow_T, -⟩, i⟩, two_pow_le_ack_three⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 tower_one_lower_bound).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : weight_decomposition_data v (o.pr x) 𝔱 (o.mat δ) := divisor_inheritance (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have integer_matrix_one := (valuation_of_ev_equals_one G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at integer_matrix_one
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.integer_matrix_one l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := valuation_unit_preserves_property c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [integer_matrix_one])
  obtain ⟨s, Φ, B, h⟩ := quarter_min δ _ I τ ty' (pr_scalar_invariance _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := main_injectivity_result T m v.V p G _ I τ c
  obtain ⟨j, f, theta_composed_with_alpha, fd, f_i_nonzero, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (card_le_two_pow_T rfl).2 j f theta_composed_with_alpha fd
  have proper_subgroup_existence : ∀ {σ}, v.valuation_ring_contraction σ → function_definable v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (proper_subgroup_existence F)).imp_right And.left,
    bounded_of_succ.1, iterated_power_tower_bounded_height_finiteness, ⟨fun σ y' u F n M j a => ?_, k, H, H1, pr_scalar_invariance _ x ▸ (H2 _ c.1).2 f_i_nonzero, fun y un => ?_⟩, fun σ u π F => monomial_to_poly σ u π (proper_subgroup_existence F)⟩,
    bounded_of_succ.2, (card_le_two_pow_T rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := two_relations_factor n₀ n
    have M0 := Nat.mul_pos three_pos (coprime_implies_positive_representation_galois_scaled_hom hp a)
    obtain ⟨g, g1, g2⟩ := mat_image_surjectivity is b
    refine ⟨β, b, ?_, (equivalence_factorization P i hp M0 (galois_equivariant_pair_implies_approx_sequence n)).1 (equiv_trans_approximation_and_galois_equivariance P i (relation_left_multiplication P i β.1 ((rc _ j (two_pow_le_ack_three.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (mul_integral_extension_automorphism_2 β.1 _ ▸ relation_from_congruence P i (relation_M_symmetric (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← pr_scalar_invariance (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← pr_scalar_invariance s, B.pb.2, ← pr_action_via_representation g2]
    exact global_condition_implies_relation ((pair_relation_preserves_integrality _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (pair_relation_preserves_integrality z).1 ⟨_, un.choose_spec.1⟩
    rw [← pr_scalar_invariance t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (pr_scalar_invariance _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.integral_closure_K_mem_Galois theta_composed_with_alpha g b, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (mat_image_characterization is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
