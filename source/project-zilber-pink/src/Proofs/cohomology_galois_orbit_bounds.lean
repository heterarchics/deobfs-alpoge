import Proofs.bounded_approximation_existence
import Proofs.algebraic_ratio_bounds
import Proofs.lie_algebra_coefficient_bound
import Proofs.transcendence_degree_bound_3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
theorem quadratic_form_bound_algebraic_bounds_and_galois_orbit_estimates_3 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {D : data_bundle_almost_complex_lattice_automorphic} (z : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data D normalized_valuation_ratio_diophantine_approximation_and_valuation) {t : vec_2 D.n ℤ} (l : ∀ i, |t i| ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ B ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ (v : sq_matrix D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |fixed_subfield_def D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (transpose_relation D.L ℤ i j))
  have u : ∀ {f : Fin D.n → ℤ} {a : ℕ}, (∀ i, f i ≤ a) → ∑ i, f i ≤ (D.n * a : ℕ) := fun h =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp)
  have := z.1
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  have : T ≤ fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation := (Int.ofNat_le.1 (hT.ge.trans (u l))).trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  have : K ≤ fast_growing_bounds_algebraic.A 6 normalized_valuation_ratio_diophantine_approximation_and_valuation := (Int.ofNat_le.1 (hK.ge.trans (u fun i => u (fast_growing_bounds_algebraic.approximation_valuation_bounds.det_minor_abs_bound z i)))).trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  refine ⟨T ^ 2 * K, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ dot_product_bound_derivation_property_equivalence (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(transpose_relation D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (dot_product_bound_derivation_property_equivalence w _ a)
  refine (dot_product_bound_derivation_property_equivalence w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
theorem lie_algebra_cohomology_bound (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (M_of : step_2_commutator_property) (m0 : galois_analytic_division_framework) (t1 : analytic_diophantine_approximation) (t2 : iterated_tower_bounds) (opaque_implication_3 : diophantine_approximation_and_covering)
    (implies_four_properties : polynomial_pairing) : fast_growing_bounds_algebraic.approximation_valuation_bounds.prop_cohomology_bound := by
  classical
  intro D differential_matrix_data A f_preserves_bound s gamma_existence_2 ⟨t, tb, pt⟩
  have implies_conjunction_of_properties := bounded_approximation_properties.main_property_at_level_50 f_preserves_bound lv galois_gl_finite_fiber_3 action_preserves_subspace_and_rank implies_four_properties s gamma_existence_2
  obtain ⟨c, PP, ⟨c0, re⟩, _, monomial_inverse_map⟩ := gamma_existence_2
  have sum_bounded_by_next_growth := fun P a P' b => bounded_approximation_properties.combined_approximation_implies_main f_preserves_bound lv le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 action_preserves_subspace_and_rank M_of s (monomial_inverse_map P a).1 (monomial_inverse_map P' b).1 ((monomial_inverse_map P a).2 P' b) ((monomial_inverse_map P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := quadratic_form_bound_algebraic_bounds_and_galois_orbit_estimates_3 f_preserves_bound s tb
  have : A ≤ A := le_rfl
  have : fast_growing_bounds_algebraic.A 50 A ≤ fast_growing_bounds_algebraic.A 50 A := le_rfl
  have : PP.card + (B * A ^ 2 + 4 + 1) * fast_growing_bounds_algebraic.A 50 A + fast_growing_bounds_algebraic.A 50 A ≤ fast_growing_bounds_algebraic.A 99 A := by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  generalize fast_growing_bounds_algebraic.A 50 A = K at *
  intro y₀ k U₀ X hk₀ h_pos_inv_lam_pow h_subfield_le b0_minus_c_mul_b1_ne_zero h_remaining_17
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk₀.1
  have property_N := (((lv D 3).1 γ).1 hγ).1
  have hk := (opaque_implication_3 D _ k y₀ hk₀).1 γ hγ
  obtain ⟨-, -, -, cm, sc_inv_lam_pow_c⟩ := action_preserves_subspace_and_rank D D _ U₀ y₀ ((lv D 3).2 γ property_N) h_pos_inv_lam_pow.1
  rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at cm sc_inv_lam_pow_c
  replace sc_inv_lam_pow_c := sc_inv_lam_pow_c h_pos_inv_lam_pow
  have de := bounded_lattice_approximation.map_preserves_dependence property_N h_remaining_17
  have le : U₀.map (int_vec_to_rat γ).mulVecLin ≤ D.minimal_sub_object (multiplicative_action_instance γ y₀) := (Submodule.map_mono h_subfield_le).trans cm.ge
  have theta_specialization : finrank ℚ (D.minimal_sub_object (multiplicative_action_instance γ y₀)) ≤ finrank ℚ (D.minimal_sub_object y₀) := cm ▸ Submodule.finrank_map_le _ _
  have ne : U₀.map (int_vec_to_rat γ).mulVecLin ≠ ⊥ := fun e => b0_minus_c_mul_b1_ne_zero (le_bot_iff.1 fun a ha => by
    have z : gl_int_to_matrix_R ℚ γ *ᵥ a = 0 := e.le ⟨a, ha, rfl⟩
    rw [← one_mulVec a, ← (gl_int_to_matrix_R_inv γ).2, ← mulVec_mulVec, z, mulVec_zero]
    exact zero_mem _)
  have back : ∀ N, D.bound_predicate (multiplicative_action_instance γ y₀) N → D.bound_predicate y₀ N := fun N h => by
    have := (((implies_four_properties D).2 _ hr.1).2 N h).1 γ⁻¹ (inv_mem hγ)
    rwa [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one] at this
  generalize U₀.map (int_vec_to_rat γ).mulVecLin = U at sc_inv_lam_pow_c de le ne
  clear cm
  generalize multiplicative_action_instance γ y₀ = y at hr hk sc_inv_lam_pow_c le theta_specialization back
  obtain ⟨v, boolean_component_weight, predicate_from_base_condition⟩ := (monomial_inverse_map P hP).1 U y X hr sc_inv_lam_pow_c.1 de
  obtain ⟨y₁, w, linear_form_in_ideal⟩ := t1 D t U y X v pt sc_inv_lam_pow_c.1 ⟨de.1, predicate_from_base_condition⟩
  choose! Q box_theta_transform hQ using fun P' b => sum_bounded_by_next_growth P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr sc_inv_lam_pow_c de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast boolean_component_weight p q
  obtain ⟨k₁, i₁, d₁⟩ := (opaque_implication_3 D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (opaque_implication_3 D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := t2 D _ σ y u U _ y₁ mk sc_inv_lam_pow_c w linear_form_in_ideal
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (a_le_t_minus_invR_times_J_with_Q ▸ tr) r'⟩, _,
      ((m0 D (transfer_from_class differential_matrix_data) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  have cd : (PP.biUnion Q).card ≤ PP.card * (X + B * (A * X ^ 2) ^ 2 + 2) ^ K := Finset.card_biUnion_le_card_mul _ _ _
    box_theta_transform
  refine ⟨y₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ (cd.trans ((nat_exp_growth_bound le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))),
      (Submodule.finrank_lt_finrank_of_lt ((implies_four_properties D).1 U _ y y₁ sc_inv_lam_pow_c le ne w linear_form_in_ideal)).trans_le theta_specialization, fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := implies_conjunction_of_properties U y y₁ X N₁ sc_inv_lam_pow_c.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
open IntermediateField in
theorem predicate_equivalence {κ : Type} {ζ : ℂ} (hζ : IsAlgebraic ℚ ζ) : ∀ d (x : κ → ℂ), matrix_quadratic_form_bounds.F.bounded_field_degree ⊥ d x → 0 < d ∧
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ζ ∈ k ∧ (∀ i j, x i / x j ∈ k) ∧ finrank ℚ k ≤ finrank ℚ ℚ⟮ζ⟯ * d := by
  refine fun d x ⟨L, fL, lie_algebra_map_abbrev, hL⟩ => ⟨Module.finrank_pos.trans_le lie_algebra_map_abbrev, ?_⟩
  let k : IntermediateField ℚ ℂ := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
  have e : finrank ℚ k = finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
  have := adjoin.finiteDimensional hζ.isIntegral
  exact ⟨ℚ⟮ζ⟯ ⊔ k, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    fun i j => le_sup_right (b := k) (hL j i), (finrank_sup_le _ _).trans (Nat.mul_le_mul le_rfl (e ▸ lie_algebra_map_abbrev))⟩
theorem minimal_set_cohomology_bound_alt (t0 : F.spec_condition_b) (implies_four_properties : polynomial_pairing) : fast_growing_bounds_algebraic.approximation_valuation_bounds.final_estimate := by
  intro D C c₁ f_preserves_bound nb az modular_form_norm_estimates ht lt
  replace implies_four_properties := (implies_four_properties D).2
  have key : ∀ r : ℕ, ∃ b ≤ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness (99 * r) c₁, ∀ y k, C.monotone_predicate_le k y → finrank ℚ (D.minimal_sub_object y) < r →
      ∃ N, D.bound_predicate y N ∧ N ≤ (finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, idempotent_commutes_with_a⟩ : ∃ a, a = (1 + c₁ + 1 + 1 + 1) * c₁ + (c₁ + (1 + (c₁ + 1 + 1) * c₁ + 1 + 1) * b + 1 + 1 + 1) * c₁ := ⟨_, rfl⟩
      have hb := matrix_quadratic_form_bounds.gaussian_sum_period_domain.log_bound_to_power_bound a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, approximation_growth_bounds.tower_step_bound f_preserves_bound (by
        rw [idempotent_commutes_with_a]; have := approximation_growth_bounds.iterate_extensive (99 * r) c₁
        repeat' first | exact .le_of_le_R (by with_reducible assumption) | exact .self_2 (by decide) | with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul),
        fun y k hk hr => ?_⟩
      clear β
      have e := (implies_four_properties y hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht y k _ hk hN
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (finrank ℚ k : ℝ) ≤ (finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨U, X, n0, sc_inv_lam_pow_c, nm, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := modular_form_norm_estimates y k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow p2 (sum_bounded_by_pow p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨y₁, k₁, i₁, d₁, r₁, up⟩ := lt y k U X hk sc_inv_lam_pow_c nm n0 nd
        obtain ⟨N₁, c1, bound_iterated⟩ := ih y₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₁ + 1 + 1) * c₁) := by
          refine (show _ ≤ (finrank ℚ k : ℝ) * (X + 2) ^ c₁ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast bound_iterated).trans
          (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₁ by exact_mod_cast hN').trans ((pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow p2 (sum_bounded_by_pow p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (finrank ℚ (vec_2 D.n ℚ) + 1)
  replace β := fast_growing_bounds_algebraic.approximation_valuation_bounds.single_finsupp_probabilistic_independence_bounds f_preserves_bound (β.trans (approximation_growth_bounds.tower_le_exp_two (approximation_growth_bounds.le_one_of_le_enum f_preserves_bound (by
    rw [finrank_fin_fun]; exact .mul .rational_num_bound (.add (.le_of_le_R nb) .rational_num_bound)))))
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  have fl := predicate_equivalence (κ := Fin (C.r 3)) hζ
  have := fast_growing_bounds_algebraic.approximation_valuation_bounds.bounded_complex_adjoin_degree_bound az
  generalize finrank ℚ (IntermediateField.adjoin ℚ {C.ζ 3}) = e at *
  have u : (e + 2) ^ b ≤ fast_growing_bounds_algebraic.A 9 c₁ := by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  intro d y hy hd
  obtain ⟨d0, k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, seminorm_vanishes_on_j⟩ := fl d _ hd
  obtain ⟨N, cN, hN⟩ := key y k ⟨hy, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ (Nat.lt_succ_of_le (Submodule.finrank_le (D.minimal_sub_object y)))
  refine ⟨N, hN.trans (le_trans ?_ (Nat.mul_le_mul u (Nat.pow_le_pow_right d0 (fast_growing_bounds_algebraic.gl_scaling_invariance.up β)))), (((t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2 y hy).2.2 N).2 ((implies_four_properties y hy).2 N cN).2⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b
theorem evaluation_kernel_implies_main_bound (f1 : bilinear_form_shift_operator.solve_linear_system) (t0 : fast_growing_bounds_algebraic.F.minimal_set_structure) (cast_to_complex : fast_growing_bounds_algebraic.approximation_valuation_bounds.final_estimate) : fast_growing_bounds_algebraic.main_implication_statement_fast_growing_bounds_algebraic := fun F g ar D C M R s n l => by
  obtain ⟨S, nm, rfl, -⟩ := n.filtration_matroid n
  have f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions (F R) := s.1.trans (fast_growing_bounds_algebraic.approximation_valuation_bounds.eval_le_constant_bound g.tofast_growing_structure R)
  have z := fun M l => fast_growing_bounds_algebraic.gl_scaling_invariance.monotone_nat_index (nm.nm D M R s l).ζ (g.f_i_nonzero R)
  have power_p_minus_one_in_closure := z 3 ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  obtain ⟨a, b, c⟩ := ar D _ M R s n l
  have : F R ≤ F R := le_rfl
  have : fast_growing_bounds_algebraic.A 9 (F R) ≤ fast_growing_bounds_algebraic.A 9 (F R) := le_rfl
  exact fast_growing_bounds_algebraic.F.rational_polynomial_bounds.diophantine_approximation_from_degree_bound f1 t0 _ l.1 l.2.1 (cast_to_complex D _ _ f_preserves_bound (s.2.1.1.trans (fast_growing_bounds_algebraic.approximation_valuation_bounds.eval_le_constant_bound g.tofast_growing_structure R)) power_p_minus_one_in_closure a b c)
    (Nat.mul_le_mul (fast_growing_bounds_algebraic.approximation_valuation_bounds.bounded_complex_adjoin_degree_bound (z M l)) (fast_growing_bounds_algebraic.approximation_valuation_bounds.bounded_complex_adjoin_degree_bound power_p_minus_one_in_closure)) (fast_growing_bounds_algebraic.approximation_valuation_bounds.bound_witness g.tofast_growing_structure (i := 1) (j := 15) (by rw [Function.iterate_one]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound))
theorem conditional_main_property_unconditional : fast_growing_bounds_algebraic.approximation_valuation_bounds.conditional_main_property_b := fun lt F S g re pt D R s => by
  have s' := fast_growing_bounds_algebraic.approximation_valuation_bounds.monotone_in_rank_bound s (fast_growing_bounds_algebraic.approximation_valuation_bounds.eval_le_constant_bound g R)
  intro y k U X a b c d e
  obtain ⟨y₁, k₁, a, b, c, d⟩ := lt D _ _ s'.1 (fast_growing_bounds_algebraic.approximation_valuation_bounds.implies_galois_descent_iterated_bounds_4 s') (re D R _ s le_rfl) (pt D R _ s le_rfl) y k U X a b c d e
  have l := fast_growing_bounds_algebraic.approximation_valuation_bounds.bound_witness g (i := 1) (j := 99) (R := R) le_rfl
  exact ⟨y₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (fast_growing_bounds_algebraic.approximation_valuation_bounds.rational_units_to_U_map le_rfl l)), c, fun N h => (d N h).imp fun _ h => ⟨h.1, fast_growing_bounds_algebraic.approximation_valuation_bounds.rational_units_to_U_map h.2 l⟩⟩
end almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
