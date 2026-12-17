import Proofs.diophantine_join_analytic_bounds
import Proofs.ackermann_growth_bound_2
import Proofs.inductive_fiber_predicates
import Proofs.matrix_coproduct_lift
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace automorphic_transfer_framework.function_class_existence
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence augmented_filter_structure
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (filtered_module_data)
open fast_growing_bounds_algebraic (vanishing_ideal_cone_geometry fast_growing_structure)
variable {F : ℕ → ℕ} {S : zeta_measure_structure} {g M R n : ℕ}

theorem mk_eq_zero_iff_dvd (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) {c 𝒯 r} {𝔲 : theta_series_lie_algebra.Sub r} (hg : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c 𝒯) (ad_J_is_idempotent_cubed : 3 ∣ M) (𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (B : augmented_filter_structure g)
    {σ : ℂ ≃+* ℂ} (s1 : σ (matrix_quadratic_form_bounds.epsilon_M M) = matrix_quadratic_form_bounds.epsilon_M M) (s2 : σ ((S.C B.D).ζ M) = (S.C B.D).ζ M) (cancellation_mod_three : σ ((S.C B.E).ζ 3) = (S.C B.E).ζ 3)
    (x : B.P r) (hx : x ∈ B.X r) : (∃ x', filtered_module_data (B.X r) (augmented_filter_structure.slice_by_index 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧
      ∀ x', filtered_module_data (B.X r) (augmented_filter_structure.slice_by_index 𝒟.θ ((S.C B.D).θ M)) σ x x' → ∃ u, (S.C B.E).is_Galois_equivariant_pair σ (B.shifted_value x) (B.shifted_value x') u := by
  have M0 := hg.compatible_structure_canonical_family.1
  obtain ⟨mul_e2_eq_self, -⟩ := (S.C B.D).base M M0 ad_J_is_idempotent_cubed
  obtain ⟨T, -, -, c1⟩ := a.b.galois_equivariance g r M M0 hg.p_adic_main_theorem σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 ad_J_is_idempotent_cubed s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := relation_composition_proportionality_valuation_and_cocycle_theory 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := pairwise_product_proportional_iff (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.spectrum_ncard h.2.1.1) (mul_e2_eq_self.model.ne _ h.2.1.2)
    (relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, eta2_over_eta3_cubed, e'⟩ := (mul_e2_eq_self.sep p c2.2.1 _ h.2.1.2).1 h2
  have coordinate_cell : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, matrix_quadratic_form_bounds.rational_theta_series M (theta_series_lie_algebra.delta_i T) = fun k => theta_series_lie_algebra.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have iterated_power_tower_bounded_height_finiteness : theta_series_lie_algebra.delta_i w = theta_series_lie_algebra.delta_i T := by
    rw [(((a.l.orbit_stabilizer_axioms_2 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [theta_series_lie_algebra.delta_i, theta_series_lie_algebra.corner_pair]
  obtain ⟨v, m1, abs_le_one_cases⟩ := modular_triple_existence a.G hg ad_J_is_idempotent_cubed s1 (τ := theta_series_lie_algebra.delta_i x.1) (τ' := theta_series_lie_algebra.delta_i x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine relation_trans_bounded_dependence_structure (y := matrix_quadratic_form_bounds.rational_theta_series M (theta_series_lie_algebra.delta_i T)) ?_ ?_
    · rw [coordinate_cell _ hx.1, coordinate_cell _ c1.2.1]; exact proportional_map _ c1.2.2
    · rw [← iterated_power_tower_bounded_height_finiteness, coordinate_cell _ g2.1, coordinate_cell _ h.2.1.1, e]; exact proportional_map _ ((((a.b.ps_val_galois g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨is_special_set_automorphic_transfer_framework, t1, t2⟩ := y.field_automorphism_transfer_instance g _ _ _ B.pi_single_one_degree_bound
  obtain ⟨u1, double_poly_map, -⟩ := t2 σ _ _ v m1 abs_le_one_cases
  obtain ⟨z', double_submodule_via_product, galois_division_valuation, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl cancellation_mod_three).1 (B.shifted_value x) (maps_into_E_X hx)
  have transfer_integral_closure := ((y.m0 _ (transfer_from_class (S.C B.D)) σ _ _ u m).2.2.1 δ (set_antitone_in_M ad_J_is_idempotent_cubed eta2_over_eta3_cubed)).1
  rw [← e'] at transfer_integral_closure
  exact height_prod_le y B.prod_card_bound (P := transfer_from_class (S.C B.E)) (y.embed_to_r_vector g _ _ _ B.pi_single_one_degree_bound is_special_set_automorphic_transfer_framework t1 _ _) (y.pc _ _ _ (S.C B.D)) double_poly_map transfer_integral_closure galois_division_valuation
theorem compatible_structure_from_base (h : good_triples_height.OpSubgroupStructure n g M) : 3 ∣ M :=
  (Nat.dvd_factorial three_pos (le_trans (by omega) (approximation_growth_bounds.E_geq_R_monotone_lower_bound n (g + 65536)))).trans h.2
theorem M_in (h : 0 < M) : vanishing_ideal_cone_geometry (2 * M ^ 2) (matrix_quadratic_form_bounds.epsilon_M M) := by
  have p : 0 < 2 * M ^ 2 := by positivity
  refine ⟨_, Polynomial.X_pow_sub_C_ne_zero p 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · refine le_trans ?_ (Int.ofNat_le.2 p)
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp
  · have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_eq_zero, matrix_quadratic_form_bounds.epsilon_M, matrix_quadratic_form_bounds.ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
variable (to_onnf_abbrev : fast_growing_structure F) (nm : fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S)
include to_onnf_abbrev nm
theorem complex_linear_rearrangement (lv : good_triples_height.OpSubgroupStructure n g M) {i : separating_model_data g M} (h : diophantine_approximation_bounds_7.size_bound_condition_good_triples_height i R) :
    ∀ z ∈ ({matrix_quadratic_form_bounds.epsilon_M M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), vanishing_ideal_cone_geometry (F R) z := by
  have b := h.2.1.1
  have l := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans h.1.1.1
  rintro _ (rfl | rfl | rfl)
  · exact diophantine_approximation_bounds_7.integral_element_ring_monotone (M_in lv.1) ((fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step b (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide)) (fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 7) b (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l)
      (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide)))).trans (to_onnf_abbrev.le R))
  · exact (nm.nm _ M R h.2.1 ⟨lv.1, compatible_structure_from_base lv, l⟩).ζ
  · exact (nm.nm _ 3 R h.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).ζ
theorem relation_F_S_holds (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (h_mu_property : theta_series_lie_algebra.existence_of_cover 8) : diophantine_approximation_bounds_7.field_extension_separation_property F S := fun g M lv i _ R h σ s x x' c => by
  obtain ⟨_, _, hg⟩ := h_mu_property g M lv
  have k := fun z u => s z (complex_linear_rearrangement to_onnf_abbrev nm lv h z u)
  exact (mk_eq_zero_iff_dvd a y hg (compatible_structure_from_base lv) i.𝒟 i.B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) x c.1).2 x' c
theorem existence_bounded_exponent (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (h_mu_property : theta_series_lie_algebra.existence_of_cover 8) : diophantine_approximation_bounds_7.field_extension_separation_property (fast_growing_bounds_algebraic.iterate_99 F) S := fun g M lv i f R h σ s =>
  relation_F_S_holds to_onnf_abbrev nm a y h_mu_property g M lv i f R h σ fun z u => s z (diophantine_approximation_bounds_7.integral_element_ring_monotone u (diophantine_approximation_bounds_7.iterate_F_monotone_diophantine_approximation_bounds_8 (m := 1) (n := 99) to_onnf_abbrev (by norm_num) R))
theorem existence_of_good_function_proportionality_valuation_and_cocycle_theory (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (l1 : dimension_and_lattice_properties) (fl : fast_growing_bounds_algebraic.K.bounded_set_finiteness) (h_mu_property : theta_series_lie_algebra.existence_of_cover n) (al : diophantine_height_bound.property_dimension_bound n)
    (lv : good_triples_height.OpSubgroupStructure n g M) {i : separating_model_data g M} (f : pair_nb_condition S i) : ∃ f' : pair_nb_condition S i, ∀ R, diophantine_approximation_bounds_7.size_bound_condition_good_triples_height i R → vanishing_ideal_cone_geometry (F (F R)) f'.ζ := by
  classical
  by_cases ex : ∃ R, diophantine_approximation_bounds_7.size_bound_condition_good_triples_height i R
  swap
  · exact ⟨f, fun R h => (ex ⟨R, h⟩).elim⟩
  have h := Nat.find_spec ex
  obtain ⟨-, -, ζ, integer_matrix_one, total_scale, -, power_p_minus_one_in_closure, -⟩ := fl _ _ (h.2.1.1.trans (diophantine_approximation_bounds_7.F_strictly_exceeds_identity to_onnf_abbrev _).le) (complex_linear_rearrangement to_onnf_abbrev nm lv h)
  refine ⟨⟨f.𝒯, ζ, f.model, ⟨f.spec.1, f.spec.2, f.spec.3, fun σ s p hp => ?_, f.spec.5⟩, (total_scale.tower_top (A := ℚ)).isAlgebraic,
    f.orbit, f.arith⟩, fun R u => diophantine_approximation_bounds_7.integral_element_ring_monotone integer_matrix_one (((diophantine_approximation_bounds_7.ackermann_level_ordering (by norm_num) _).trans (to_onnf_abbrev.le _)).trans
      (to_onnf_abbrev.mono (to_onnf_abbrev.mono (Nat.find_min' ex u))))⟩
  have k : ∀ z ∈ ({matrix_quadratic_form_bounds.epsilon_M M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), σ z = z := fun z u => by
    obtain ⟨q, -, -, rfl⟩ := power_p_minus_one_in_closure z u
    exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) s)
  obtain ⟨r, 𝔲, 𝒟, B⟩ := i
  obtain ⟨_, _, hg⟩ := h_mu_property g M lv
  have ad_J_is_idempotent_cubed := compatible_structure_from_base lv
  replace al := al g M lv r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ ((S.C B.D).base M lv.1 ad_J_is_idempotent_cubed).1
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, augmented_filter_structure.good_sequence_properties l p → augmented_filter_structure.compatible_tau_lie l p := fun h => ((L2 _ _).1 h).1
  obtain ⟨T, u, m, c1⟩ := a.b.galois_equivariance g r M lv.1 hg.p_adic_main_theorem σ (k _ (.inl rfl)) p.1 hp.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ lv.1 ad_J_is_idempotent_cubed (k _ (.inr (.inl rfl)))
  obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
  have c0 := relation_composition_proportionality_valuation_and_cocycle_theory 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
  obtain ⟨w, n⟩ := (mk_eq_zero_iff_dvd a y hg ad_J_is_idempotent_cubed 𝒟 B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) p hp).2 _ c0
  have matrix_right_inverse := (L1 p hp).2.2.2
  have matrix_left_inverse := (L1 _ c0.2.1).2.2.2
  rw [(a.b.sigma_invariance g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (matrix_conjugate S B.E σ _ _ w n).1, ← matrix_right_inverse] at matrix_left_inverse
  exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel matrix_left_inverse).trans
    (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
end automorphic_transfer_framework.function_class_existence
