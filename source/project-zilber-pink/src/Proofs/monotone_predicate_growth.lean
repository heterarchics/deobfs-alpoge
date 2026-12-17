import Proofs.cyclotomic_height_bounds
import Proofs.valuation_matrix_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.H.galois_vanishing_ratios almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P gl_scaling_invariance
open almost_complex_lattice_automorphic.transcendence_flatness_framework hiding vanishing_ideal_cone_geometry
open almost_complex_lattice_automorphic.transcendence_flatness_framework.coeff_map_ideal_image (eval2_scaling_by_power normed_field_ideal_divisibility conjugation_formula_for sigma_w_bound)
open fast_growing_bounds_algebraic.H (Le)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (eval_ring_hom_transcendence_valuation_bounds_3)
open scoped IntermediateField

theorem predicate_monotone_in_R_monotone_predicate_growth_bounds {K : Type} [CommRing K] {R R' : ℕ} {z : K} (h : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R z) (e : R ≤ R') : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans e, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 e), a.2.2.2⟩
theorem complex_predicate_monotone {α : Type} [derivation_basis_structure ℂ α] {R R' : ℕ} {S : α → Prop} (e : R ≤ R') (h : complex_invariance R S) : complex_invariance R' S := fun w a w' a' q =>
  h w a w' a' fun P Q p p' => q P Q ⟨p.1.trans e, fun m => predicate_monotone_in_R_monotone_predicate_growth_bounds (p.2 m) e⟩ ⟨p'.1.trans e, fun m => predicate_monotone_in_R_monotone_predicate_growth_bounds (p'.2 m) e⟩
theorem D_predicate_monotone {D : data_bundle_almost_complex_lattice_automorphic} {R R' : ℕ} (h : bounded_integral_element_bounded_integrality D R) (e : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => predicate_monotone_in_R_monotone_predicate_growth_bounds (h.2.2 i) e⟩
theorem D_y_predicate_monotone {D : data_bundle_almost_complex_lattice_automorphic} {R R' : ℕ} {y : vec_2 D.n ℝ} (h : irreducible_triple_structure.main_structure_valuation_subgroup_factorization D R y) (e : R ≤ R') : irreducible_triple_structure.main_structure_valuation_subgroup_factorization D R' y := ⟨h.1, fun i => predicate_monotone_in_R_monotone_predicate_growth_bounds (h.2 i) e⟩
theorem monotone_monotone_predicate_growth_bounds {R R' : ℕ} (e : R ≤ R') : cyclotomic_field_class R ≤ cyclotomic_field_class R' := IntermediateField.adjoin.mono _ _ _ fun _ h => predicate_monotone_in_R_monotone_predicate_growth_bounds h e
theorem K_predicate_monotone {n : ℕ} {K K' : vector_field_and_frame_conditions} {q : ℕ} {α g : sq_matrix n ℚ} (h : cyclic_vector_property_cartan_subalgebra_spectral K q α g) (e : K ≤ K') : cyclic_vector_property_cartan_subalgebra_spectral K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem iterate_bound_by_F_monotone_predicate_growth_bounds {F : ℕ → ℕ} (g : fast_growing_structure F) (i : ℕ) : ∀ x, fast_growing_bounds_algebraic.A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact fun _ => le_rfl
  | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_composition_law_bounded_growth_height_transcendence]; exact (g.le _).trans (g.mono (h x))
theorem monotone_A_sequence (j : ℕ) : Monotone (fast_growing_bounds_algebraic.A j) := (ack_mono_right 6).iterate j
theorem bound_via_composed_A {F : ℕ → ℕ} (g : fast_growing_structure F) (R a : ℕ) (h : a ≤ fast_growing_bounds_algebraic.A 325 (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R)))) : a ≤ iterate_99 F R := by
  have rel_index_multiplicative_formula : id ≤ F := fun x => (base_three_property_automorphism_valuation_transfer le_rfl).trans (g.le x)
  have h1 : fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R) ≤ F^[16] R :=
    (A_composition_law_bounded_growth_height_transcendence (j := 80) (k := 60) (R := R)).trans_le ((A_monotone_lie_algebra_determinant_bounds (by decide : 80 + 60 ≤ 9 * 16)).trans (iterate_bound_by_F_monotone_predicate_growth_bounds g 16 R))
  have h2 : F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R)) ≤ F^[17] R := (g.mono h1).trans_eq (Function.iterate_succ_apply' F 16 R).symm
  calc a ≤ fast_growing_bounds_algebraic.A 325 (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R))) := h
    _ ≤ fast_growing_bounds_algebraic.A (9 * 37) (F^[17] R) := (A_monotone_lie_algebra_determinant_bounds (by decide)).trans (monotone_A_sequence _ h2)
    _ ≤ F^[37] (F^[17] R) := iterate_bound_by_F_monotone_predicate_growth_bounds g 37 _
    _ = F^[54] R := (Function.iterate_add_apply F 37 17 R).symm
    _ ≤ F^[99] R := Function.monotone_iterate_of_id_le rel_index_multiplicative_formula (by decide : 54 ≤ 99) R
theorem power_bound_cubic {Z c1 q n : ℕ} (flattening_exists : 2 ≤ Z) (h : q ≤ Z ^ c1) : (3 * q ^ 3) ^ n ≤ Z ^ ((3 * c1 + 2) * n) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ n
  have : 4 ≤ Z ^ 2 := by nlinarith
  calc 3 * q ^ 3 ≤ Z ^ 2 * (Z ^ c1) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h 3)
    _ = Z ^ (3 * c1 + 2) := by ring
theorem power_bound_linear_plus_two {Z c1 q c0 : ℕ} (flattening_exists : 2 ≤ Z) (h : q ≤ Z ^ c1) : (q + 2) ^ c0 ≤ Z ^ ((c1 + 2) * c0) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ c0
  have h1 : 1 ≤ Z ^ c1 := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ Z ^ 2 := by nlinarith
  have := Nat.mul_le_mul_left (Z ^ c1) h4
  calc q + 2 ≤ Z ^ c1 * Z ^ 2 := by linarith
    _ = Z ^ (c1 + 2) := (pow_add ..).symm

theorem main_result_95 (kf : fast_growing_bounds_algebraic.transcendence_flatness_framework.cyclotomic_field_properties) (core : fast_growing_bounds_algebraic.transcendence_flatness_framework.reduction_and_galois_descent) (trace_divisibility_bound : fast_growing_bounds_algebraic.transcendence_flatness_framework.step_two_vanishing_transfer) (eqv_scaling : fast_growing_bounds_algebraic.transcendence_flatness_framework.scaling_existence_property) (property_R_monotone : fast_growing_bounds_algebraic.transcendence_flatness_framework.main_claim_60_from)
    (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (cn : almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (m0 : almost_complex_lattice_automorphic.transfer_structure_congruence.galois_analytic_division_framework) (pc : almost_complex_lattice_automorphic.transfer_structure_congruence.expressible_by_small_circuit) (hk : almost_complex_lattice_automorphic.transfer_structure_congruence.tensor_extension_with_matrix_compatibility) (cos : almost_complex_lattice_automorphic.transcendence_flatness_framework.prop_group_element_decomposition) (fixed_point_transfer : almost_complex_lattice_automorphic.transcendence_flatness_framework.good_matrix_product_closure)
    (scaled_ker_projection : almost_complex_lattice_automorphic.transcendence_flatness_framework.main_existence_statement_transcendence_flatness_framework) (main_result_diagonalization_polynomial_relations : almost_complex_lattice_automorphic.transcendence_flatness_framework.measurable_bounded_measurable_bounded_integrals) (sep : almost_complex_lattice_automorphic.transcendence_flatness_framework.uniqueness_via_bilinear_form) : fast_growing_bounds_algebraic.transcendence_flatness_framework.Ab_condition_def := by
  intro F isomorphism_property_F D C R ⟨sd, gen, intro_witness, col_dot_symm, c, k, z, y, w, sz, theta_power_homogeneous_poly, cm, one_point_to_pair_snd⟩
  have B : growth_param_conditions R := sd.1
  obtain ⟨-, -, -, ζ, h_zeta_prop, h_nn_apply, derivative_bound⟩ := kf R B
  have epsilon_M : is_admissible_algebraic_number C ζ := ⟨h_nn_apply, by rw [derivative_bound]; exact IntermediateField.subset_adjoin ℚ _ intro_witness⟩
  have G := eqv_scaling D C c k w R z ζ theta_power_homogeneous_poly epsilon_M derivative_bound.ge
  obtain ⟨N₀, hN, Δ, triangular_action_conditions, core⟩ := core D R y cm.1.1 sd gen cm.2
  have e1 : R ≤ fast_growing_bounds_algebraic.A 60 R := base_three_property_automorphism_valuation_transfer le_rfl
  obtain ⟨α, ⟨q₀, hq₀, h_monomial_set_empty, dα⟩, h_trdeg_bound_2, h_trdeg_bound, c1, hc1, trace_divisibility_bound⟩ := trace_divisibility_bound D (fast_growing_bounds_algebraic.A 60 R) y N₀ (D_predicate_monotone sd e1) (D_y_predicate_monotone cm e1) triangular_action_conditions hN
  have e2 : fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R) ≤ F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R)) := (base_three_property_automorphism_valuation_transfer le_rfl).trans (isomorphism_property_F.le _)
  have modular_e6 : R ≤ F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R)) := (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer le_rfl)).trans e2
  have ke : cyclotomic_field_class (fast_growing_bounds_algebraic.A 60 R) ≤ cyclotomic_field_class (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R))) := monotone_monotone_predicate_growth_bounds ((base_three_property_automorphism_valuation_transfer le_rfl).trans e2)
  have eval2_hom_from_subring : main_hypothesis_bundle_cyclotomic_field_height_bounds C c k (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R))) ζ z y α :=
    ⟨⟨D_predicate_monotone sd modular_e6, D_y_predicate_monotone cm modular_e6, fun i j => predicate_monotone_in_R_monotone_predicate_growth_bounds (h_trdeg_bound_2 i j) e2, sz.trans modular_e6⟩,
      ⟨G, theta_power_homogeneous_poly.1, fun I => (theta_power_homogeneous_poly.2 I).imp fun _ h => ⟨h.1, fun ν => predicate_monotone_in_R_monotone_predicate_growth_bounds (h.2.1 ν) modular_e6, h.2.2⟩⟩, h_trdeg_bound,
      one_point_to_pair_snd _ (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer le_rfl)) q₀ hq₀ α h_monomial_set_empty dα h_trdeg_bound_2⟩
  obtain ⟨c0, hc0, property_R_monotone⟩ := property_R_monotone D C c k w _ ζ z y α eval2_hom_from_subring (complex_predicate_monotone modular_e6 col_dot_symm)
  have scaled_basis_function : growth_param_conditions (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R))) := (D_predicate_monotone sd modular_e6).1
  have matrix_right_inverse : c1 ≤ fast_growing_bounds_algebraic.A 320 (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R))) := base_three_property_automorphism_valuation_transfer (hc1.trans e2)
  have trace_norm_lt_one_implies_x_small : D.n ≤ fast_growing_bounds_algebraic.A 320 (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R))) := base_three_property_automorphism_valuation_transfer (sd.2.1.1.trans modular_e6)
  have t1 : 3 * c1 + 2 ≤ fast_growing_bounds_algebraic.A 322 (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R))) := ad scaled_basis_function (filter_mul_step scaled_basis_function (ring_hom_agreement_on_vanishing_elements scaled_basis_function (by decide)) matrix_right_inverse) (ring_hom_agreement_on_vanishing_elements scaled_basis_function (by decide))
  have t2 : D.n ^ 2 ≤ fast_growing_bounds_algebraic.A 321 (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R))) := nat_poly_bound_growth_bound_predicates scaled_basis_function trace_norm_lt_one_implies_x_small (ring_hom_agreement_on_vanishing_elements scaled_basis_function (by decide))
  have sum_bounded_by_next_growth : (3 * c1 + 2) * D.n ^ 2 ≤ fast_growing_bounds_algebraic.A 323 (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R))) := filter_mul_step scaled_basis_function t1 (up t2)
  have opaque_implication_3 : (c1 + 2) * c0 ≤ fast_growing_bounds_algebraic.A 322 (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R))) := filter_mul_step scaled_basis_function (ad scaled_basis_function matrix_right_inverse (ring_hom_agreement_on_vanishing_elements scaled_basis_function (by decide))) (up hc0)
  have implies_four_properties : (3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1 ≤ fast_growing_bounds_algebraic.A 325 (F (fast_growing_bounds_algebraic.A 80 (fast_growing_bounds_algebraic.A 60 R))) :=
    ad scaled_basis_function (ad scaled_basis_function sum_bounded_by_next_growth (up opaque_implication_3)) (up matrix_right_inverse)
  have nat_seq_to_real_seq : Fintype.card (separating_model_data C c) = C.r 3 ^ (c.N + 1) * ((c.N + 1) * C.r 3) := by simp [separating_model_data]
  have m1 : Fintype.card (separating_model_data C c) ≤ fast_growing_bounds_algebraic.A 3 R := by
    have r1 : C.r 3 ≤ fast_growing_bounds_algebraic.A 1 R := base_three_property_automorphism_valuation_transfer (by omega)
    have n1 : c.N + 1 ≤ fast_growing_bounds_algebraic.A 1 R := ad B (base_three_property_automorphism_valuation_transfer (by omega)) (ring_hom_agreement_on_vanishing_elements B (by decide))
    rw [nat_seq_to_real_seq]; exact filter_mul_step B (nat_poly_bound_growth_bound_predicates B r1 n1) (up (filter_mul_step B n1 r1))
  refine ⟨ζ, predicate_monotone_in_R_monotone_predicate_growth_bounds h_zeta_prop (bound_via_composed_A isomorphism_property_F R _ ((monotone_A_sequence 1 modular_e6).trans (A_monotone_lie_algebra_determinant_bounds (by decide)))), epsilon_M, Fintype.card (separating_model_data C c),
    bound_via_composed_A isomorphism_property_F R _ (m1.trans ((monotone_A_sequence 3 modular_e6).trans (A_monotone_lie_algebra_determinant_bounds (by decide)))), _, bound_via_composed_A isomorphism_property_F R _ implies_four_properties, fun Z N flattening_exists n0 h_norm_eq_3 => ?_⟩
  obtain ⟨l, q, O, lp, representable_by_polynomial, lam_eq, lq, q0, h_poly_bound_5, smul_linear_map, infinite_place_nat_eq_id, fl⟩ := trace_divisibility_bound Z N flattening_exists n0 h_norm_eq_3
  obtain ⟨r, p, height_zero_real, p1, p2, two_pow_le_ack_three⟩ := property_R_monotone q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  have bounded_height_and_index : 1 ≤ Z := by omega
  have bound_iterated : (3 * q ^ 3) ^ D.n ^ 2 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (power_bound_cubic flattening_exists h_poly_bound_5).trans (Nat.pow_le_pow_right bounded_height_and_index ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have k_leq_R_bound : (q + 2) ^ c0 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (power_bound_linear_plus_two flattening_exists h_poly_bound_5).trans (Nat.pow_le_pow_right bounded_height_and_index ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  have card_le_two_pow_T : l ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (Nat.le_of_dvd q0 lq).trans (h_poly_bound_5.trans (Nat.pow_le_pow_right bounded_height_and_index (Nat.le_add_left c1 _)))
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have list_to_fin_function : ∀ γ ∈ D.tag_of 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (multiplicative_action_instance γ x) i = D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have local_transfer : ∀ α, D.matroid_isomorphism D α → ∀ γ ∈ D.tag_of 3, ∀ a, ∀ x ∈ D.X, r * (z * sign_form C c k α a (multiplicative_action_instance γ x)) =
      (D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k) ^ j * (r * (z * sign_form C c k (α * int_vec_to_rat γ) a x)) := fun α i γ g a x b => by
    have := (vector_x cn (aut γ g) b).1
    rw [((main_result_diagonalization_polynomial_relations D C c k w α i a).2 γ g x b).2, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (sq_matrix D.n ℚ), ∀ α, α ∈ 𝒜 ↔ diophantine_approx_class D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 (C.θ 3 x)) (r * (z * sign_form C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have h_closed_mul : ∀ α ∈ 𝒜, ∀ γ ∈ D.tag_of 3, α * int_vec_to_rat γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (group_action_preserves_subset (aut γ g) b)
    rw [local_transfer α ((h𝒜 α).1 h).1.1.1 γ g a x b, eval2_scaling_by_power p2 (list_to_fin_function γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (vector_x cn (aut γ g) b).1))⟩
  refine ⟨l, lp, representable_by_polynomial, card_le_two_pow_T, lam_eq, scaled_ker_projection D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * sign_form C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, bound_iterated⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (symplectic_family_condition D).smul_mem ((symplectic_family_condition D).smul_mem
      (main_result_diagonalization_polynomial_relations D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨h_closed_mul α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, countability_and_automorphisms.bound_monotonicity_diophantine_approximation_valuation_3 p1 k_leq_R_bound, fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((main_result_diagonalization_polynomial_relations D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [local_transfer α ((h𝒜 α).1 h).1.1.1 γ g _ x b, list_to_fin_function γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (ring_equiv_fixes_zeta3 G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, span_of_algebra_map_image, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, refl_conjugation_membership, inv_apply_2⟩, -, -, bounded_of_succ⟩ := m0 D (transfer_structure_congruence.transfer_from_class C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨fixed_point_transfer D C σ _ _ u _ _ v α β q mk mk' span_of_algebra_map_image i d, fun a t b => ?_⟩, ⟨_, _, v, mk', span_of_algebra_map_image⟩, fun i a => ?_⟩
    · have block_matrix_type := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (transfer_structure_congruence.transfer_from_class C).tot (3 * M) _ _ _ u' block_matrix_type (dvd_mul_right _ _) refl_conjugation_membership t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((bounded_of_succ _ _ _ block_matrix_type (dvd_mul_right _ _) ((inv_apply_2 _ block_matrix_type _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (eval_ring_hom_transcendence_valuation_bounds_3 (C.θ 3 t')) = eval_ring_hom_transcendence_valuation_bounds_3 fun i => σ (C.θ 3 t' i) from
        RingHom.ext (ring_hom_commutes_aeval_valuation_injectivity_ring_hom σ.toRingHom _)] at this
      rw [s2, mul_left_comm, eval2_scaling_by_power p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, eval2_scaling_by_power p2 (t := C.θ 3 x) (t' := matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [height_zero_real.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := normed_field_ideal_divisibility lp smul_linear_map
  have scalar_mul_preserves_valuation := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v infinite_place_nat_eq_id (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) scalar_mul_preserves_valuation)) (fun a i j => (lt _).2 (scalar_mul_preserves_valuation.trans (b a i j)))
    (fun a h i => (lt _).2 (scalar_mul_preserves_valuation.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, ⟨g2, diff_times_count⟩, eta2_over_eta3_cubed⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (h_closed_mul g ((h𝒜 g).2 ⟨g1, two_pow_le_ack_three g g1 ⟨g2, K_predicate_monotone diff_times_count ke⟩⟩) _ (inv_mem δ.2))
  have twist_unit : ∀ γ, (integer_cast_bound_at_level D γ).map σ = integer_cast_bound_at_level D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [conjugation_formula_for cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, twist_unit, twist_unit]
  exact sigma_w_bound ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs eta2_over_eta3_cubed i j

end fast_growing_bounds_algebraic.transcendence_flatness_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
