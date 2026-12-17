import Proofs.fibonacci_growth_bounds
import Proofs.matrix_group_eval_properties

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2 norm_injective)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat map_matrix_adjoint_commutes congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class zero_ring_subsingleton set_antitone_in_M)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data growth_param_conditions le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli has_good_index multiplicative_submultiplicative)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d M N j n : ℕ} {v : transcendental_witness p} {V : ValuationSubring ℂ}
theorem ramsey_exists_extension {ℱ : ℕ → ℕ} (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (en : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation ℱ) {D : data_bundle_almost_complex_lattice_automorphic} {R₀} (s₀ : fast_growing_bounds_algebraic.bounded_integral_element_bounded_integrality D R₀) : ∃ E, good_pair_structure_good_pair_approximation D E ∧ fast_growing_bounds_algebraic.M.positive_dot_set (ℱ R₀) fun _ v => lifting_condition_teichmuller_lift_congruence v E := by
  obtain ⟨e, i_e_anticommutation, al, cm, -⟩ := term_soudpy D
  obtain ⟨sq, idempotent_commutes_with_a, -⟩ := e2 D e i_e_anticommutation
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have e_map_i_idempotent : ∀ y, r e *ᵥ unit_conjugate y = unit_conjugate (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace idempotent_commutes_with_a : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := idempotent_commutes_with_a
  obtain ⟨k, a, Z, a1, integer_matrix_one, total_scale⟩ := (en D R₀ e s₀ i_e_anticommutation).2
  replace total_scale : r e = ∑ i, a i • le_pow_base_bound (map_int_to_rat (Z i)) := total_scale
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    fast_growing_bounds_algebraic.M.ab_monotone_implication (fast_growing_bounds_algebraic.M.ab_bindall fun i => fast_growing_bounds_algebraic.M.dense_algebraic_membership (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [total_scale]; exact sum_mem fun i _ => matrix_valuation_subring_mem_iff.2 fun s t => mul_mem (h i) (matrix_valuation_subring_mem_iff.1 (int_matrix_maps_into_valuation_subring _) s t)), fun C σ y y' u j N m triangular_action_conditions c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => ad_trivial_kernel D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← i_e_anticommutation.1 y t, ← e_map_i_idempotent, ← (idempotent_commutes_with_a _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (idempotent_commutes_with_a x).2, ← mulVec_mulVec, show (Pi.single i 1 : vec_2 D.n ℂ) = unit_conjugate (Pi.single i 1) from
      funext fun s => by simp [unit_conjugate, Pi.single_apply, apply_ite], e_map_i_idempotent, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ unit_conjugate w = 0) (fun y t => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]; exact h y t)
      (by rw [show unit_conjugate 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show unit_conjugate (w + w') = unit_conjugate w + unit_conjugate w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show unit_conjugate (c • w) = (c : ℂ) • unit_conjugate w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (i_e_anticommutation.2 _).1
  · obtain ⟨β, -, -, b⟩ := scaled_hom_has_inverse h
    have := congrArg r (cm (map_to_real_x α) ⟨⟨isUnit_det_of_right_inverse ((rat_det_mul α β).symm.trans (by rw [b]; exact coe_matrix_one)),
      ad_intertwining_map (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (map_to_real_x α) = le_pow_base_bound α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, total_scale, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (data_structure_height_bounds_and_theta_series_approximation v j) (fun _ _ => data_structure_height_bounds_and_theta_series_approximation.add) zero_matrix_p_pow_divisibility fun i _ => ((equiv_int_matrix_implies_p_pow_divisibility (approx_cong_of_dvd c (relation_M_symmetric
      (poly_size_bound D C σ y y' u m _ (integer_matrix_one i) N triangular_action_conditions)))).b_matrix_equality_from_gamma (B := a i • 1) (matrix_valuation_subring_mem_iff.2 fun s t => mul_mem (h i) (matrix_valuation_subring_mem_iff.1 (one_mem _) s t))).of_exists_and_bound ?_
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.P hiding tower_10_pow_100
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2 norm_injective)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat map_matrix_adjoint_commutes congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class zero_ring_subsingleton set_antitone_in_M)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data growth_param_conditions le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli has_good_index multiplicative_submultiplicative)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d M N j e : ℕ} {v : transcendental_witness p} {V : ValuationSubring ℂ} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {g g' : T.G}
  {γ γ' : gl_int D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ} {E : sq_matrix D.n ℂ} {c y y' : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n}
theorem galois_fixed_point {S R} (z₀ : fast_growing_bounds_algebraic.M.Z S R o C 3 m) (σ : ℂ ≃+* ℂ) (f : ∀ a ∈ fast_growing_bounds_algebraic.M.adjoin_set_from_b R, σ a = a) (x' : T.X) (k : m.rational_point_def (fast_growing_bounds_algebraic.M.adjoin_set_from_b R) x') : galois_fixed_prop C o m x' σ :=
  ⟨fun i => f _ (k i), fun y y' u n => by
    simpa only [group_action_on_matroid, hom_identity_action, Matrix.one_mul, Matrix.mul_one] using z₀.property_under_scaling σ y y' u f n (C.wf _ _ _ _ n).2.2.1⟩
theorem triple_iteration_construction {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (inj : good_point_characterization_derivations_valuations_frobenius) (product_ratio_from_injectivity_and_comparison : product_ratio_condition) (submonoid_element_is_nonsingular : uniformly_expressible_family) (t1 : p_adic_multiplicativity_property_valuation_frobenius_approximation) (main_result_step_three : fast_growing_bounds_algebraic.M.m_def_11 ℱ S) (tor : fast_growing_bounds_algebraic.M.existence_x ℱ) (theta_log_map : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) {ρ : triangular_group_structure D 𝔱} {R}
    (real_span_lie : fast_growing_bounds_algebraic.M.eigendecomposition_data ρ R) (z₀ : fast_growing_bounds_algebraic.M.Z S R o C 3 m) : ∃ x, o.pr x = D.y₀ ∧ fast_growing_bounds_algebraic.M.is_bounded_element_bounded_integer_matrix_constructions m (ℱ R) x ∧ (fast_growing_bounds_algebraic.M.positive_dot_set (ℱ R) fun p v => hypothesis_structure_nonzero_weights m v.V p ∧ m.integrality_expansion v.V ∧ m.triplet_structure v.V x) ∧
      fast_growing_bounds_algebraic.M.cartan_matrix_condition (ℱ (ℱ (ℱ R))) fun p v => ∃ δ, weight_decomposition_data v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, bounded_spectrum_degree m v.V (t • x) I τ → m.rational_point_def algebraic_closure_Q_in_C (t • x) →
        ∃ s Φ, special_point_condition m v.V p s δ Φ (t • x) I τ) ∧ ∀ (N : ℕ) j A, N.Coprime p → subgroup_from_gamma_mat v o (3 * N) j A → OpSubgroupStructure m A → m.frame_structure_pade_approximation_main v.V A := by
  have one := real_span_lie.1
  have := isomorphism_property_F.prod_pow_units z₀.sd.1
  obtain ⟨d, x, _, d0, one_point_to_k, xs, h⟩ := main_result_step_three D 𝔱 ρ C 3 T o m R real_span_lie z₀
  have r' := xs.proportional_entries_from
  refine ⟨x, one_point_to_k, xs, fast_growing_bounds_algebraic.M.ab_monotone_implication (fast_growing_bounds_algebraic.M.ab_iff_val_membership h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.finite_dim_number_field_valuation (ℱ R))
    (tor D _ 𝔱 (3 * d) (ℱ (ℱ R)) (real_span_lie.f_preserves_bound z₀.sd).up (by positivity) (isomorphism_property_F.mul _))) (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.ab_iff_val_membership h) fast_growing_bounds_algebraic.M.three_ne)
      ((theta_log_map D C 3 T o m R z₀).2.2 _ 𝔱 (real_span_lie.f_preserves_bound z₀.sd))))) ?_⟩
  rintro p v hp ⟨⟨sp, tr⟩, ⟨⟨G, -, pt, -, h⟩, two_pow_le_ack_three⟩, theta_log_map⟩
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (integral_eigenvalue_implies_lattice ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r, R⟩ := field_ring_existence G
  obtain ⟨s, Φ, φ, f1, f2⟩ := h sp v.lt κ r δ R h'
  have b := product_ratio_from_injectivity_and_comparison T m m v.V p κ κ r r G G R R x s δ Φ φ f1 f2
  have k : ∀ L : List (Fin T.n), let a := (L.map fun j => ρ.e (ρ.J (j.cast o.can.2), 1)).sum
      (a ∈ cons_bit 𝔱 ∧ ∀ i, ∃ l : ℤ, ad D.L ℂ a *ᵥ ρ.e i = (l : ℂ) • ρ.e i) ∧ toroidal_decomposition_data v 𝔱 3 a (o.mat (L.map δ).prod) := fun L => by
    induction L with
    | nil => exact ⟨⟨zero_mem _, fun i => ⟨0, by simp [ad_zero_simultaneous_diagonalization_lie]⟩⟩, by
        rw [List.map_nil, List.map_nil, List.prod_nil, map_one, List.sum_nil]
        refine ⟨⟨0, by simpa using positive_d D⟩, fun a _ => one_mulVec a, eqv_is_reflexive, fun y k l y0_in_domain_X a b => ?_⟩
        rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec, eq_comm, smul_eq_zero_iff_left y0_in_domain_X, Int.cast_eq_zero] at a
        rw [one_integral_extension_automorphism, one_mulVec] at b
        rw [a, ← smul_left_injective ℂ y0_in_domain_X ((one_smul ℂ y).trans b), map_one, zpow_zero]⟩
    | cons j L k =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact ⟨⟨add_mem (ρ.tor _) k.1.1, fun i => let ⟨l, a⟩ := w (ρ.J (j.cast o.can.2)) i; let ⟨l', b⟩ := k.1.2 i
        ⟨l + l', by rw [ad_additive_adjoint_structure_constants, add_mulVec, a, b, Int.cast_add, add_smul]⟩⟩, ((t1 D _ 𝔱 one.1).2 p v 3 _ _ _ _ hp two_pow_le_ack_three
          (integral_eigenvalue_implies_lattice ρ.e (ρ.tor _) (w _)) (integral_eigenvalue_implies_lattice ρ.e k.1.1 k.1.2) (divisor_inheritance (Dvd.intro _ rfl) (h' j)) k.2).1⟩
  have ty : weight_decomposition_data v D.y₀ 𝔱 (o.mat (List.ofFn δ).prod) := by
    have := (k (List.finRange _)).2
    rwa [← Fin.sum_univ_def, ← List.ofFn_eq_map, show ∑ i : Fin T.n, ρ.e (ρ.J (i.cast o.can.2), 1) = Complex.I • unit_conjugate D.y₀ from
      ((finCongr o.can.2).sum_comp fun j => ρ.e (ρ.J j, 1)).trans ρ.specialized_chart_implication.symm] at this
  refine ⟨_, ty, b, fun N j A c l L => ?_⟩
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 ((one_smul ℂˣ x).symm ▸ pt : m.triplet_structure v.V ((1 : ℂˣ) • x))
  obtain ⟨s', Φ', B⟩ := b 1 I τ t ((one_smul ℂˣ x).symm ▸ r')
  exact submonoid_element_is_nonsingular T m v.V p G _ _ _ _ _ _ A B L (theta_log_map N j A _ c l ty)
theorem main_property_transfer {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (to_witness : measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) (inj : good_point_characterization_derivations_valuations_frobenius) (product_ratio_from_injectivity_and_comparison : product_ratio_condition) (submonoid_element_is_nonsingular : uniformly_expressible_family) (local_chart_and_good_point_imply_subgroup_intersection : subgroup_intersection_property) (t1 : p_adic_multiplicativity_property_valuation_frobenius_approximation)
    (main_result_adic_matrix_approximation : p_adic_approximation_property_valuation_frobenius_approximation) (en : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation ℱ) (inverse_determinant_scalar : fast_growing_bounds_algebraic.M.existence_claim_2 ℱ S) (roots : fast_growing_bounds_algebraic.M.one_implies_rho ℱ) (main_result_step_three : fast_growing_bounds_algebraic.M.m_def_11 ℱ S) (tor : fast_growing_bounds_algebraic.M.existence_x ℱ) (fixed_point_and_prime_existence_result : fast_growing_bounds_algebraic.M.valuation_and_prime ℱ) (theta_log_map : fast_growing_bounds_algebraic.M.m_def_3 ℱ S)
    (main_result_filtration_conjugation_approximation : fast_growing_bounds_algebraic.M.m_def_9 ℱ S) (cn : fast_growing_bounds_algebraic.M.p_adic_approximation_property_valuation_frobenius_approximation ℱ) : fast_growing_bounds_algebraic.M.one_implies_main_property (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  intro D C 𝔱 R one e₀ fin2_to_int_embedding
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have := fin2_to_int_embedding.1.2.1.1
  obtain ⟨ρ, real_span_lie⟩ := roots D 𝔱 R one fin2_to_int_embedding
  obtain ⟨T, o, m, z₀⟩ := inverse_determinant_scalar.iterated_power_tower_bounded_height_finiteness e₀ fin2_to_int_embedding.1 fast_growing_bounds_algebraic.M.compatible_structure_from_base
  have is := z₀.is
  obtain ⟨x, one_point_to_k, xs, h1, h2⟩ := triple_iteration_construction isomorphism_property_F inj product_ratio_from_injectivity_and_comparison submonoid_element_is_nonsingular t1 main_result_step_three tor theta_log_map real_span_lie z₀
  have r := xs.proportional_entries_from
  have indexed_elem : m.rational_point_def (fast_growing_bounds_algebraic.M.adjoin_set_from_b (ℱ (ℱ R))) x := xs.bound_composed
  have fx := galois_fixed_point (R := (ℱ (ℱ R))) z₀.up
  obtain ⟨E, P, h3⟩ := ramsey_exists_extension term_soudpy e2 poly_size_bound en fin2_to_int_embedding.1
  have h := fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_intersection h1 h3) (fast_growing_bounds_algebraic.M.dense_intersection (fixed_point_and_prime_existence_result.of_lb_and (ℱ (ℱ R))) fast_growing_bounds_algebraic.M.three_ne)) (fast_growing_bounds_algebraic.M.dense_intersection (theta_log_map D C 3 T o m _ z₀).2.1 (main_result_filtration_conjugation_approximation D C 3 T o m _ z₀))
  choose N₀ triangular_action_conditions cm using fun g : T.G => main_result_adic_matrix_approximation D 3 _ three_pos dvd_rfl (fintype_index m m g).factorial_pos one.2.1
  obtain ⟨N₁, _, height_bound_implications, c1⟩ := cn D 3 R fin2_to_int_embedding.1 fast_growing_bounds_algebraic.M.compatible_structure_from_base one.2.1
  have i_two_ge_one : (fintype_index m m 1).factorial = 1 := by
    rw [fintype_index, map_one, show m.Γ.comap (1 : MulAut T.G).toMonoidHom = m.Γ from rfl, Subgroup.relIndex_self]; rfl
  rw [← one_point_to_k] at h2 ⊢
  refine ⟨fast_growing_bounds_algebraic.M.ab_monotone_implication (fast_growing_bounds_algebraic.M.dense_intersection h (fast_growing_bounds_algebraic.M.ab_iff_val_membership (fast_growing_bounds_algebraic.M.constant_positive_in_set isomorphism_property_F (ℱ R) D.n height_bound_implications))) ?_, fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift h) (fast_growing_bounds_algebraic.M.isUnit'_conj h2 (fast_growing_bounds_algebraic.M.finite_dim_number_field_valuation (ℱ (ℱ R))))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, two_pow_le_ack_three⟩, theta_log_map, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u n).1
    obtain ⟨A, l, L, fintype_index, -⟩ := theta_log_map _ 0 (coprime_from_set_membership hp (set_closed_under_mul_representation_galois_scaled_hom a al))
    have := (c1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using positive_d D) (by rw [map_one]; exact eqv_is_reflexive) two_pow_le_ack_three wf (poly_size_bound D C σ _ _ u n)).1 M a.1
      (i_two_ge_one.subst (motive := fun e => compatible_data v 3 e (M * N₁) 0 (o.mat 1) u) <| conjugate_subalgebra_exists P i local_chart_and_good_point_imply_subgroup_intersection is G cp mk (teichmuller_map_one inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x indexed_elem) n (coprime_from_set_membership hp (set_closed_under_mul_representation_galois_scaled_hom a al)) l L
        (to_witness T m v.V p G A L (fintype_index rfl (set_closed_under_mul_representation_galois_scaled_hom a al))))
    exact ⟨by simpa using this, norm_one_integral_extension_automorphism (n := D.n) ▸ relation_at_zero_level P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, two_pow_le_ack_three⟩, theta_log_map, mk⟩, ⟨δ, ty, b, etale_and_subring⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, special_point_condition m v.V (p ^ e) s g Φ x I τ → multiplier_structure D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, function_definable v.V (p ^ e) σ → ∀ a ∈ fast_growing_bounds_algebraic.M.adjoin_set_from_b (ℱ (ℱ R)), σ a = a) → right_divisibility v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, shift_two⟩ := Nat.exists_eq_pow_mul_and_not_dvd (triangular_action_conditions g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → compatible_data v 3 (fintype_index m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := theta_log_map N j c; conjugate_subalgebra_exists P i local_chart_and_good_point_imply_subgroup_intersection is G cp mk B F (fx σ (f σ F) x indexed_elem) n c l L (etale_and_subring N j A c l L)
    have := cm g p v w N₁ k _ u u' hp shift_two hk ev two_pow_le_ack_three wf (poly_size_bound D C σ _ _ u n)
    exact (equivalence_factorization P i hp (coprime_implies_positive_representation_galois_scaled_hom hp a) (galois_equivariant_pair_implies_approx_sequence n)).2 ⟨this.1 M (coprime_implies_positive_representation_galois_scaled_hom hp a) (c _ 0 (a.mul_left ((hp.coprime_iff_not_dvd.2 n1).symm))),
      this.2 (fun j => c 1 j (Nat.coprime_one_left p)) j⟩
  have kappa_injective := key 0 _ _ _ 0 (teichmuller_map_one inj G t r) (by simpa using positive_d D) (by rw [map_one]; exact eqv_is_reflexive) fun σ F =>
    f σ (.inl (by simpa using F))
  refine ⟨by simpa using kappa_injective, fun δ' ty' => ?_⟩
  have cc := t1 D _ 𝔱 (one_point_to_k ▸ one.1 : growth_param_conditions D (o.pr x) 𝔱)
  obtain rfl := (cc.2 p v 3 _ _ _ _ hp two_pow_le_ack_three cc.1 cc.1 ty ty').2 dvd_rfl rfl
  obtain ⟨s, Φ, B⟩ := b 1 I τ (by rwa [one_smul]) (by rwa [one_smul])
  simpa using key 1 s δ Φ _ (by simpa using B) ty.1.choose_spec ty.2.2.1 fun σ F => f σ (.inr ⟨sp, by simpa using F⟩)
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.P hiding tower_10_pow_100
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2 norm_injective)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat map_matrix_adjoint_commutes congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class zero_ring_subsingleton set_antitone_in_M)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data growth_param_conditions le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli has_good_index multiplicative_submultiplicative)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d M N j e : ℕ} {v : transcendental_witness p} {V : ValuationSubring ℂ} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {g g' : T.G}
  {γ γ' : gl_int D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ} {E : sq_matrix D.n ℂ} {c y y' : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n}
open almost_complex_lattice_automorphic.matrix_degree_bounded (matrix_inverse_data ramification_controlled_set chain_and_tails_property mellin_transform_zeta)
theorem ramsey_exists_E_condition {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (en : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation ℱ) (f_preserves_bound : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) (theta_log_map : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) (mk : fast_growing_bounds_algebraic.M.m_def_9 ℱ S) {R}
    (z₀ : fast_growing_bounds_algebraic.M.Z S R o C 3 m) : ∃ E, fast_growing_bounds_algebraic.M.positive_dot_set (ℱ R) fun _ v => set_indicator_representation C o m E v := by
  obtain ⟨-, -, is, _, _⟩ := z₀.exists_witness_bounded_search_witness
  have := isomorphism_property_F.prod_pow_units z₀.sd.1
  obtain ⟨E, P, h⟩ := ramsey_exists_extension term_soudpy e2 poly_size_bound en z₀.sd
  exact ⟨E, fast_growing_bounds_algebraic.M.ab_monotone_implication (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_intersection h (fast_growing_bounds_algebraic.M.ab_iff_val_membership (fast_growing_bounds_algebraic.M.constant_positive_in_set isomorphism_property_F R D.n three_pos))) (f_preserves_bound D C 3 T o m R z₀).2)
    (fast_growing_bounds_algebraic.M.dense_intersection (theta_log_map D C 3 T o m R z₀).2.1 (mk D C 3 T o m R z₀))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
theorem galois_conjugate_property {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (derive_transcendence_axioms_from_chain : fast_growing_bounds_algebraic.M.valuation_and_prime ℱ) (A_factorial_bound : fast_growing_bounds_algebraic.M.galois_symmetry ℱ S) {R} (z₀ : fast_growing_bounds_algebraic.M.Z S R o C 3 m) (xs : fast_growing_bounds_algebraic.M.is_bounded_element_bounded_integer_matrix_constructions m R x) (cm : D.matrix_entrywise_bounded_analytic (o.pr x))
    (cs : fast_growing_bounds_algebraic.coordinate_integrality ℝ R (o.pr x)) : (fast_growing_bounds_algebraic.M.positive_dot_set (ℱ (ℱ R)) fun _ v => ∀ σ, function_definable v.V 1 σ → good_sigma_condition C o m x σ) ∧ fast_growing_bounds_algebraic.M.cartan_matrix_condition (ℱ (ℱ R)) fun p v => ∀ σ, function_definable v.V p σ → good_sigma_condition C o m x σ := by
  have := isomorphism_property_F.prod_pow_units z₀.sd.1
  have indexed_elem : m.rational_point_def (fast_growing_bounds_algebraic.M.adjoin_set_from_b (ℱ R)) x := xs.bound_composed
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ fast_growing_bounds_algebraic.M.adjoin_set_from_b (ℱ R), σ a = a) → good_sigma_condition C o m x σ := fun σ f => by
    have a := A_factorial_bound.at z₀.eq z₀.sd z₀.tower_10_pow_100 cm cs σ f
    have b := galois_fixed_point z₀.up σ f
    refine ⟨a.1, a.2.1, b x indexed_elem, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.integer_matrix_one l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ fast_growing_bounds_algebraic.M.adjoin_set_from_b (ℱ R))) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (indexed_elem i)) (indexed_elem l))
  exact ⟨fast_growing_bounds_algebraic.M.ab_monotone_implication (derive_transcendence_axioms_from_chain.of_lb_and (ℱ R)) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift (derive_transcendence_axioms_from_chain.of_lb_and (ℱ R))) (fast_growing_bounds_algebraic.M.finite_dim_number_field_valuation (ℱ R))) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem full_property_transfer {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (to_witness : measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) (inj : good_point_characterization_derivations_valuations_frobenius) (main_injectivity_result : existence_of_special_element_valuation_frobenius_approximation) (operator_action_property_proof : operator_action_property) (frobenius_ring_hom : integral_congruence_property) (nat_literal_bound : basis_diagonalization) (en : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation ℱ)
    (al : fast_growing_bounds_algebraic.M.is_valid_section ℱ S) (inverse_determinant_scalar : fast_growing_bounds_algebraic.M.existence_claim_2 ℱ S) (f_preserves_bound : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) (derive_transcendence_axioms_from_chain : fast_growing_bounds_algebraic.M.valuation_and_prime ℱ) (A_factorial_bound : fast_growing_bounds_algebraic.M.galois_symmetry ℱ S) (theta_log_map : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) (mk : fast_growing_bounds_algebraic.M.m_def_9 ℱ S) (rec : fast_growing_bounds_algebraic.M.auxiliary_predicate_property ℱ S)
    (iterate_f_bound : fast_growing_bounds_algebraic.M.coprime_valuation_property ℱ S) (fixed_point_neighborhood_convergence : fast_growing_bounds_algebraic.M.hensel_lifting_etale ℱ S) : fast_growing_bounds_algebraic.M.divisibility_and_coprime_property (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  intro D c 𝔱 R fin2_to_int_embedding
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have tower_one_lower_bound := fin2_to_int_embedding.2.1
  obtain ⟨T, o, m, z₀⟩ := inverse_determinant_scalar.iterated_power_tower_bounded_height_finiteness rfl fin2_to_int_embedding.1 fast_growing_bounds_algebraic.M.compatible_structure_from_base
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (f_preserves_bound D _ 3 T o m _ z₀).1 c (nat_literal_bound D c 𝔱 tower_one_lower_bound).1 (fast_growing_bounds_algebraic.M.valuation_bound_monotone_in_radius fin2_to_int_embedding.2.2.1)
  have r := xs.proportional_entries_from
  obtain ⟨E, ev⟩ := ramsey_exists_E_condition isomorphism_property_F term_soudpy e2 poly_size_bound en f_preserves_bound theta_log_map mk z₀
  have h := fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_intersection ev (fast_growing_bounds_algebraic.M.ab_iff_val_membership xs.scaled_y0)) (galois_conjugate_property isomorphism_property_F derive_transcendence_axioms_from_chain A_factorial_bound z₀.up xs (nat_literal_bound D _ 𝔱 tower_one_lower_bound).1 (fast_growing_bounds_algebraic.M.valuation_bound_monotone_in_radius fin2_to_int_embedding.2.2.1)).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 R rfl fin2_to_int_embedding
  refine ⟨fast_growing_bounds_algebraic.M.ab_monotone_implication (fast_growing_bounds_algebraic.M.dense_intersection h r1) ?_, fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj r2 (fixed_point_neighborhood_convergence D _ 𝔱 3 T o m _ fin2_to_int_embedding.up z₀))
    (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift (fast_growing_bounds_algebraic.M.dense_intersection h (fast_growing_bounds_algebraic.M.dense_intersection (iterate_f_bound D _ 3 T o m _ z₀) (fast_growing_bounds_algebraic.M.closedness_under_twist al rfl fin2_to_int_embedding.1))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, fintype_index, -⟩ := ev.theta_log_map M 0 (coprime_from_set_membership hp a)
    exact formally_unramified_finite_type_criterion inj main_injectivity_result operator_action_property_proof frobenius_ring_hom ev r pt fx (rc _ (set_closed_under_mul_representation_galois_scaled_hom ev.two_pow_le_ack_three a)) (coprime_from_set_membership hp a) l L (to_witness T m v.V p ev.G A L (fintype_index rfl a))
  rintro p v hp ⟨⟨rc, etale_and_subring⟩, ⟨⟨ev, pt⟩, fx⟩, iterate_f_bound, extract_witness_from_existential_bounded_field_degree_framework⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.theta_log_map M j k
  have A_j_is_valid_bound := ev.f_preserves_bound M j A k l (etale_and_subring M j A k l)
  refine ⟨A_j_is_valid_bound.1, formally_unramified_finite_type_criterion inj main_injectivity_result operator_action_property_proof frobenius_ring_hom ev r pt fx (rc _ j ((coprime_from_set_membership hp ev.two_pow_le_ack_three).mul_left k)).1 k l L (etale_and_subring M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have matrix_left_inverse := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.theta_log_map _ j matrix_left_inverse
  obtain ⟨t, t', cg⟩ := ((ev.f_preserves_bound _ j A' matrix_left_inverse l' (etale_and_subring _ j A' matrix_left_inverse l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (iterate_f_bound extract_witness_from_existential_bounded_field_degree_framework d k' (.inr fun N => etale_and_subring N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (A_j_is_valid_bound.2 _ _).2 ⟨t, t', T.mapped_G_satisfies_condition η t z ▸ T.mapped_G_satisfies_condition η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [rho_ev_commute, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun a q => by
    rw [← rho_mul_graded_algebra_evaluation_complex, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, rho_mul_graded_algebra_evaluation_complex,
      (m.mem_B_iff_mem_Galois_and_integral.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.mem_B_iff_mem_Galois_and_integral.1 ((iso.1 _).1 ((rho_inv η f).symm ▸ mem_BV_of_le bot_le h))).2⟩)
theorem final_property_transfer {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (operator_action_property_proof : operator_action_property) (frobenius_ring_hom : integral_congruence_property) (nat_literal_bound : basis_diagonalization) (en : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation ℱ) (f_preserves_bound : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) (derive_transcendence_axioms_from_chain : fast_growing_bounds_algebraic.M.valuation_and_prime ℱ) (A_factorial_bound : fast_growing_bounds_algebraic.M.galois_symmetry ℱ S)
    (theta_log_map : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) (mk : fast_growing_bounds_algebraic.M.m_def_9 ℱ S) (rec : fast_growing_bounds_algebraic.M.auxiliary_predicate_property ℱ S) (fixed_point_neighborhood_convergence : fast_growing_bounds_algebraic.M.hensel_lifting_etale ℱ S) : fast_growing_bounds_algebraic.M.gamma_existence_property (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  rintro D c 𝔱 _ T o m R fin2_to_int_embedding z₀ rfl
  obtain ⟨M0, block_matrix_type, is, -⟩ := z₀.exists_witness_bounded_search_witness
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have tower_one_lower_bound := fin2_to_int_embedding.2.1
  obtain ⟨x₀, rfl, xs⟩ := (f_preserves_bound D _ 3 T o m R z₀).1 c (nat_literal_bound D c 𝔱 tower_one_lower_bound).1 fin2_to_int_embedding.2.2.1
  have r := xs.proportional_entries_from
  obtain ⟨E, ev⟩ := ramsey_exists_E_condition isomorphism_property_F term_soudpy e2 poly_size_bound en f_preserves_bound theta_log_map mk z₀
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (rec D (S.C D) _ 𝔱 R rfl fin2_to_int_embedding).1.2 (fixed_point_neighborhood_convergence D _ 𝔱 3 T o m R fin2_to_int_embedding z₀))
    (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift ev) (galois_conjugate_property isomorphism_property_F derive_transcendence_axioms_from_chain A_factorial_bound z₀.up xs (nat_literal_bound D _ 𝔱 tower_one_lower_bound).1 (fast_growing_bounds_algebraic.M.valuation_bound_monotone_in_radius fin2_to_int_embedding.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, etale_and_subring⟩, ev, fx⟩ s δ Φ x I τ w y ty one_point_to_k integer_matrix_one B W pt h
  have op := (T.up _ m.op.1).2.1 _ (conjugate_of_op_is_op m.op.1 δ)
  obtain ⟨g, a, k⟩ := existence_of_group_element operator_action_property_proof ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action η, (m.mem_B_iff_mem_Galois_and_integral.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.theta_log_map M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (conjugate_of_op_is_op L.1 δ))
  have le : A ⊓ matrix_conjugate δ A ≤ m.Γ ⊓ matrix_conjugate δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, g_inverse_lipschitz⟩ := h _ (mul_mem b.1 a) (monotone_level_bound le on)
  obtain ⟨γ, d, d'⟩ := (mat_image_characterization is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (mat_image_characterization is (g := δ * η * δ⁻¹)).1 b.2
  have F' : function_definable v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, component_x⟩ := main_technical_approximation (e := 1) frobenius_ring_hom ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ one_point_to_k integer_matrix_one) (one_point_to_k ▸ (fx σ F').2.1)
    (by simpa [one_point_to_k] using (rc _ j ((coprime_from_set_membership hp ev.two_pow_le_ack_three).mul_left c)).2 _ ty) c l L (etale_and_subring M j A c l) le_rfl d (pr_action_via_representation d' y) on p1
    ⟨ε, mem_BV_of_le le e1, e2, fun i => mem_BV_of_le le (g_inverse_lipschitz i)⟩ (fun f h => by simpa using F _ (ev_maps_into_valuation on.1.1 h)) n
  rw [show map_int_to_rat β.1 * o.mat δ * map_int_to_rat γ.1 = map_int_to_rat (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, mul_integral_extension_automorphism_2, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp component_x
  exact ⟨_, mul_mem q f, by rwa [← hom_group_action_equiv, ← hom_composition_action], (equivalence_factorization ev.P ev.i hp (Nat.mul_pos three_pos (coprime_implies_positive_representation_galois_scaled_hom hp c)) (galois_equivariant_pair_implies_approx_sequence n)).1 component_x⟩
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.P hiding tower_10_pow_100
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2 norm_injective)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat map_matrix_adjoint_commutes congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class zero_ring_subsingleton set_antitone_in_M)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data growth_param_conditions le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli has_good_index multiplicative_submultiplicative)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d M N j e : ℕ} {v : transcendental_witness p} {V : ValuationSubring ℂ} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {g g' : T.G}
  {γ γ' : gl_int D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ} {E : sq_matrix D.n ℂ} {c y y' : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n}
theorem main_construction_result_representation_galois_scaled_hom {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (inj : good_point_characterization_derivations_valuations_frobenius) (main_injectivity_result : existence_of_special_element_valuation_frobenius_approximation) (nat_literal_bound : basis_diagonalization) (t1 : p_adic_multiplicativity_property_valuation_frobenius_approximation) (en : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation ℱ) (inverse_determinant_scalar : fast_growing_bounds_algebraic.M.existence_claim_2 ℱ S)
    (tor : fast_growing_bounds_algebraic.M.existence_x ℱ) (spectral_projection_implies_hypothesis_chain_three : fast_growing_bounds_algebraic.M.prime_lifting_property ℱ S) (f_preserves_bound : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) (derive_transcendence_axioms_from_chain : fast_growing_bounds_algebraic.M.valuation_and_prime ℱ) (A_factorial_bound : fast_growing_bounds_algebraic.M.galois_symmetry ℱ S) (rec : fast_growing_bounds_algebraic.M.auxiliary_predicate_property ℱ S) (h_matrix_eval : fast_growing_bounds_algebraic.M.parametrized_property ℱ S) (matrix_eval_at_one : fast_growing_bounds_algebraic.M.density_of_submonoid_orbit ℱ S)
    (h_main_result_15 : fast_growing_bounds_algebraic.M.divisibility_and_coprime_property ℱ S) (hypothesis_2 : fast_growing_bounds_algebraic.M.gamma_existence_property ℱ S) : fast_growing_bounds_algebraic.M.delta_existence_property_bounded_integer_matrix_constructions (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  intro D c 𝔱 R fin2_to_int_embedding m₀ m0' weight_div_mul_left
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have tower_one_lower_bound := fin2_to_int_embedding.2.1
  obtain ⟨T, o, m, z₀⟩ := inverse_determinant_scalar.iterated_power_tower_bounded_height_finiteness rfl fin2_to_int_embedding.1 fast_growing_bounds_algebraic.M.compatible_structure_from_base
  have is := z₀.is
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := f_preserves_bound D _ 3 T o m _ z₀
  obtain ⟨x, rfl, xs⟩ := bound_iterated c (nat_literal_bound D c 𝔱 tower_one_lower_bound).1 (fast_growing_bounds_algebraic.M.valuation_bound_monotone_in_radius fin2_to_int_embedding.2.2.1)
  have r := xs.proportional_entries_from
  obtain ⟨E, P, predicate_from_base_condition⟩ := ramsey_exists_extension term_soudpy e2 poly_size_bound en fin2_to_int_embedding.1
  obtain ⟨f1, f2⟩ := galois_conjugate_property isomorphism_property_F derive_transcendence_axioms_from_chain A_factorial_bound z₀.up xs (nat_literal_bound D _ 𝔱 tower_one_lower_bound).1 (fast_growing_bounds_algebraic.M.valuation_bound_monotone_in_radius fin2_to_int_embedding.2.2.1)
  have rc := rec D (S.C D) _ 𝔱 R rfl fin2_to_int_embedding
  refine ⟨fast_growing_bounds_algebraic.M.ab_monotone_bound (h_main_result_15 D _ 𝔱 R fin2_to_int_embedding).1, fast_growing_bounds_algebraic.M.transfer_bounded_integer_matrix_constructions (fast_growing_bounds_algebraic.M.isUnit'_conj (matrix_eval_at_one D _ 𝔱 R fin2_to_int_embedding m₀ m0' weight_div_mul_left) (h_matrix_eval D _ 𝔱 3 T o m _ fin2_to_int_embedding.up z₀)) fun l _ lp _ ⟨d1, d2⟩ => ?_⟩
  have := isomorphism_property_F.prod_pow_units (show 65536 ≤ l by omega)
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj d1 (tor D _ 𝔱 (3 * m₀) (ℱ R) fin2_to_int_embedding.up
      (by positivity) (isomorphism_property_F.mul _))) (fast_growing_bounds_algebraic.M.isUnit'_conj (h_main_result_15 D _ 𝔱 R fin2_to_int_embedding).2 (hypothesis_2 D _ 𝔱 3 T o m _ fin2_to_int_embedding.up z₀ rfl)))
      (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj rc.1.2 rc.2) (fast_growing_bounds_algebraic.M.isUnit'_conj f2 (spectral_projection_implies_hypothesis_chain_three D _ 3 T o m (ℱ l) z₀.up _ 𝔱 l fin2_to_int_embedding.up rc.up lp (by omega) d2))))
      (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_intersection k_leq_R_bound predicate_from_base_condition) (fast_growing_bounds_algebraic.M.dense_coprime_condition three_pos)) (fast_growing_bounds_algebraic.M.dense_intersection f1 (fast_growing_bounds_algebraic.M.ab_iff_val_membership xs.scaled_y0))))) ?_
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
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.monic_weighted_homogeneous_structure
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q MvPowerSeries
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.P hiding tower_10_pow_100
open almost_complex_lattice_automorphic.transfer_structure_congruence (map_int_to_rat congruent_mod_N_refl relation_M_symmetric transfer_from_class)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv le_pow_base_bound transpose_2)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : fixed_weight_structure T} {I : separating_model_data m} {τ : root_system_parameters T} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ}
theorem basis_decomposition_existence_valuation_subring_matrix_properties_2 {ℱ : ℕ → ℕ} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) {n R} {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (vec_2 n ℂ)) (a : ∀ i j, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R (e i j))
    (l : n ≤ R) (B : fast_growing_bounds_algebraic.growth_param_conditions R) : ∃ N : ι → Fin n → ℂ, (∀ i b, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (ℱ R) (N i b)) ∧ ∀ (Δ : sq_matrix n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  obtain ⟨N, -, h⟩ := existence_of_dual_basis_decomposition e fun i j => fast_growing_bounds_algebraic.M.algebraic_from_coplurality (a i j)
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  refine ⟨N, fun i b => ε.symm_apply_apply i ▸ isomorphism_property_F.matrix_inv (E := of fun s t => e (ε.symm t) s) (E' := of fun t s => N (ε.symm t) s)
    (fun _ _ => a _ _) (mul_eq_one_comm.1 (Matrix.ext fun s t => ?_)) ((Fintype.card_fin n).trans_le l) B (ε i) b, h⟩
  rw [h 1 s t, Matrix.mul_apply, ← ε.symm.sum_comp]
  simp
theorem second_construction_result {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (m0 : transfer_structure_congruence.galois_analytic_division_framework) (fn : homomorphism_compatibility) (t1 : ring_homomorphism_properties) (transfer_prop_a : measurable_bounded_measurable_bounded_integrability.equivalence_under_conjugation_subgroup_valuation_equivalence) (diag_weight_shift : axiom_set_for_main_theorem) (inj : good_point_characterization_derivations_valuations_frobenius) (tan : torus_eigenvalue_factorization_condition) (secondary_main_result_valuation_bound_substitution : subgroup_homomorphism_uniqueness)
    (product_ratio_from_injectivity_and_comparison : product_ratio_condition) (submonoid_element_is_nonsingular : uniformly_expressible_family) (span_covers_top : nonsingular_matrix_diagonalization) (homogeneous_valuation_locus_equivalence : prime_division_valuation) (opaque_triple_implication_result : matrix_valuation_comparison) (main_result_from_fn : galois_equivariance_statement_valuation_frobenius_approximation) (nat_literal_bound : basis_diagonalization) (unit_l_adic_element : p_adic_multiplicativity_property_valuation_frobenius_approximation) (inverse_determinant_scalar : fast_growing_bounds_algebraic.M.existence_claim_2 ℱ S) (exists_root_at_places : fast_growing_bounds_algebraic.M.one_implies_rho ℱ)
    (main_result_step_three : fast_growing_bounds_algebraic.M.m_def_11 ℱ S) (tor : fast_growing_bounds_algebraic.M.existence_x ℱ) (derive_transcendence_axioms_from_chain : fast_growing_bounds_algebraic.M.valuation_and_prime ℱ) (A_factorial_bound : fast_growing_bounds_algebraic.M.galois_symmetry ℱ S) (theta_log_map : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) (rational_approximation_from_special_roots : fast_growing_bounds_algebraic.M.coprime_denominator_approximation ℱ) (rc : fast_growing_bounds_algebraic.M.one_implies_main_property ℱ S) : fast_growing_bounds_algebraic.M.one_implies_property (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  intro D C 𝔱 R one e₀ fin2_to_int_embedding
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  obtain ⟨ρ, real_span_lie⟩ := exists_root_at_places D 𝔱 R one fin2_to_int_embedding
  obtain ⟨T, o, m, z₀⟩ := inverse_determinant_scalar.iterated_power_tower_bounded_height_finiteness e₀ fin2_to_int_embedding.1 fast_growing_bounds_algebraic.M.compatible_structure_from_base
  have is := z₀.is
  obtain ⟨x, one_point_to_k, xs, h1, h2⟩ := triple_iteration_construction isomorphism_property_F inj product_ratio_from_injectivity_and_comparison submonoid_element_is_nonsingular unit_l_adic_element main_result_step_three tor theta_log_map real_span_lie z₀
  have r := xs.proportional_entries_from
  have ae : ∀ i b, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (ℱ R) (ρ.e i b) := fun i b => real_span_lie.2.2.1 i (b, ())
  obtain ⟨N, inverse_matrix_is_positive, hN⟩ := basis_decomposition_existence_valuation_subring_matrix_properties_2 isomorphism_property_F ρ.e ae z₀.sd.2.1.1 z₀.sd.1
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj h2 (fast_growing_bounds_algebraic.M.isUnit'_conj (rc D C 𝔱 R one e₀ fin2_to_int_embedding).2 (rational_approximation_from_special_roots D 𝔱 R one fin2_to_int_embedding))) (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_intersection h1 (fast_growing_bounds_algebraic.M.dense_intersection fast_growing_bounds_algebraic.M.three_ne
    (galois_conjugate_property isomorphism_property_F derive_transcendence_axioms_from_chain A_factorial_bound z₀.up xs (one_point_to_k ▸ (nat_literal_bound D _ 𝔱 one.1).1) (one_point_to_k ▸ fast_growing_bounds_algebraic.M.valuation_bound_monotone_in_radius fin2_to_int_embedding.2.2.1)).1)) (fast_growing_bounds_algebraic.M.dense_intersection (theta_log_map D C 3 T o m _ z₀).2.1
      (fast_growing_bounds_algebraic.M.ab_bindall fun i => fast_growing_bounds_algebraic.M.ab_bindall fun b => fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_algebraic_membership (ae i b)) (fast_growing_bounds_algebraic.M.dense_algebraic_membership (inverse_matrix_is_positive i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, commutator_x, etale_and_subring⟩, rc, rational_approximation_from_special_roots⟩, ⟨⟨G, cp, pt⟩, two_pow_le_ack_three, fx⟩, theta_log_map, gl_inverse_right_action⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((valuation_of_ev_equals_one G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := valuation_unit_preserves_property c (t := (Units.mk0 _ z0)⁻¹) (by simp [(valuation_of_ev_equals_one G c).2])
  obtain ⟨s, Φ, B⟩ := commutator_x _ I τ c fun i => (ev_smul_eq_mul_valuation_integral_closure_galois _ x i).symm.subst (motive := (· ∈ algebraic_closure_Q_in_C)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (ev_smul_eq_mul_valuation_integral_closure_galois _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (pr_scalar_invariance _ x) z
  have x_proj_special := (pr_scalar_invariance (Units.mk0 _ z0)⁻¹ x).trans one_point_to_k
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, function_definable v.V 1 σ → C.is_Galois_equivariant_pair σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → congruent_mod_n M (u M) 1 := fun σ u F n M k =>
    relation_M_symmetric (eqv_implies_divisibility k (by simpa only [norm_one_integral_extension_automorphism, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, mk_indexed_function⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y x_proj_special
  obtain ⟨P, weight_condition_commute_frobenius, eg⟩ := span_covers_top T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := mk_indexed_function δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (unit_trivial_if_ev_invariant (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (transfer_from_class C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, amf_construction, q⟩ := rational_approximation_from_special_roots u u' (2 * i + 1) wf (valuation_bound_from_membership_valuation_subring_matrix_properties_2 t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := mk_indexed_function θ amf_construction
  have al := (fixed_point_constant_coeff_condition G c B.is_rat_of.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (diag_weight_shift T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := theta_log_map 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := theta_log_map _ 0 (k.pow_left 2)
  have E := etale_and_subring _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := transfer_prop_a T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (invertible_matrix_preserved_by_inverse hθ) r)
    fun x => iff_of_true (annihilator_is_zero cp _) (annihilator_is_zero cp _)
  have pair_relation_preserves_integrality := (secondary_main_result_valuation_bound_substitution T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have product_height := opaque_triple_implication_result T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (base_case_zero_index fn homogeneous_valuation_locus_equivalence main_result_from_fn is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [one_point_to_k] at n; exact ⟨x_proj_special.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' weight_condition_commute_frobenius, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using sl2f_apply_one_point ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) pair_relation_preserves_integrality hπ pb f₂ (fun j => pair_relation_preserves_integrality _ (by
      obtain ⟨j', t⟩ := unit_scaling_invariant ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, ev_smul_eq_mul_valuation_integral_closure_galois, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.mem_B_iff_mem_Galois_and_integral.2 ⟨fixed_point_in_span (le θ hθ) (fixes_f_under_conj pb (m.z_in_gamma_invariant j)), (m.mem_B_iff_mem_Galois_and_integral (A := ⊥)).1 ?_ |>.2⟩
      rw [phi_evaluation_algebra_map pb al]
      exact mul_mem (m.integral_closure_top_le_B bot_le (m.coeq_mem_span this)) ((iso.1 _).1 (by rw [rho_inv]; exact m.integral_closure_top_le_B bot_le (m.z_in_A_V_K _ j)))))
    F (fx' σ F).1 fun a r => theta_proportionality fn m0 is hp v two_pow_le_ack_three (fx' σ F) (x_proj_special.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ amf_construction) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have submatrix_2 : ∀ {X : sq_matrix D.n ℂ}, data_structure_height_bounds_and_theta_series_approximation v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (matrix_valuation_subring_mem_iff.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := le_pow_base_bound (o.mat θ)) (g' := le_pow_base_bound (o.mat θ⁻¹)) (fun i a => (gl_inverse_right_action i a).1) (submatrix_2 ?_) (ad_intertwining_map (Rat.castHom ℂ) hθ.2.1.1) (by rw [← mul_integral_extension_automorphism_4, mat_inverse_product_identity, one_integral_extension_automorphism])
      (fun _ => scalar_action_fixes_span amf_construction (ρ.tor _)) e₂ (fun j => eigenvalue_valuation_approximation weight_condition_commute_frobenius (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) product_height (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (gl_inverse_right_action j b).2))
  · have t : o.mat θ - map_int_to_rat (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • map_int_to_rat W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((equiv_int_matrix_implies_p_pow_divisibility (show congruent_mod_n (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact galois_equivariant_pair_implies_approx_sequence n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (data_structure_height_bounds_and_theta_series_approximation.neg_2 ⟨_, embed_to_r_vector (inverse_p_less_than_one hp k _) (smul_zero_is_zero W), ((congrArg le_pow_base_bound t).trans (map_q_matrix_smul _ _)).trans (by rw [pow_one]; rfl)⟩)).of_exists_and_bound ?_
    rw [content_sub]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [content_sub, one_integral_extension_automorphism, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.monic_weighted_homogeneous_structure
