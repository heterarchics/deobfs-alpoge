import Proofs.bounded_field_degree_height
import Proofs.bounded_monic_evaluation
import Proofs.integral_closure_basis
import Proofs.approximation_relation_properties_2
import Proofs.ackermann_growth_bounds
import Proofs.galois_fixed_field_lift

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 IntermediateField tower_exp_and_integral_bounds

def conjecture_main_statement_bounded_field_degree_framework (F : ℕ → ℕ) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) 𝔱 R, Top.is_zero_or_monomial D → basis_existence_decomposition.good_trivialization_at_R R D D.y₀ 𝔱 → ∃ (l : ℕ) (H : frobenius_lift_framework.graded_structure D.n l) (P : sq_matrix D.n ℂ),
  choice_admissibility H.L (F R) ∧ basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds (F R) P ∧ algebraic_group_decomposition.Std H ∧ IsUnit P ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, algebraic_group_decomposition.cartan_involution_structure H x → P *ᵥ x ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie 𝔱 : Set (vec_2 D.n ℝ)))
namespace integral_dependence_proof
variable {R R' n : ℕ} {F : ℕ → ℕ} {D : data_bundle_almost_complex_lattice_automorphic}
theorem monotone_in_Y_bound {L : structure_alt_jac n} (h : choice_admissibility L R) (l : R ≤ R') : choice_admissibility L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem diag_bound_mono (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' := ⟨h.1.trans l, monotone_in_Y_bound h.2.1 l, fun j => denominator_monotone (h.2.2 j) l⟩
theorem sub_le_implies_sub_le {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} (h : fast_growing_bounds_algebraic.C.bounded_by_iterated R ρ a) (l : R ≤ R') : fast_growing_bounds_algebraic.C.bounded_by_iterated R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem element_condition_monotone {C : D.galois_descent_data_approximation_admissibility} {s K N} {a : matrix_degree_bounded.tale_data_structure C s K N} (h : fast_growing_bounds_algebraic.C.valuation_matrix_data R a) (l : R ≤ R') : fast_growing_bounds_algebraic.C.valuation_matrix_data R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer p.2.2 l⟩, ⟨denominator_monotone q.1 l, q.2⟩, sub_le_implies_sub_le u l, fun i => sub_le_implies_sub_le (v i) l,
    fun b => ⟨(w b).1, fun i => sub_le_implies_sub_le ((w b).2.1 i) l, fun i => sub_le_implies_sub_le ((w b).2.2 i) l⟩⟩
theorem group_condition_monotone {C : D.galois_descent_data_approximation_admissibility} {g : local_data_structure_weight_decomposition_proximity D C} (h : quadratic_form_bound_span R g) (l : R ≤ R') : quadratic_form_bound_span R' g :=
  let ⟨a, b, c, d, e, f, k⟩ := h
  ⟨diag_bound_mono a l, b.trans l, monotone_in_Y_bound c l, monotone_in_Y_bound d l, fun i j => denominator_monotone (e i j) l, f.trans l, fun x y => element_condition_monotone (k x y) l⟩
theorem componentwise_membership {q : ℚ} (h : vanishing_ideal_cone_geometry R q) : vanishing_ideal_cone_geometry R (q : ℂ) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem algebraic_from_coplurality {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : IsAlgebraic ℚ z :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem scaled_sum_in_span (bounded_complex_number_property_holds_root_norm_and_integrality : K.bounded_complex_number) {U : nat_le_mul_class n} (h : basis_existence_decomposition.bounded_sum_inductive R U) (l : R.factorial * R ≤ R') : transfer_structure_congruence.bounded_rational_submodule U R' :=
  h.trans (Submodule.span_le.2 fun x ⟨u, s⟩ => by
    have q := fun i => (bounded_complex_number_property_holds_root_norm_and_integrality R _ (componentwise_membership (s i))).2.2.2.2.2.2 _ rfl
    choose c hc using fun i => Nat.dvd_factorial (x i).den_pos (q i).1
    have f : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
    rw [← inv_smul_smul₀ f x]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨U.smul_mem _ u, fun i => c i * (x i).num, funext fun i => ?_, fun i => ?_⟩)
    · rw [Pi.smul_apply, smul_eq_mul, hc i, cast_vec_int_to_rat, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
      push_cast; rfl
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hc i).symm))) (q i).2 (abs_nonneg _)
        (Int.natCast_nonneg _)).trans (by exact_mod_cast l))
theorem eval_le_constant_bound (g : fast_growing_structure F) (R : ℕ) : R ≤ F R := (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans (g.le R)
theorem iterate_bound_by_threshold (g : fast_growing_structure F) {k : ℕ} (h : k ≤ 99) : F^[k] R ≤ iterate_99 F R := Function.monotone_iterate_of_id_le (eval_le_constant_bound g) h R
theorem f_preserves_bound (g : fast_growing_structure F) (bounded_complex_number_property_holds_root_norm_and_integrality : K.bounded_complex_number) {c 𝔱} (h : basis_existence_decomposition.good_trivialization_at_R R D c 𝔱) : M.dc_condition D c 𝔱 (F R) :=
  ⟨diag_bound_mono h.1 (eval_le_constant_bound g R), h.2.1, fun j => denominator_monotone (h.2.2.2 j.1) (eval_le_constant_bound g R), scaled_sum_in_span bounded_complex_number_property_holds_root_norm_and_integrality h.2.2.1
    ((gl_scaling_invariance.up (gl_scaling_invariance.filter_mul_step h.1.1 (gl_scaling_invariance.A_factorial_bound (j := 0) h.1.1 le_rfl) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl))).trans (g.le R))⟩
theorem span_implies {ζ : ℂ} {σ : ℂ ≃+* ℂ} (h : σ ζ = ζ) : ∀ a ∈ adjoin ℚ {ζ}, σ a = a := fun _ ha =>
  (adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2
    (Set.singleton_subset_iff.2 h) ha

theorem uniform_liftability_of_valid_section {S : zeta_measure_structure} (g : fast_growing_structure F) (bounded_complex_number_property_holds_root_norm_and_integrality : K.bounded_complex_number) (pair_action_identity : K.bounded_set_finiteness) (leaf_2 : loc_global_hypotheses) (nm : ∀ D R, bounded_integral_element_bounded_integrality D R → (S.C D).r 3 ≤ F R)
    (sl : basis_existence_decomposition.consequences F) {G : ℕ → ℕ} (approximation_main_estimate : conjecture_main_statement_bounded_field_degree_framework G) (shifted_finsupp_construction : ∀ R, G R ≤ F^[4] R)
    (mod : M.m_property F S fun R 𝒢 => ∀ a ∈ 𝒢, fast_growing_bounds_algebraic.C.valuation_matrix_data R a) (all : M.is_valid_section F S) :
    uniform_liftability (iterate_99 F) S := fun D R sd ite_choice => by
  obtain ⟨𝔱, b⟩ := (sl D R sd ite_choice).1
  have k_leq_R_bound := f_preserves_bound g bounded_complex_number_property_holds_root_norm_and_integrality b
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, ⟨h1, h2, h3⟩, s1, h4, minimum_exponential_sum_implies_zero_derivative, h5, reduction_coordinate_height_dichotomy, s2, cancellation_mod_three, existence_bound_nat_param, h7, z_sub_x_ne_zero⟩ :=
    mod D _ 𝔱 1 _ k_leq_R_bound one_pos (le_trans (by norm_num) k_leq_R_bound.1.1)
  obtain ⟨l₀, H₀, P₀, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure⟩ := approximation_main_estimate D 𝔱 _ ite_choice b
  have product_height := And.intro ad_J_is_idempotent_cubed (And.intro galois_division_valuation (And.intro (fun i j => algebraic_from_coplurality (double_poly_map i j)) transfer_integral_closure))
  have u := shifted_finsupp_construction (F R)
  have u0 : F R ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (eval_le_constant_bound g) (by omega : 0 ≤ 4) _
  have double_submodule_via_product : F (F (F R)) ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (eval_le_constant_bound g) (by omega : 2 ≤ 4) _
  obtain ⟨-, -, ζ, integer_matrix_one, -, four_vector_interleave, -⟩ := pair_action_identity _ {z | vanishing_ideal_cone_geometry (F^[4] (F R)) z} (b.1.1.trans u0) fun _ => id
  have power_p_minus_one_in_closure := fun (σ : ℂ ≃+* ℂ) (h : σ ζ = ζ) a (ha : a ∈ M.adjoin_set_from_b (F^[4] (F R))) => span_implies h a (four_vector_interleave.ge ha)
  have total_scale := fun σ h a (ha : a ∈ K) => power_p_minus_one_in_closure σ h a (adjoin.mono ℚ _ _ (fun _ y => denominator_monotone y double_submodule_via_product) (cancellation_mod_three ha))
  have t1 : F R ≤ iterate_99 F R := iterate_bound_by_threshold (k := 1) g (by omega)
  have sum_bounded_by_next_growth : F (F (F R)) ≤ iterate_99 F R := iterate_bound_by_threshold (k := 3) g (by omega)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, reduction_coordinate_height_dichotomy, h7⟩, l₀, H₀, P₀, product_height⟩, ζ, group_condition_monotone ⟨diag_bound_mono b.1 u0,
    (nm D R sd).trans u0, monotone_in_Y_bound s1 double_submodule_via_product, monotone_in_Y_bound m1 u, fun i j => denominator_monotone (double_poly_map i j) u, s2.trans double_submodule_via_product,
    fun a y => element_condition_monotone (existence_bound_nat_param a y) double_submodule_via_product⟩ (iterate_bound_by_threshold (k := 5) g (by omega)),
    denominator_monotone integer_matrix_one ((gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by omega)).trans ((g.le _).trans (iterate_bound_by_threshold (k := 6) g (by omega)))), fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', coeff_in_f, w, valuation_power_set_bound, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := leaf_2.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', coeff_in_f, w, valuation_power_set_bound, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (z_sub_x_ne_zero p (by omega) w).2 fun a ha boolean_component_weight => e.lower_tail_sup.2 (by
    have := (v'.fr a).2 ((valuation_power_set_bound a).1 boolean_component_weight)
    rwa [total_scale _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(leaf_2.2 p e).2.2.1.2, v', coeff_in_f, valuation_power_set_bound⟩
  have a := (all D D R sd sd p hp.out (by omega) w.V w.lt w.lt).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, reduction_coordinate_height_dichotomy, h7⟩, l₀, H₀, P₀, product_height, δ, 𝒜, Φ, ⟨n0, total_scale _ hz, fun i j =>
    power_p_minus_one_in_closure _ hz _ (subset_adjoin _ _ (denominator_monotone (double_poly_map i j) u))⟩, sp, cr, a.1, a.2, minimum_exponential_sum_implies_zero_derivative⟩, rfl, rfl⟩

end integral_dependence_proof
end fast_growing_bounds_algebraic.bounded_field_degree_framework
