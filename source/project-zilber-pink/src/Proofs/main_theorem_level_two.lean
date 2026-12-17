import Proofs.integral_transfer_approximant
import Proofs.bounded_field_degree_2
import Proofs.eigenvalue_torsion_height
import Proofs.tower_positive_condition_3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.T
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition modulus_exponent_shifted K A MvPowerSeries Filter Topology
open frobenius_lift_framework (complex_structure_matrix)
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l} {P U : triplet_structure e} {Δ : uniformizer_structure Λ P} {ρ : ℝ}
  {ev eval2_vanishing_specialized : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V} {g : sq_matrix e.s.N ℂ}
end
variable (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) (fb : teichmuller_lift_step2) (property_N : algebraic_group_decomposition.integral_lattice_basis_property) (leaf_2 : loc_global_hypotheses) (red : filtration_structure_module_map_teichmuller_2.equivalence_relation_and_approximation)
include ty nat gl_int_to_matrix_R fb property_N leaf_2 red
theorem main_result_gamma_decomposition_and_transfer (lx : exponential_map_uniqueness_condition) (modified_derivative_sequence : derivation_extension_step3) : iterative_approximation_property := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := main_theorem_14_tower_positive_condition ty nat gl_int_to_matrix_R fb property_N leaf_2 red lx D C g s
  obtain ⟨c2, -, h2⟩ := modified_derivative_sequence _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ P Δ
  have E : bounded_commutator_data e := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := leaf_2.2 p e.toLoc
  obtain ⟨o, approx_of_leq_R, pc⟩ := Δ.ok
  obtain ⟨f1, f2, φ, G, f, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := Δ.iso
  obtain ⟨i, P₀, fiber_norm_scaling, u⟩ := Δ.inverse_transition_map
  have ack_monotone_add : weight_condition_and_lattice_diff e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have N : transfer_property_hensel_lift_isometry_admissibility e.toLoc Δ.a (prod_pow_units Δ.c) Δ.F Δ.k⁻¹ := fun A _ => K.nat _ _ _ o A _ _ _ ⊤ _ _ (integral_at_top u.1) fun i =>
    h2 Λ p _ hasDerivAt_product_scaled (by omega) (modulus_exponent_shifted.power_bounds e.toapprox_condition_A) _ _ _ o _ _ _ _ ⊤ _ e.sigma_on_W Δ.a.φ (.id _) Δ.F Δ.a.G G _ (lift_trivial_congruence e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (approx_of_leq_R i).2, pc⟩ ⟨1, K.one_2 o (teichmuller_lift_p_odd_prime hasDerivAt_product_scaled E.p_gt_three o.pad.1) _, (one_mul _).symm⟩ l_fixes_vector_c
      (isometry_inverse bracket_mul_vec_commute_phi (bounded_det_F ack_monotone_add)) _ (col_dot_symm o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 MvPowerSeries.C (Δ.a.d i))
  clear h1 h2 w
  refine ⟨fun p_lifts_to_ring => ?_, fun ρ U ev g v => ⟨⟨(E.gamma_in_level3_implies_L_property (e.K.subtype.comp e.W.subtype) v.2.2.2.2.1).1.1.1, _, _, _, (map_weight_support_and_adic_conditions_3 ack_monotone_add ev).1, quotient_ker_map_first f2 _,
    v.2.2.2.2.2⟩, fun r1 => ⟨fun z Q s embed_to_r_vector m => ?_, fun B eval2_vanishing_specialized e_base_sequence w_of_EE_identity w_of_WEx_identity => ?_⟩⟩⟩
  · have := eq_symm_idempotent_eigenvalue_bounds (E.eq fiber_norm_scaling p_lifts_to_ring ⟨p_lifts_to_ring.1, _, _, _, (map_weight_support_and_adic_conditions_3 ack_monotone_add (e.ι.comp constantCoeff)).1, quotient_ker_map_first f2 _, u⟩)
    exact ⟨e.ι.comp constantCoeff, rel_implies fiber_norm_scaling.1 this, fun x => congrArg e.ι (constantCoeff_C x), fun j => by simp, zero_lt_one,
      (E.gamma_in_level3_implies_L_property e.W.subtype i).2.2 e.K.subtype, unique_representation_of_bounded_integer_structure u this⟩
  · obtain ⟨Z, rfl, t⟩ := exists_b_matching_v s
    rw [pow_one] at embed_to_r_vector m
    have t := double_iterate_property t p
    obtain ⟨eval2_vanishing_specialized, Y, -, y, -, f'⟩ := count_in_set K o E.predicate_from_base_condition ev (bounded_mul_F (ex_in E.h_mu_property (ad_neg_nilpotent t) (vector_weight_support.neg_2 fun i z => m i fun q => z (Subtype.ext q))) one_weight_support_and_adic_conditions)
      (ex_off_diagonal_divisibility one_satisfies_congruence)
    exact ⟨eval2_vanishing_specialized, _, (E.on N r1 v y t f').2 Q embed_to_r_vector⟩
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 e_base_sequence
  have pd := prime_power_divisibility_gamma_decomposition_and_transfer hasDerivAt_product_scaled E.p_gt_three E.v B
  obtain ⟨⟨Y, y, -⟩, y'⟩ := K.ty _ _ _ o _ _ _ ev eval2_vanishing_specialized pd (ideal_span_divisibility_property E.p_gt_three v (pow_ne_zero _ zeta_eval_pair) w_of_EE_identity fun i => divisibility_iff_padic_norm_bound.2 ((w_of_WEx_identity i).trans (valuation_of_prime_power_gamma_decomposition_and_transfer _).ge))
  obtain ⟨Z, ⟨z, fl⟩, -⟩ := (K.gl_int_to_matrix_R _ _ _ o _ _ _ ev pd).2 Y (y' Y y).1 fun i j l => by
    simpa [one_satisfies_congruence i j l] using Ideal.mem_span_singleton.1 ((y' Y y).2.1 i j)
  have t := (pow_three _).trans (E.h_mu_property.three_way_shifted_sum z z z)
  have q := ex_neg_mul_ex_eq_one E.h_mu_property (double_iterate_property t (p ^ (B + 1)))
  obtain ⟨⟨Q, s⟩, m⟩ := E.on N r1 v y (double_iterate_property t _) (unit_factorization (by rw [mul_one, q]; exact one_satisfies_congruence) fl (bounded_det_F (y' Y y).1) (isUnit_det_of_left_inverse q))
  exact ⟨_, Q, _, fun i v => z i fun q => v (by simp [q]), finSuccEquiv_degree_bounded t, s, m Q s⟩
theorem exponential_map_implies_power_series_factorization (lx : exponential_map_uniqueness_condition) : injective_power_series_factorization := fun D C g s => (main_theorem_14_tower_positive_condition ty nat gl_int_to_matrix_R fb property_N leaf_2 red lx D C g s).compose_bounded_search_witness fun _ H => ⟨H.1, by
  rintro p _ e q l P h ⟨i, c, x, j, a, f, u⟩
  have E := H.2 p e q l
  have K := E.K ⊤
  have a : weight_condition_and_lattice_diff e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  have pa := analytic_at_zero_of_mv_power_series (σ := Fin e.s.m) E.v
  have G := K.h_mu_property _ _ pa.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨i', f₀, co, -⟩ := e.full_system_cond.fn _ c u.1
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : vec_2 e.s.N (MvPowerSeries (Fin e.s.m) e.w.V), Z = ∑ k, Pi.single (e.s.low k).1 (X k) := ⟨_, rfl⟩
  have z : main_arithmetic_geometry_results e.H e.μ ⊤ Z := fun r v => ⟨by
    rw [one_point_weighted_sum_probabilistic_independence_bounds, Finset.sum_apply] at v
    obtain ⟨k, -, v⟩ := Finset.exists_ne_zero_of_sum_ne_zero v
    obtain rfl : r = e.s.low k := by_contra fun q => v (Pi.single_eq_of_ne q _)
    have := e.hH.2.2 (e.s.low k); rw [(e.s.low k).2] at this; omega, trivial⟩
  have t := (pow_three _).trans (G.three_way_shifted_sum z z z)
  obtain ⟨ψ, Y, -, y, ay, fl⟩ := count_in_set K (integral_at_top u.1) (teichmuller_lift_p_odd_prime hasDerivAt_product_scaled E.p_gt_three pa) (MvPowerSeries.C.comp x)
    (bounded_mul_F (ex_in G (ad_neg_nilpotent (double_iterate_property t p)) fun _ _ => trivial) (map_weight_support_and_adic_conditions_3 a MvPowerSeries.C)) (ex_off_diagonal_divisibility (quotient_ker_map_first f _))
  have key : ∀ {A : Type} [CommRing A] (τ : _ →+* A) (ι : e.w.V →+* A), τ.comp MvPowerSeries.C = ι →
      weight_decomposition_data e.H (prod_pow_units c) (Ideal.span {(p : A)}) (ι.comp x) (τ.comp ψ) (Y.map τ) ∧
      strict_weight_vanishing e.H e.μ (ex e.H (-((p : A) • τ ∘ Z)) * j.map ι * (Y.map τ)⁻¹) := by
    rintro A _ τ _ rfl
    have := quotient_ker_map_first fl τ
    rw [Matrix.map_mul, Matrix.map_mul, inv_map_ring_hom (bounded_det_F ay), G.ex_base_change, show τ ∘ (-(_ • Z)) = -((p : A) • τ ∘ Z) by funext i; simp] at this
    exact ⟨ideal_relation_map τ y (ideal_pp_map τ), this⟩
  refine ⟨i', fun r => ψ (f₀ r), (injective_iff_map_eq_zero (mulVecLin _)).2 fun w hw => ?_, fun ev Q y' F embed_to_r_vector r => ?_⟩
  · obtain ⟨y0_in_domain_X, f_i_nonzero⟩ := key constantCoeff (.id _) constantCoeff_comp_C
    rw [show constantCoeff ∘ Z = 0 by funext i; simp [one_point_weighted_sum_probabilistic_independence_bounds, Pi.single_apply, apply_ite constantCoeff], smul_zero, neg_zero, hypothesis_structure_nonzero_weights.complex_exponential_at_zero_equals_one,
      one_mul, show j.map (RingHom.id _) = j from rfl] at f_i_nonzero
    have a0 := map_weight_support_and_adic_conditions_3 ay constantCoeff
    have := relation_mul_limit_integral_valuation (product_inverse_in_S f_i_nonzero (bounded_det_F (bounded_mul_F a (action_inverse_id a0)))) f
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (bounded_det_F a0), nonsing_inv_mul_cancel_right _ _ (bounded_det_F a)] at this
    have x0 := K.semitriviality_mod_p (integral_at_top u.1) E.predicate_from_base_condition y0_in_domain_X.1 y0_in_domain_X this
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors e.w.V) w
    choose v boolean_component_weight using hb
    let d : MvPowerSeries (Fin e.s.m) e.w.V →+ e.w.V := .mk' (fun G => ∑ k, constantCoeff (pderiv k G) * v k) fun _ _ => by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    have L : good_structure_bundle constantCoeff d := fun _ _ => by
      simp only [d, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    obtain ⟨s, s1, s2⟩ := e.full_system_cond.eta _ c u.1 i' f₀ co
    have d0 := div_p_in_V (x := constantCoeff.comp ψ) E.v s s1 s2 (d := d.comp ψ.toAddMonoidHom)
      (fun a b => (congrArg d (map_mul ψ a b)).trans (L _ _)) fun r => Subtype.val_injective (by
        have := congrArg (b.1 • ·) (congrFun hw r)
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, Finset.smul_sum, ← mul_smul_comm, ← boolean_component_weight] at this
        simpa [d, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, -coeff_zero_eq_constantCoeff] using this)
    obtain ⟨one_le_y_x, f1⟩ := key L.omega_T_property (TrivSqZeroExt.inlHom _ _) (RingHom.ext fun r => TrivSqZeroExt.ext (constantCoeff_C r)
      (show d _ = 0 by simp [d]))
    have pd := teichmuller_lift_p_odd_prime hasDerivAt_product_scaled E.p_gt_three (analytic_at_zero_of_dual_number E.v)
    rw [show L.omega_T_property.comp ψ = (TrivSqZeroExt.inlHom _ _).comp x from RingHom.ext fun r => TrivSqZeroExt.ext
      (DFunLike.congr_fun x0 r).symm (d0 r)] at one_le_y_x
    rw [(K.ty _ _ _ (integral_at_top u.1) _ _ _ _ _ pd one_le_y_x.1).1.unique one_le_y_x (K.one_2 (integral_at_top u.1) pd _), inv_one, mul_one, ← smul_neg] at f1
    have := ((K.gl_int_to_matrix_R _ _ _ (integral_at_top u.1) _ _ _ ((TrivSqZeroExt.inlHom _ _).comp x) pd).2 1 one_weight_support_and_adic_conditions fun i j l => by
      rw [one_satisfies_congruence i j l]; exact dvd_zero _).unique (y₁ := -(L.omega_T_property ∘ Z)) (y₂ := 0) ⟨fun i q => z i fun v => q (by simp [v]), by
        rw [one_mul]; exact cancel_2 (quotient_ker_map_first f _) (bounded_det_F (map_weight_support_and_adic_conditions_3 a _)).isRegular f1⟩ ⟨fun _ q => (q rfl).elim, by
        rw [smul_zero, hypothesis_structure_nonzero_weights.complex_exponential_at_zero_equals_one, one_mul]; exact one_satisfies_congruence⟩
    refine funext fun k => (smul_eq_zero.1 ((boolean_component_weight k).symm.trans ?_)).resolve_left (nonZeroDivisors.coe_ne_zero b)
    have : d (Z (e.s.low k)) = 0 := congrArg TrivSqZeroExt.snd (neg_eq_zero.1 (congrFun this (e.s.low k)))
    simpa [d, one_point_weighted_sum_probabilistic_independence_bounds, Pi.single_apply, Subtype.val_inj, pderiv_X, apply_ite constantCoeff] using this
  · obtain ⟨one_le_y_x, f1⟩ := key ev.toRingHom (.id _) (RingHom.ext ev.commutes)
    obtain ⟨F₀, o, -⟩ := factor_decomposition_of_F E.p_gt_three dvd_rfl r ((E.mk' (double_iterate_property (by rw [ad_ring_hom_map, t, Matrix.map_zero _ (map_zero _)]) _) i a f u one_le_y_x f1).2 Q (by
        convert embed_to_r_vector using 1; funext i; simp [one_point_weighted_sum_probabilistic_independence_bounds, Pi.single_apply, apply_ite ev, Finset.mul_sum, apply_ite Subtype.val]))
    exact ⟨(co _ _ _ o).1.2.1, fun r => ((co _ _ _ o).2 r).symm⟩⟩
theorem main_theorem_level_2_unconditional : main_theorem_level_2 := fun _ _ _ lx main_result_Q function_splitting_via_height_and_symmetrization power_series_uniqueness_instance exponential_map_implies_power_series_existence trivial_implication_from_global_hypotheses_field_extension_approximation _ _ _ D C g s => by
  obtain ⟨c1, c0, h1⟩ := main_theorem_14_tower_positive_condition ty nat gl_int_to_matrix_R fb property_N leaf_2 red lx D C g s
  obtain ⟨c2, -, h2⟩ := trivial_implication_from_global_hypotheses_field_extension_approximation g.toapprox_condition_A
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l M k P h y F z w L ⟨i, c₀, x₀, j₀, a₀, f₀, u₀⟩ r submatrix_2 ln
  have E : bounded_commutator_data e := h1 p e rfl (by omega)
  replace h2 := h2 p e.toLoc rfl (by omega)
  clear h1 trivial_implication_from_global_hypotheses_field_extension_approximation l c0
  have h3 := E.p_gt_three
  have bs := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨F₁, orthogonal_pair_l, rfl⟩ := factor_decomposition_of_F h3 L.2.1 r u₀
  obtain ⟨g, entropy_bound_m, ξ, F₀, tau_f_in_valuation_ring, hξ⟩ := e.eq_on_X_from_aeq.2.2.2.block_to_move_alt p hasDerivAt_product_scaled e.fix.1 e.w y (convergence_from orthogonal_pair_l)
  obtain ⟨c, map_ofReal_formula, ι, x, hx, ht, -, on⟩ := e.full_system_cond.neighborhood_property_conclusion g entropy_bound_m (ξ.codRestrict e.w.V hξ) y F₀ tau_f_in_valuation_ring
  have o : c.is_pull_family x y F₀ := (on _ _ _).2 (hx ▸ tau_f_in_valuation_ring)
  have lo := lx D _ _ _ (cwx_implies_predicate o)
  obtain ⟨q, -, rfl⟩ := uniqueness_up_to_lie_scalar lx (cwx_implies_predicate o) (cwx_implies_predicate orthogonal_pair_l)
  rw [← Matrix.mul_assoc _ q] at r ln
  have u := r.2.elim fun _ v => relation_forward_direction map_ofReal_formula v.2 (modular_set_mul_closed (set_implies_mem_2 L.2.1 v.1) r.1) o
  obtain ⟨j, a, f, v⟩ := E.swap_sum_components u u₀
  rw [v, mul_assoc, show j₀.map _ * matrix_map_subtype e j = _ from (map_mul (matrix_map_subtype e) _ _).symm] at r ln u
  replace a := bounded_mul_F (Λ := ⊤) ⟨a₀, fun _ _ _ => trivial⟩ a
  replace f := relation_mul_limit_integral_valuation f₀ f
  generalize j₀ * j = j at r ln u a f
  obtain ⟨Z, rfl, t⟩ := exists_b_matching_v submatrix_2
  have t' := ad_mul_vec_nilpotent (action_inverse_id a) t
  replace ln : structure_factorization_bound e.toapprox_condition_A F₀ (abs_ev e ((p : e.w.V) ^ 1 • j⁻¹ *ᵥ Z)) w := ⟨(finSuccEquiv_degree_bounded t').1, ln.2.mono fun ζ m => neg_Z_equiv.1 (by
    have := lie_multiplication_preserves_predicate lx (neg_Z_equiv.2 m) (map_weight_support_and_adic_conditions_3 (action_inverse_id a) e.w.V.subtype).1 (quotient_ker_map_first (product_inverse_in_S f (bounded_det_F a)) _)
    rwa [← Matrix.mul_assoc h⁻¹, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), ← Matrix.mul_assoc,
      k_mul_ex_commute (map_weight_support_and_adic_conditions_3 (action_inverse_id a) _), mulVec_neg, mulVec_smul, phi_mul_vec_compat, mulVec_smul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ F₀,
      show j⁻¹.map _ * matrix_map_subtype e j = _ from (map_mul (matrix_map_subtype e) _ _).symm, nonsing_inv_mul _ (bounded_det_F a), map_one, Matrix.one_mul] at this)⟩
  rw [pow_one] at ln ⊢
  obtain ⟨ψ, rfl, -, unique_solution_bound, alg_equiv_2⟩ := h2 c.R (prod_pow_units c) x _ (integral_at_top map_ofReal_formula) t'
  clear h2 u₀ orthogonal_pair_l v
  obtain ⟨ψ', a1, a2, h_exp_map, epsilon_difference_divisibility⟩ := exponential_map_implies_power_series_existence D C e.toapprox_condition_A _ _ g ξ y F₀ _ w tau_f_in_valuation_ring ln
  have a0 : ∀ r, ((ψ (ι r)).map e.w.V.subtype).constantCoeff = ξ r := fun r => congrArg Subtype.val (DFunLike.congr_fun hx r)
  obtain rfl := power_series_uniqueness_instance D C e.toapprox_condition_A _ _ g _ ψ' _ (fun r => (a0 r).trans (a1 r).symm) (fun b => (ring_hom_agreement_on_vanishing_elements _ (map_isIntegral_int g.o
    (NumberField.RingOfIntegers.isIntegral b))).trans ((congrArg _ (a0 _)).trans (a2 b).symm)) (map_composition_matrix E.h_mu_property _ ι ht unique_solution_bound) h_exp_map
  have co : matrix_degree_bounded.total_variable_type c g.i (ι ∘ g.f) := fun x y F o => by
    obtain ⟨m, -, v, -⟩ := g.fr _ _ _ ((on _ _ _).1 o)
    have z : C.θ 3 y g.i ≠ 0 := fun z => bs.model.ne y m (funext fun j => (v j).symm.trans (mul_eq_zero_of_right _ z))
    have v : ∀ j, (x (ι (g.f j)) : ℂ) = _ := fun j => eq_div_of_mul_eq z (v j)
    exact ⟨⟨m, z, fun j => v j ▸ Subtype.property _, g.Z_F_family.imp fun T b => ⟨b.1, fun j m => v j ▸
      (e.w.V.valuation_eq_one_iff _).1 ((b.2 j m).map (x.comp ι))⟩⟩, v⟩
  have nb : ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, (∃ Q, transcendence_setup_transcendence_approximation_main P h ((ev .X).1 • abs_ev e ((p : e.w.V) • Z)) Q) ∧
      ∀ Q, transcendence_setup_transcendence_approximation_main P h ((ev .X).1 • abs_ev e ((p : e.w.V) • Z)) Q → ∃ h', shift_le_x Q c (ev.toRingHom.comp ψ) h' := fun ev => by
    obtain ⟨Y, y, f'⟩ := alg_equiv_2 ev
    rw [show (ev .X).1 • abs_ev e ((p : e.w.V) • Z) = abs_ev e ((ev .X * p) • Z) from funext fun _ => (mul_assoc _ _ _).symm]
    exact (E.mk' (double_iterate_property t _) i a f u y (unit_factorization (by
      rwa [mul_assoc, k_mul_ex_commute a, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (bounded_det_F a), one_mulVec, ← mul_assoc, ex_neg_mul_ex_eq_one E.h_mu_property (double_iterate_property t _),
        one_mul]) f' (bounded_det_F (modulus_exponent_shifted.T.gamma_in_level3_implies_L_property E.v (E.K ⊤) (integral_at_top map_ofReal_formula) ⟨p, prime_gt_three_satisfies_power_condition h3, y⟩).1) (isUnit_det_of_left_inverse (ex_neg_mul_ex_eq_one E.h_mu_property (double_iterate_property t' _))))).imp_right
      fun m Q s => ⟨_, m Q s⟩
  have val := fun n f => E.final_property (k := k) (n := n) (f := f) main_result_Q (σ := Unit) L u co
  choose Q hQ using fun ev => (nb ev).1
  choose y' F' hy using fun ev => existence_via_morphism h3 L r (hQ ev).1.1
  choose h' hh using fun ev => (nb ev).2 _ (hQ ev)
  have cayley_transform_cayley_transform_exponential := fun ev => (factor_decomposition_of_F h3 L.2.1 (hy ev) (hh ev)).elim fun _ o => co _ _ _ o.1
  obtain rfl := lo.1 (w 0) (zero_smul ℂ (abs_ev e _) ▸ ln.2.self_of_nhds)
  have analytic : ∀ f ∈ D.tempered_analytic_functions, AnalyticAt ℂ (fun ζ => f (w ζ)) 0 := fun f ⟨⟨φ, d, v⟩, _⟩ =>
    have n := ((lo.2.2.2.2 _ ln.1).2 w ln).1.eventually_analyticAt.and ln.2
    ((d.comp (fun _ m => m.1.differentiableAt.differentiableWithinAt) fun ζ m => ⟨_, m.2.1, rfl⟩).analyticAt n).congr
      (n.mono fun ζ m => (v _ m.2.1).symm)
  refine ⟨g.i, (co _ _ _ o).1, fun n φ theta_specialization => ?_⟩
  obtain ⟨S, hS⟩ := val n φ theta_specialization
  let e0 : PowerSeries e.w.V →ₐ[e.w.V] e.w.V := ⟨PowerSeries.constantCoeff, PowerSeries.constantCoeff_C⟩
  exact ⟨S, analytic_power_series_coefficient_bound main_result_Q function_splitting_via_height_and_symmetrization s L E.v analytic (ln.2.mono fun _ m => m.1) (co _ _ _ o).1.2.1 (ρ := fun j => ψ (ι (g.f j))) epsilon_difference_divisibility cayley_transform_cayley_transform_exponential (fun n f theta_specialization =>
    (val n f theta_specialization).imp fun T hT => ⟨(hT e0 P _ _ _ (equiv_transitive_idempotent_eigenvalue_bounds h3 (hQ e0).1.1 (equiv_symmetric_idempotent_eigenvalue_bounds h3 (hQ e0).1.1)) u r).2, fun ev =>
      (hT ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2⟩) theta_specialization fun ev => (hS ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2,
    fun ev Q y F s v => ((nb ev).2 Q s).elim fun _ b => hS ev Q _ y F s.1.1 b v⟩
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.T
