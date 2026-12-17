import Proofs.fiber_degree_bound_chain_2
import Proofs.omega_element_zeta

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.teichmuller_frobenius_witt_identities

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

private theorem teichmuller_tor_smul_eq_id {n : filtration_pair Ω} {y : Ω.F} (h : n.good_matrix_predicate y) (D : ℕ) (t : (positive_valuation_set p)ˣ) : units_to_order_iso_sub (n.tor p D t) • y = y :=
  unit_action_trivial_on_full_stabilizer fun a => filtration_pair.stab_of_distinguished (h a) _

theorem teichmuller_map_compat {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length φ) (D : ℕ) (x : witt_vector_over_Zp p) (y : Ω.F) :
    transported_element h (units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D x) • y) = units_to_order_iso_sub (witt_unitary_product (fun z => (X.lift_additivity_formula z).map h) D x) • transported_element h y := by
  rw [map_field_element_smul_units]
  congr 2
  rw [witt_unitary_product, witt_unitary_product, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => witt_unitary_natural_in_hom X.lift_additivity_formula D h _ _)

private theorem teichmuller_neg_one_teichmuller_frobenius_witt_identities_2 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : positive_valuation_set p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : positive_valuation_set p) * WittVector.teichmuller p (-1 : positive_valuation_set p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : positive_valuation_set p) - 1) * (WittVector.teichmuller p (-1 : positive_valuation_set p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : witt_vector_over_Zp p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : positive_valuation_set p) = 0 := by linear_combination -c
    have exists_equiv_pair_condition : ((2 : ℕ) : positive_valuation_set p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (positive_valuation_set p) p] at exists_equiv_pair_condition
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 exists_equiv_pair_condition)
  · exact eq_neg_of_add_eq_zero_left h

theorem teichmuller_neg_teichmuller_frobenius_witt_identities (hp : p ≠ 2) (t : positive_valuation_set p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, teichmuller_neg_one_teichmuller_frobenius_witt_identities_2 hp, neg_one_mul]

theorem frobenius_power_stabilizes (D k : ℕ) (t : positive_valuation_set p) : inverse_iterate_frobenius (D + k) t ^ p ^ k = inverse_iterate_frobenius D t := by
  apply (iterateFrobeniusEquiv (positive_valuation_set p) p D).injective
  rw [inverse_iterate_frobenius, inverse_iterate_frobenius, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply, iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem frobenius_power_D_eq_self (D : ℕ) (t : positive_valuation_set p) : inverse_iterate_frobenius D t ^ p ^ D = t := by
  rw [inverse_iterate_frobenius, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem teichmuller_frobenius_decomposition (D : ℕ) (t : positive_valuation_set p) :
    witt_unitary_product X.lift_additivity_formula D (WittVector.teichmuller p (inverse_iterate_frobenius (D + m) t)) = witt_unitary_conjugation X.lift_additivity_formula D 1 (inverse_iterate_frobenius D t) := by
  rw [witt_unitary_product, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel, Nat.sub_zero,
      frobenius_power_stabilizes]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), witt_unitary_at_zero_is_one]

theorem teichmuller_pair_zeta_identity (D : ℕ) (τ : positive_valuation_set p) :
    X.nat_poly_bound_growth_bound_predicates D [((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -τ)] =
      units_to_order_iso_sub (witt_unitary_conjugation X.lift_additivity_formula D 1 τ) • X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0)) := by
  rw [equivariant_zeta_structure.tor_factorization_identity, one_mul, equivariant_zeta_structure.nat_poly_bound_growth_bound_predicates, equivariant_zeta_structure.eqv_scaling]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem tor_unit_zeta_identity (D : ℕ) (t : (positive_valuation_set p)ˣ) :
    X.nat_poly_bound_growth_bound_predicates D [(single_finsupp_probabilistic_independence_bounds 1, (t : positive_valuation_set p))] = units_to_order_iso_sub ((X.coordinate_cell 0).tor p D t)⁻¹ • X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1)) := by
  have hk : (X.coordinate_cell 0).good_matrix_predicate (X.coordinate_cell 0).up := (X.single_index_up_down_compatible _ _).1
  rw [equivariant_zeta_structure.nat_poly_bound_growth_bound_predicates, equivariant_zeta_structure.eqv_scaling]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [equivariant_zeta_structure.indicator_nnreal_module_map_teichmuller, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.coordinate_cell_up_is_zeta, teichmuller_tor_smul_eq_id hk, X.coordinate_cell_up_is_zeta, X.zeta_mul_action _ (.inl (Submodule.fg_span_singleton _)), equivariant_torus_zeta_congruence, elementary_row_equiv_apply]
  congr 3
  simp

private theorem zmod_sub_lift_divisibility {k : ℕ} {x y z : ZMod (p ^ k)} (h : x - y - z = 0) :
    (p : witt_vector_over_Zp p) ^ k ∣ (x.val : witt_vector_over_Zp p) - y.val - z.val := by
  have hz : (((x.val : ℤ) - y.val - z.val : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    simpa only [ZMod.natCast_val, ZMod.cast_id', id] using h
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).1 hz
  refine ⟨(c : witt_vector_over_Zp p), ?_⟩
  have e := congrArg (Int.cast : ℤ → witt_vector_over_Zp p) hc
  push_cast at e
  exact e

theorem teichmuller_pair_equality (hp : p ≠ 2) (t : positive_valuation_set p) :
    (witt_vector_word_sum [((2⁻¹ : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m), t), (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -t)]).SubmoduleRelation
      (m + 1) (witt_vector_word_sum [((single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have distance_bound_for_approximants_probabilistic_independence_bounds : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 distance_bound_for_approximants_probabilistic_independence_bounds).isUnit
  intro l
  simp only [witt_vector_word_sum, witt_vector_of_poly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
    teichmuller_neg_teichmuller_frobenius_witt_identities hp, neg_mul]
  have d := zmod_sub_lift_divisibility (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1) : localization_at_prime_derivation_existence_localization p m) l) (z := (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem disjoint_support_inf_bot {u v : localization_at_prime_derivation_existence_localization p m} {i : ℕ} (hu : u i = 1) (boolean_component_weight : v i = 0) : closure_transfer_across_spans u ⊓ closure_transfer_across_spans v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, boolean_component_weight, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]

private theorem zeta_join_disjoint {u v : localization_at_prime_derivation_existence_localization p m} {i : ℕ} (hu : u i = 1) (boolean_component_weight : v i = 0) :
    X.ζ (closure_transfer_across_spans u ⊔ closure_transfer_across_spans v) = X.ζ (closure_transfer_across_spans u) ⊞₂ X.ζ (closure_transfer_across_spans v) := by
  rw [X.f_prime_additive.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    disjoint_support_inf_bot hu boolean_component_weight, X.f_prime_additive.bot, op_zero_right]

theorem embedding_point_distance_eq_dist {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    teichmuller_bernstein_twists.epsilon_lift X a b s = X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a + s • single_finsupp_probabilistic_independence_bounds b)) ⊞₂ X.ζ (closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds b)) := by
  rw [teichmuller_bernstein_twists.epsilon_lift, real_to_complex, pow_zero, one_smul, zero_add, pow_one, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact zeta_join_disjoint X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem cross_ratio_infinity_decomposition {a b : ℕ} (h : a ≠ b) : teichmuller_bernstein_twists.unit_factor_of_two X a b ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) =
    teichmuller_bernstein_twists.epsilon_lift X a b 0 ⊞₂ (teichmuller_bernstein_twists.matrix_to_pair_linear_map X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_swap_pair (p := p) (m := m) h
  have fib := X.f_prime_additive.zeta_flatness g 0
  rw [teichmuller_bernstein_twists.eq_at_zero_one h₀ h₁, teichmuller_bernstein_twists.eq_at_zero_one h₀ h₁, h₀, h₁, ZMod.val_zero, Nat.cast_zero, op_commutativity,
    ← teichmuller_bernstein_twists.up_equals_zeta_span X h] at fib
  have zero : proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : positive_valuation_set p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (positive_valuation_set p)))
  rwa [zero] at fib

theorem cross_ratio_0_1_explicit : teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) =
    X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0)) ⊞₂ X.ζ (closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1)) := by
  have e := (teichmuller_bernstein_twists.matrix_to_pair_linear_map X 0 1).weight_inverse_exists.of_stab (teichmuller_bernstein_twists.omega_element_eval_at_one_point X zero_ne_one _)
    (teichmuller_bernstein_twists.omega_element_evaluates_at_zeta_s X zero_ne_one 0) ((teichmuller_bernstein_twists.decomposition_teichmuller_bernstein_twists_3 X zero_ne_one _).symm.trans (cross_ratio_infinity_decomposition X zero_ne_one))
  rw [e, embedding_point_distance_eq_dist X zero_ne_one, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem witt_vector_swap_01_01 : (real_to_complex 0 0 1 1 : theta_function_properties_trace_identities_and_valuation_bounds p m) = real_to_complex 0 1 0 1 := by
  have key : ∀ a b : ℕ, (real_to_complex 0 a b 1 : theta_function_properties_trace_identities_and_valuation_bounds p m) ≤ real_to_complex 0 b a 1 := fun a b => by
    simp only [real_to_complex, pow_zero, one_smul, zero_add, pow_one]
    have e : (single_finsupp_probabilistic_independence_bounds a + single_finsupp_probabilistic_independence_bounds b : localization_at_prime_derivation_existence_localization p m) = single_finsupp_probabilistic_independence_bounds b + single_finsupp_probabilistic_independence_bounds a := add_comm _ _
    have hm : (p • single_finsupp_probabilistic_independence_bounds b : localization_at_prime_derivation_existence_localization p m) = p • (single_finsupp_probabilistic_independence_bounds b + single_finsupp_probabilistic_independence_bounds a) + -(p • single_finsupp_probabilistic_independence_bounds a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)

private theorem frobenius_swap_01_10 : teichmuller_bernstein_twists.epsilon_lift X 0 1 1 = teichmuller_bernstein_twists.epsilon_lift X 1 0 1 := by
  rw [teichmuller_bernstein_twists.epsilon_lift, teichmuller_bernstein_twists.epsilon_lift, witt_vector_swap_01_01]

private theorem frobenius_infinity_swap : teichmuller_bernstein_twists.unit_factor_of_two X 0 1 ∞ = teichmuller_bernstein_twists.unit_factor_of_two X 1 0 ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) := by
  classical
  let γ : GL (Fin 2) (positive_valuation_set p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) = (1 : positive_valuation_set p) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (positive_valuation_set p)) = (0 : positive_valuation_set p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (three_point_finset p).image (γ • ·) = three_point_finset p := by
    simp only [three_point_finset, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [teichmuller_bernstein_twists.unit_factor_of_two, teichmuller_bernstein_twists.unit_factor_of_two, teichmuller_bernstein_twists.dimension_decomposition_step, teichmuller_bernstein_twists.dimension_decomposition_step,
    ← sum_gl_invariant p _ (one_point_case_split_module_map_teichmuller _ _ _) ∞ γ, nodes, e]
  refine sum_congr_probabilistic_independence_bounds p _ _ _ _ (teichmuller_bernstein_twists.onepoint_forall_iff.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, teichmuller_bernstein_twists.interpolation_at_infinity_is_c, teichmuller_bernstein_twists.interpolation_at_zero_is_a]
  · rw [inv_smul_eq_iff.2 e₁.symm, teichmuller_bernstein_twists.interpolation_at_one_is_b, teichmuller_bernstein_twists.interpolation_at_one_is_b, frobenius_swap_01_10]
  · rw [inv_smul_eq_iff.2 e₀.symm, teichmuller_bernstein_twists.interpolation_at_zero_is_a, teichmuller_bernstein_twists.interpolation_at_infinity_is_c]

theorem teichmuller_frobenius_infinity_decomposition : teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ X.ζ (closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0)) := by
  have boolean_component_weight : teichmuller_bernstein_twists.matrix_to_pair_linear_map X 1 0 = teichmuller_bernstein_twists.matrix_to_pair_linear_map X 0 1 := by
    simp only [teichmuller_bernstein_twists.matrix_to_pair_linear_map, teichmuller_bernstein_twists.a1_2, add_comm]
  have keep := teichmuller_bernstein_twists.omega_element_evaluates_at_zeta_s X one_ne_zero 0
  have swap_flag := cross_ratio_infinity_decomposition X one_ne_zero
  rw [boolean_component_weight] at keep swap_flag
  have e := (teichmuller_bernstein_twists.matrix_to_pair_linear_map X 0 1).weight_inverse_exists.of_stab (teichmuller_bernstein_twists.omega_element_eval_at_one_point X zero_ne_one _) keep
    ((teichmuller_bernstein_twists.decomposition_teichmuller_bernstein_twists_3 X zero_ne_one _).symm.trans ((frobenius_infinity_swap X).trans swap_flag))
  rw [e, embedding_point_distance_eq_dist X one_ne_zero, zero_smul, add_zero]

private theorem tord_scalar_inverse_trivial_action {n : filtration_pair Ω} {y : Ω.F} (h : n.good_matrix_predicate y) (D : ℕ) (t : (positive_valuation_set p)ˣ) :
    units_to_order_iso_sub (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, teichmuller_tor_smul_eq_id h]

theorem teichmuller_lift_frobenius_identity (hp : p ≠ 2) (hX : witt_vector_word_convergence X) (t : (positive_valuation_set p)ˣ) :
    cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D (WittVector.teichmuller p (inverse_iterate_frobenius (D + m) (t : positive_valuation_set p)))) •
        X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0)) ⊞₂ X.ζ (closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1))) (teichmuller_bernstein_twists.digit_as_fin X 0 1 (t : positive_valuation_set p)) := by
  have h_orthogonal_7 : (X.coordinate_cell 0).good_matrix_predicate (X.ζ (closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1))) := by
    rw [← X.element_from_vector_zero_eq_coordinate_cell_zero]
    exact X.v_function_eval_at_zeta 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hyp_one_iff_vanishes.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m), (t : positive_valuation_set p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -(t : positive_valuation_set p))] [((single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m), (t : positive_valuation_set p))] (by simp) (by simp)
    (teichmuller_pair_equality hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have Z_satisfies_relation := torque_bound_general_torsion (teichmuller_bernstein_twists.up_singleton_zero X 0) (teichmuller_bernstein_twists.at_one_teichmuller_bernstein_twists_3 X zero_ne_one) D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)
  have e : ((inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t : (positive_valuation_set p)ˣ) : positive_valuation_set p) = inverse_iterate_frobenius D t := rfl
  have hR : units_to_order_iso_sub ((X.coordinate_cell 0).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t))⁻¹ • teichmuller_bernstein_twists.epsilon_lift X 0 1 1 =
      X.nat_poly_bound_growth_bound_predicates D [((single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m), ((inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t : (positive_valuation_set p)ˣ) : positive_valuation_set p))] ⊞₂ X.ζ (closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1)) := by
    rw [embedding_point_distance_eq_dist X zero_ne_one, one_smul, val_preserving_equiv_subgroup.box_equivariant, tord_scalar_inverse_trivial_action h_orthogonal_7, tor_unit_zeta_identity]
  rw [e, frobenius_power_D_eq_self, hR] at Z_satisfies_relation
  have hw : X.nat_poly_bound_growth_bound_predicates D (witt_vector_word_truncate D [((2⁻¹ : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m), (t : positive_valuation_set p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -(t : positive_valuation_set p))]) =
      units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D (WittVector.teichmuller p (inverse_iterate_frobenius (D + m) (t : positive_valuation_set p)))) • X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0)) := by
    rw [teichmuller_frobenius_decomposition, ← teichmuller_pair_zeta_identity]
    simp [witt_vector_word_truncate, inverse_iterate_frobenius]
  rw [hw] at hD
  have key := (hD.box (witt_congruence_pair.identity_2 (X.ζ (closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1))) le_rfl)).trans Z_satisfies_relation.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.teichmuller_frobenius_witt_identities
