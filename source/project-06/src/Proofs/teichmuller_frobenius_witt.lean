import Proofs.fiber_degree_bound_chain_2
import Proofs.omega_zeta_twist

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.teichmuller_frobenius_witt_identities

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

private theorem teichmuller_tor_smul_eq_id {n : filtration_pair Ω} {y : Ω.F} (h : n.good_matrix_predicate y) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : units_to_order_iso (n.tor p D t) • y = y :=
  smul_eq_self_of_stab_all_steps fun a => filtration_pair.stab_lift (h a) _

theorem teichmuller_map_compat {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length φ) (D : ℕ) (x : witt_vector_over_Zp p) (y : Ω.F) :
    map_field_element h (units_to_order_iso (witt_vector_unit X.half_module D x) • y) = units_to_order_iso (witt_vector_unit (fun z => (X.half_module z).map h) D x) • map_field_element h y := by
  rw [map_field_element_smul_units]
  congr 2
  rw [witt_vector_unit, witt_vector_unit, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => units_map_witt_poly_commutes_hom X.half_module D h _ _)

private theorem teichmuller_neg_one_teichmuller_frobenius_witt_identities_2 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) - 1) * (WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : witt_vector_over_Zp p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 0 := by linear_combination -c
    have exists_equiv_pair_condition : ((2 : ℕ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] at exists_equiv_pair_condition
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 exists_equiv_pair_condition)
  · exact eq_neg_of_add_eq_zero_left h

theorem teichmuller_neg_teichmuller_frobenius_witt_identities (hp : p ≠ 2) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, teichmuller_neg_one_teichmuller_frobenius_witt_identities_2 hp, neg_one_mul]

theorem frobenius_power_stabilizes (D k : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : inverse_iterate_frobenius (D + k) t ^ p ^ k = inverse_iterate_frobenius D t := by
  apply (iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p D).injective
  rw [inverse_iterate_frobenius, inverse_iterate_frobenius, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply, iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem frobenius_power_D_eq_self (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : inverse_iterate_frobenius D t ^ p ^ D = t := by
  rw [inverse_iterate_frobenius, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem teichmuller_frobenius_decomposition (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    witt_vector_unit X.half_module D (WittVector.teichmuller p (inverse_iterate_frobenius (D + m) t)) = conjugated_toral_element X.half_module D 1 (inverse_iterate_frobenius D t) := by
  rw [witt_vector_unit, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel, Nat.sub_zero,
      frobenius_power_stabilizes]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), conjugated_toral_at_zero]

theorem teichmuller_pair_zeta_identity (D : ℕ) (τ : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    X.power_2 D [((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -τ)] =
      units_to_order_iso (conjugated_toral_element X.half_module D 1 τ) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) := by
  rw [equivariant_zeta_structure.torus_decomposition, one_mul, equivariant_zeta_structure.power_2, equivariant_zeta_structure.prod_X_over_list]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem tor_unit_zeta_identity (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    X.power_2 D [(single_finsupp_probabilistic_independence_bounds 1, (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))] = units_to_order_iso ((X.coordinate_cell 0).tor p D t)⁻¹ • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1)) := by
  have hk : (X.coordinate_cell 0).good_matrix_predicate (X.coordinate_cell 0).up := (X.single_index_up_down_compatible _ _).1
  rw [equivariant_zeta_structure.power_2, equivariant_zeta_structure.prod_X_over_list]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [equivariant_zeta_structure.indicator_nnreal_module_map_teichmuller, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.coordinate_cell_up_is_zeta, teichmuller_tor_smul_eq_id hk, X.coordinate_cell_up_is_zeta, X.action_on_zeta_equiv _ (.inl (Submodule.fg_span_singleton _)), equiv_map_commute, elementary_row_equiv_apply]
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

theorem teichmuller_pair_equality (hp : p ≠ 2) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    (witt_vector_word_sum [((2⁻¹ : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), t), (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -t)]).sub_module_monotone_structure
      (m + 1) (witt_vector_word_sum [((single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have frobenius_composition : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 frobenius_composition).isUnit
  intro l
  simp only [witt_vector_word_sum, witt_vector_of_poly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
    teichmuller_neg_teichmuller_frobenius_witt_identities hp, neg_mul]
  have d := zmod_sub_lift_divisibility (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1) : finsupp_zmod_p_pow p m) l) (z := (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem disjoint_support_inf_bot {u v : finsupp_zmod_p_pow p m} {i : ℕ} (hu : u i = 1) (boolean_component_weight : v i = 0) : to_subspace_family u ⊓ to_subspace_family v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, boolean_component_weight, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]

private theorem zeta_of_disjoint_join {u v : finsupp_zmod_p_pow p m} {i : ℕ} (hu : u i = 1) (boolean_component_weight : v i = 0) :
    X.ζ (to_subspace_family u ⊔ to_subspace_family v) = X.ζ (to_subspace_family u) ⊞₂ X.ζ (to_subspace_family v) := by
  rw [X.f_is_additive.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    disjoint_support_inf_bot hu boolean_component_weight, X.f_is_additive.bot, infop_zero_right]

theorem jacket_transition_equality {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    teichmuller_bernstein_twists.local_height X a b s = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds a + s • single_finsupp_probabilistic_independence_bounds b)) ⊞₂ X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds b)) := by
  rw [teichmuller_bernstein_twists.local_height, lattice_elem_from_scalars, pow_zero, one_smul, zero_add, pow_one, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact zeta_of_disjoint_join X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem cross_ratio_infinity_decomposition {a b : ℕ} (h : a ≠ b) : teichmuller_bernstein_twists.twist_map_second_argument X a b ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
    teichmuller_bernstein_twists.local_height X a b 0 ⊞₂ (teichmuller_bernstein_twists.omega_element_up_component X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := swap_exists_automorphism (p := p) (m := m) h
  have fib := X.f_is_additive.zeta_flatness g 0
  rw [teichmuller_bernstein_twists.eval_eq_zero h₀ h₁, teichmuller_bernstein_twists.eval_eq_zero h₀ h₁, h₀, h₁, ZMod.val_zero, Nat.cast_zero, add2_comm,
    ← teichmuller_bernstein_twists.omega_up_equals_zeta_span X h] at fib
  have zero : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
  rwa [zero] at fib

theorem cross_ratio_0_1_explicit : teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
    X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) ⊞₂ X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1)) := by
  have e := (teichmuller_bernstein_twists.omega_element_up_component X 0 1).H_dominates_image.relation_descend (teichmuller_bernstein_twists.omega_element_evaluates_at_one_point X zero_ne_one _)
    (teichmuller_bernstein_twists.omega_element_evaluates_at_zeta_s X zero_ne_one 0) ((teichmuller_bernstein_twists.decomposition_teichmuller_bernstein_twists_2 X zero_ne_one _).symm.trans (cross_ratio_infinity_decomposition X zero_ne_one))
  rw [e, jacket_transition_equality X zero_ne_one, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem witt_vector_swap_01_01 : (lattice_elem_from_scalars 0 0 1 1 : cost_structure p m) = lattice_elem_from_scalars 0 1 0 1 := by
  have key : ∀ a b : ℕ, (lattice_elem_from_scalars 0 a b 1 : cost_structure p m) ≤ lattice_elem_from_scalars 0 b a 1 := fun a b => by
    simp only [lattice_elem_from_scalars, pow_zero, one_smul, zero_add, pow_one]
    have e : (single_finsupp_probabilistic_independence_bounds a + single_finsupp_probabilistic_independence_bounds b : finsupp_zmod_p_pow p m) = single_finsupp_probabilistic_independence_bounds b + single_finsupp_probabilistic_independence_bounds a := add_comm _ _
    have hm : (p • single_finsupp_probabilistic_independence_bounds b : finsupp_zmod_p_pow p m) = p • (single_finsupp_probabilistic_independence_bounds b + single_finsupp_probabilistic_independence_bounds a) + -(p • single_finsupp_probabilistic_independence_bounds a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)

private theorem swap_pair_symmetry : teichmuller_bernstein_twists.local_height X 0 1 1 = teichmuller_bernstein_twists.local_height X 1 0 1 := by
  rw [teichmuller_bernstein_twists.local_height, teichmuller_bernstein_twists.local_height, witt_vector_swap_01_01]

private theorem frobenius_infinity_swap : teichmuller_bernstein_twists.twist_map_second_argument X 0 1 ∞ = teichmuller_bernstein_twists.twist_map_second_argument X 1 0 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  classical
  let γ : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (three_point_finset p).image (γ • ·) = three_point_finset p := by
    simp only [three_point_finset, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [teichmuller_bernstein_twists.twist_map_second_argument, teichmuller_bernstein_twists.twist_map_second_argument, teichmuller_bernstein_twists.one_point_to_matrix_teichmuller_bernstein_twists, teichmuller_bernstein_twists.one_point_to_matrix_teichmuller_bernstein_twists,
    ← agg_gl_invariant p _ (one_point_case_split_module_map_teichmuller _ _ _) ∞ γ, nodes, e]
  refine congr_valuation_probabilistic_independence_bounds p _ _ _ _ (teichmuller_bernstein_twists.one_point_forall_iff.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, teichmuller_bernstein_twists.ternary_at_infinity, teichmuller_bernstein_twists.ternary_at_zero]
  · rw [inv_smul_eq_iff.2 e₁.symm, teichmuller_bernstein_twists.ternary_at_one, teichmuller_bernstein_twists.ternary_at_one, swap_pair_symmetry]
  · rw [inv_smul_eq_iff.2 e₀.symm, teichmuller_bernstein_twists.ternary_at_zero, teichmuller_bernstein_twists.ternary_at_infinity]

theorem teichmuller_frobenius_infinity_decomposition : teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0)) := by
  have boolean_component_weight : teichmuller_bernstein_twists.omega_element_up_component X 1 0 = teichmuller_bernstein_twists.omega_element_up_component X 0 1 := by
    simp only [teichmuller_bernstein_twists.omega_element_up_component, teichmuller_bernstein_twists.a1_2, add_comm]
  have keep := teichmuller_bernstein_twists.omega_element_evaluates_at_zeta_s X one_ne_zero 0
  have swap_flag := cross_ratio_infinity_decomposition X one_ne_zero
  rw [boolean_component_weight] at keep swap_flag
  have e := (teichmuller_bernstein_twists.omega_element_up_component X 0 1).H_dominates_image.relation_descend (teichmuller_bernstein_twists.omega_element_evaluates_at_one_point X zero_ne_one _) keep
    ((teichmuller_bernstein_twists.decomposition_teichmuller_bernstein_twists_2 X zero_ne_one _).symm.trans ((frobenius_infinity_swap X).trans swap_flag))
  rw [e, jacket_transition_equality X one_ne_zero, zero_smul, add_zero]

private theorem tord_scalar_inverse_trivial_action {n : filtration_pair Ω} {y : Ω.F} (h : n.good_matrix_predicate y) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    units_to_order_iso (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, teichmuller_tor_smul_eq_id h]

theorem teichmuller_lift_frobenius_identity (hp : p ≠ 2) (hX : witt_vector_word_convergence X) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    cauchy_seq_witt_vector p (fun D => units_to_order_iso (witt_vector_unit X.half_module D (WittVector.teichmuller p (inverse_iterate_frobenius (D + m) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))) •
        X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) ⊞₂ X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1))) (teichmuller_bernstein_twists.digit_as_fin X 0 1 (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  have h_orthogonal_5 : (X.coordinate_cell 0).good_matrix_predicate (X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1))) := by
    rw [← X.zero_eq_single_index_zero]
    exact X.compatible_with_zeta 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hyperbolic_fixed_point.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -(t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))] [((single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))] (by simp) (by simp)
    (teichmuller_pair_equality hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have of_target := valuation_approximation_general_torsion (teichmuller_bernstein_twists.up_vanishes_on_singleton_set X 0) (teichmuller_bernstein_twists.at_one_equals X zero_ne_one) D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)
  have e : ((inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = inverse_iterate_frobenius D t := rfl
  have hR : units_to_order_iso ((X.coordinate_cell 0).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t))⁻¹ • teichmuller_bernstein_twists.local_height X 0 1 1 =
      X.power_2 D [((single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), ((inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))] ⊞₂ X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1)) := by
    rw [jacket_transition_equality X zero_ne_one, one_smul, val_preserving_equiv_subgroup.smul_sup_2, tord_scalar_inverse_trivial_action h_orthogonal_5, tor_unit_zeta_identity]
  rw [e, frobenius_power_D_eq_self, hR] at of_target
  have hw : X.power_2 D (witt_vector_word_truncate D [((2⁻¹ : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -(t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))]) =
      units_to_order_iso (witt_vector_unit X.half_module D (WittVector.teichmuller p (inverse_iterate_frobenius (D + m) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) := by
    rw [teichmuller_frobenius_decomposition, ← teichmuller_pair_zeta_identity]
    simp [witt_vector_word_truncate, inverse_iterate_frobenius]
  rw [hw] at hD
  have key := (hD.box (witt_congruence_pair.Le_refl (X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1))) le_rfl)).trans of_target.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.teichmuller_frobenius_witt_identities
