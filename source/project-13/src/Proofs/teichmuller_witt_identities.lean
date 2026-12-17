import Proofs.fiber_degree_base_case
import Proofs.omega_zeta_twist

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.teichmuller_frobenius_witt_identities

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

private theorem teichmuller_tor_scalar_identity {n : filtration_pair Ω} {y : Ω.F} (h : n.good_matrix_predicate y) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    units_to_order_iso (n.tor p D t) • y = y :=
  smul_eq_self_of_stab_all_steps fun a => filtration_pair.stab_lift (h a) _

theorem teichmuller_map_commutes_scalar {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length φ) (D : ℕ)
    (x : witt_vector_over_Zp p) (y : Ω.F) :
    map_field_element h (units_to_order_iso (witt_vector_unit X.half_module D x) • y) =
        units_to_order_iso (witt_vector_unit (fun z => (X.half_module z).map h) D x) • map_field_element h y := by
  rw [map_field_element_smul_units]
  congr 2
  rw [witt_vector_unit, witt_vector_unit, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => units_map_witt_poly_commutes_hom X.half_module D h _ _)

private theorem teichmuller_neg_one_teichmuller_frobenius_witt_identities_3 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) - 1) *
      (WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) + 1) = 0 := by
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
  rw [← neg_one_mul, map_mul, teichmuller_neg_one_teichmuller_frobenius_witt_identities_3 hp, neg_one_mul]

theorem teichmuller_frobenius_power (D k : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : inverse_iterate_frobenius (D + k) t ^ p ^ k = inverse_iterate_frobenius D t := by
  apply (iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p D).injective
  rw [inverse_iterate_frobenius, inverse_iterate_frobenius, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply,
      iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem frobenius_power_D_eq_self (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : inverse_iterate_frobenius D t ^ p ^ D = t := by
  rw [inverse_iterate_frobenius, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem teichmuller_frobenius_identity_teichmuller_frobenius_witt_identities (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    witt_vector_unit X.half_module D (WittVector.teichmuller p (inverse_iterate_frobenius (D + m) t)) =
                     conjugated_toral_element X.half_module D 1 (inverse_iterate_frobenius D t) := by
  rw [witt_vector_unit, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel,
        Nat.sub_zero,
      teichmuller_frobenius_power]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), conjugated_toral_at_zero]

theorem teichmuller_pair_zeta_identity (D : ℕ) (τ : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    X.power_2 D [((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -τ)] =
      units_to_order_iso (conjugated_toral_element X.half_module D 1 τ) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) := by
  rw [equivariant_zeta_structure.torus_decomposition, one_mul, equivariant_zeta_structure.power_2, equivariant_zeta_structure.prod_X_over_list]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem zeta_element_from_witt_vector (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    X.power_2 D [(single_finsupp_probabilistic_independence_bounds 1, (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))] = units_to_order_iso ((X.coordinate_cell 0).tor p D t)⁻¹ • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1)) := by
  have hk : (X.coordinate_cell 0).good_matrix_predicate (X.coordinate_cell 0).up := (X.single_index_up_down_compatible _ _).1
  rw [equivariant_zeta_structure.power_2, equivariant_zeta_structure.prod_X_over_list]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [equivariant_zeta_structure.indicator_nnreal_module_map_teichmuller, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.coordinate_cell_up_is_zeta, teichmuller_tor_scalar_identity hk, X.coordinate_cell_up_is_zeta, X.action_on_zeta_equiv _ (.inl (Submodule.fg_span_singleton _)), equiv_map_commute,
      elementary_row_equiv_apply]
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

theorem teichmuller_pair_equivalence (hp : p ≠ 2) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    (witt_vector_word_sum [((2⁻¹ : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), t),
        (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -t)]).sub_module_monotone_structure
      (m + 1) (witt_vector_word_sum [((single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have frobenius_composition : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 frobenius_composition).isUnit
  intro l
  simp only [witt_vector_word_sum, witt_vector_of_poly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul,
    teichmuller_neg_teichmuller_frobenius_witt_identities hp, neg_mul]
  have d := zmod_sub_lift_divisibility (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1) : finsupp_zmod_p_pow p m) l) (z := (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem disjoint_support_witt_vectors {u v : finsupp_zmod_p_pow p m} {i : ℕ} (hu : u i = 1) (boolean_component_weight : v i = 0) :
    to_subspace_family u ⊓ to_subspace_family v = ⊥ := by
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
    disjoint_support_witt_vectors hu boolean_component_weight, X.f_is_additive.bot, infop_zero_right]

theorem morphism_a_b_formula {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    teichmuller_bernstein_twists.submodule_e X a b s = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds a + s • single_finsupp_probabilistic_independence_bounds b)) ⊞₂ X.ζ
        (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds b)) := by
  rw [teichmuller_bernstein_twists.submodule_e, lattice_elem_from_scalars, pow_zero, one_smul, zero_add, pow_one,
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact zeta_of_disjoint_join X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem morphism_zero_infinity_decomposition {a b : ℕ} (h : a ≠ b) :
    teichmuller_bernstein_twists.twist_map_second_argument X a b ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
    teichmuller_bernstein_twists.submodule_e X a b 0 ⊞₂ (teichmuller_bernstein_twists.omega_element_up_component X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := swap_exists_automorphism (p := p) (m := m) h
  have fib := X.f_is_additive.zeta_flatness g 0
  rw [teichmuller_bernstein_twists.eval_eq_zero h₀ h₁, teichmuller_bernstein_twists.eval_eq_zero h₀ h₁, h₀, h₁, ZMod.val_zero,
      Nat.cast_zero, add2_comm,
    ← teichmuller_bernstein_twists.omega_up_equals_zeta_span X h] at fib
  have zero : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
  rwa [zero] at fib

theorem morphism_0_1_zero_explicit : teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
    X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) ⊞₂ X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1)) := by
  have e := (teichmuller_bernstein_twists.omega_element_up_component X 0 1).H_dominates_image.relation_descend (teichmuller_bernstein_twists.omega_element_evaluates_at_one_point X zero_ne_one _)
    (teichmuller_bernstein_twists.omega_element_evaluates_at_zeta_s X zero_ne_one 0)
        ((teichmuller_bernstein_twists.decomposition_teichmuller_bernstein_twists_2 X zero_ne_one _).symm.trans (morphism_zero_infinity_decomposition X zero_ne_one))
  rw [e, morphism_a_b_formula X zero_ne_one, zero_smul, add_zero]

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

private theorem swap_pair_symmetry : teichmuller_bernstein_twists.submodule_e X 0 1 1 = teichmuller_bernstein_twists.submodule_e X 1 0 1 := by
  rw [teichmuller_bernstein_twists.submodule_e, teichmuller_bernstein_twists.submodule_e, witt_vector_swap_01_01]

private theorem morphism_0_1_infinity_symmetry : teichmuller_bernstein_twists.twist_map_second_argument X 0 1 ∞ =
    teichmuller_bernstein_twists.twist_map_second_argument X 1 0 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  classical
  let γ : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
    simp [γ, OnePoint.smul_some_eq_ite]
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

theorem morphism_0_1_infinity_explicit : teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ =
    X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0)) := by
  have boolean_component_weight : teichmuller_bernstein_twists.omega_element_up_component X 1 0 = teichmuller_bernstein_twists.omega_element_up_component X 0 1 := by
    simp only [teichmuller_bernstein_twists.omega_element_up_component, teichmuller_bernstein_twists.a1_2, add_comm]
  have keep := teichmuller_bernstein_twists.omega_element_evaluates_at_zeta_s X one_ne_zero 0
  have swap_flag := morphism_zero_infinity_decomposition X one_ne_zero
  rw [boolean_component_weight] at keep swap_flag
  have e := (teichmuller_bernstein_twists.omega_element_up_component X 0 1).H_dominates_image.relation_descend (teichmuller_bernstein_twists.omega_element_evaluates_at_one_point X zero_ne_one _) keep
    ((teichmuller_bernstein_twists.decomposition_teichmuller_bernstein_twists_2 X zero_ne_one _).symm.trans ((morphism_0_1_infinity_symmetry X).trans swap_flag))
  rw [e, morphism_a_b_formula X one_ne_zero, zero_smul, add_zero]

private theorem tord_scalar_inverse_trivial_action {n : filtration_pair Ω} {y : Ω.F} (h : n.good_matrix_predicate y) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    units_to_order_iso (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, teichmuller_tor_scalar_identity h]

theorem sum_over_units_teichmuller_bound (hp : p ≠ 2) (hX : asymptotic_equidistribution_prop X) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    cauchy_seq_witt_vector p (fun D => units_to_order_iso (witt_vector_unit X.half_module D
        (WittVector.teichmuller p (inverse_iterate_frobenius (D + m) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))) •
        X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) ⊞₂ X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1)))
            (teichmuller_bernstein_twists.digit_as_fin X 0 1 (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  have h_orthogonal_4 : (X.coordinate_cell 0).good_matrix_predicate (X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1))) := by
    rw [← X.zero_eq_single_index_zero]
    exact X.compatible_with_zeta 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hyperbolic_fixed_point.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -(t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))] [((single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))] (by simp)
        (by simp)
    (teichmuller_pair_equivalence hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have of_target := valuation_approximation_general_torsion (teichmuller_bernstein_twists.up_vanishes_on_singleton_set X 0) (teichmuller_bernstein_twists.at_one_equals X zero_ne_one) D
      (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)
  have e : ((inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = inverse_iterate_frobenius D t := rfl
  have hR : units_to_order_iso ((X.coordinate_cell 0).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t))⁻¹ • teichmuller_bernstein_twists.submodule_e X 0 1 1 =
      X.power_2 D [((single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), ((inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))] ⊞₂ X.ζ
          (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1)) := by
    rw [morphism_a_b_formula X zero_ne_one, one_smul, val_preserving_equiv_subgroup.smul_sup_2, tord_scalar_inverse_trivial_action h_orthogonal_4, zeta_element_from_witt_vector]
  rw [e, frobenius_power_D_eq_self, hR] at of_target
  have hw : X.power_2 D (map_second_component_frobenius D [((2⁻¹ : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m), (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), -(t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))]) =
      units_to_order_iso (witt_vector_unit X.half_module D (WittVector.teichmuller p (inverse_iterate_frobenius (D + m) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))) • X.ζ
          (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) := by
    rw [teichmuller_frobenius_identity_teichmuller_frobenius_witt_identities, ← teichmuller_pair_zeta_identity]
    simp [map_second_component_frobenius, inverse_iterate_frobenius]
  rw [hw] at hD
  have key := (hD.box (witt_congruence_pair.Le_refl (X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1))) le_rfl)).trans
      of_target.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.teichmuller_frobenius_witt_identities

end

end

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.crosscap_height_bound

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

abbrev def_X : probabilistic_independence_bounds.linear_recurrence_and_polynomial_bounds p Ω :=
  limit_under_at_top_construction p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.submodule_e X 0 1 1) (X.coordinate_cell 0).eval_composed_with_w_nonzero)

theorem X_eval_at_point (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : (def_X X).ef s = teichmuller_bernstein_twists.digit_as_fin X 0 1 s := eval_at_point_probabilistic_independence_bounds p _ _ s

private theorem support_card_eq_three : (three_point_finset p).card = 3 := by
  classical
  simp [three_point_finset]

private theorem finsum_frobenius_orbit_set (f : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → ℝ) :
    ∑ v ∈ three_point_finset p, f v = f ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) + f
        ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) + f ∞ := by
  classical
  simp [three_point_finset, Finset.sum_insert, add_assoc]

theorem height_bound_at_generic_point (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (height_of_finite_family_nonneg : t ≠ 0) (height_eq_one_when_in_ring : t ≠ 1) :
    norm_from_origin (def_X X) ^ 2 ≤ (def_X X).lipschitz_extension (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((def_X X).ef (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  have hs : ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ∉ three_point_finset p := by simp [three_point_finset, height_of_finite_family_nonneg, height_eq_one_when_in_ring]
  have := ratio_bound_for_exterior_point p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.submodule_e X 0 1 1) (X.coordinate_cell 0).eval_composed_with_w_nonzero)
      (by rw [support_card_eq_three]; norm_num)
    hs 1 (by rw [support_card_eq_three]; norm_num) one_ne_zero (def_X X)
  rw [dist_self_eq_norm_sq, NNReal.coe_one, div_one, inv_one, one_smul, ← eval_at_point_probabilistic_independence_bounds] at this
  exact this

private theorem height_sum_identity_crosscap_height_bound :
    (def_X X).lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (X.coordinate_cell 0).up + (def_X X).lipschitz_extension
        ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        (teichmuller_bernstein_twists.submodule_e X 0 1 1) + (def_X X).lipschitz_extension ∞ (X.coordinate_cell 0).eval_composed_with_w_nonzero - (def_X X).sup_value =
            norm_from_origin (def_X X) ^ 2 := by
  have H := (satisfies_admissibility p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.submodule_e X 0 1 1) (X.coordinate_cell 0).eval_composed_with_w_nonzero)).eq
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, finsum_frobenius_orbit_set, teichmuller_bernstein_twists.ternary_at_zero, teichmuller_bernstein_twists.ternary_at_one,
      teichmuller_bernstein_twists.ternary_at_infinity] at H
  exact H

private theorem term_at_one_le_squared :
    (def_X X).lipschitz_extension ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (teichmuller_bernstein_twists.submodule_e X 0 1 1) ≤ norm_from_origin (def_X X) ^ 2 := by
  have h := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_upper_bound_via_lattice_projection (def_X X) ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (teichmuller_bernstein_twists.submodule_e X 0 1 1)
  have fib : (def_X X).ef ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = teichmuller_bernstein_twists.submodule_e X 0 1 1 := by
    rw [X_eval_at_point]; exact teichmuller_bernstein_twists.at_one_equals X zero_ne_one
  have n := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (def_X X) ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  rw [fib] at h n
  rwa [dist_self_eq_norm_sq, n] at h

theorem correction_term_bounded_by_kappa (hsum : inner_product_form (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) +
      inner_product_form (X.coordinate_cell 0).eval_composed_with_w_nonzero (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ) : (def_X X).sup_value ≤ κ := by
  have e := height_sum_identity_crosscap_height_bound X
  have h0 := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_upper_bound_via_lattice_projection (def_X X) ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (X.coordinate_cell 0).up
  have hinf := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_upper_bound_via_lattice_projection (def_X X) ∞ (X.coordinate_cell 0).eval_composed_with_w_nonzero
  rw [X_eval_at_point] at h0 hinf
  linarith [term_at_one_le_squared X]

theorem generic_point_height_bound (hgen : ∃ a b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ norm_from_origin (def_X X) ^ 2 - inner_product_form (teichmuller_bernstein_twists.digit_as_fin X 0 1 (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (teichmuller_bernstein_twists.digit_as_fin X 0 1 (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :
    κ ≤ (def_X X).sup_value := by
  obtain ⟨a, b, hab, ha0, imaginary_part_inequality, corollary_Q, hb1, hk⟩ := hgen
  have fin : (def_X X).martingale_integrable :=
    (satisfies_admissibility p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.submodule_e X 0 1 1) (X.coordinate_cell 0).eval_composed_with_w_nonzero)).fin
  rw [← X_eval_at_point, ← X_eval_at_point] at hk
  have mk_indexed_function := triangle_inequality_bound_probabilistic_independence_bounds p (a := ((a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (b := ((b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (by simpa using hab) ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) fin
  have mv_poly_add_coeff := height_bound_at_generic_point X a ha0 imaginary_part_inequality
  have tuple_x := height_bound_at_generic_point X b corollary_Q hb1
  have box := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.additive_inequality (def_X X) ((a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 0
    ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ⊞₂ (def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.zero_element_evaluation_continuity_lipschitz, zero_add, add2_comm 0, infop_zero_right] at box
  have h_eval_bound_2 := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_upper_bound_via_lattice_projection (def_X X) ((a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ⊞₂ (def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  have self := inner_product_identities.inner_infop_first_arg ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  have iterate_99 : norm_from_origin ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = norm_from_origin (def_X X) := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 _ _
  have c1 := dist_symm_normed_cone_structure (def_X X) (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.card_le_pow_self (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p)
    ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ⊞₂ (def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
  have c2 := dist_symm_normed_cone_structure ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ⊞₂ (def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  have h_norm_sq_eq : norm_from_origin ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ 2 = norm_from_origin (def_X X) ^ 2 := by rw [iterate_99]
  linarith

theorem height_bound_from_special_points (hsum : inner_product_form (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) +
      inner_product_form (X.coordinate_cell 0).eval_composed_with_w_nonzero (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ) (main_theorem_assembly_3 : κ ≤ (def_X X).sup_value) :
    norm_from_origin (def_X X) ^ 2 ≤
      (def_X X).lipschitz_extension ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          ((def_X X).ef ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := by
  have e := height_sum_identity_crosscap_height_bound X
  have h0 := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_upper_bound_via_lattice_projection (def_X X) ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (X.coordinate_cell 0).up
  have hinf := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_upper_bound_via_lattice_projection (def_X X) ∞ (X.coordinate_cell 0).eval_composed_with_w_nonzero
  rw [X_eval_at_point] at h0 hinf
  rw [X_eval_at_point, teichmuller_bernstein_twists.at_one_equals X zero_ne_one]
  linarith

open Classical in
private def rmk_dual : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1]
    (by simp)

open Classical in
private theorem mobius_negation_action_finite (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : (rmk_dual : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) • ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
    ((1 - t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  simp [rmk_dual, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem mobius_negation_action_infinity : (rmk_dual : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) • (∞ : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = ∞ := by
  simp [rmk_dual, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem hom_action_identity_under_smul_fixed_point
    (hinf : X.a (teichmuller_bernstein_twists.def_g_ab p m 0 1) • teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) :
    (def_X X).F_gl_action_compat rmk_dual =
      (def_X X).hom (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1))
          (X.act.log_cubed_bound (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit) := by
  refine matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.map_injective_martingale_evaluation_projection_properties _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.gl_action_on_point, mobius_negation_action_infinity, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_map_point, X_eval_at_point]; exact hinf.symm
  | coe t =>
    rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.gl_action_on_point, mobius_negation_action_finite, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_map_point, X_eval_at_point, X_eval_at_point]
    exact (teichmuller_bernstein_twists.symmetry_under_complement_teichmuller_bernstein_twists_3 X zero_ne_one t).symm

open Classical in
private theorem evaluation_equality_at_zero_and_one
    (hinf : X.a (teichmuller_bernstein_twists.def_g_ab p m 0 1) • teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) :
    (def_X X).lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((def_X X).ef ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
      (def_X X).lipschitz_extension ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          ((def_X X).ef ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := by
  have e := hom_action_identity_under_smul_fixed_point X hinf
  have pair_zero_eq_encode_decode_state : (rmk_dual (p := p)) • ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
    rw [mobius_negation_action_finite, sub_zero]
  have ms := (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.gl_action_invariance_martingale_evaluation_projection_properties_2 (def_X X) (def_X X) ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    ((def_X X).ef ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (rmk_dual (p := p))).2.2
  have fib : (def_X X).ef ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
      finite_strict_complete_distance.cone_maps_to_cone (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1)) (X.act.log_cubed_bound (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit)
        ((def_X X).ef ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := by
    rw [← matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_map_point, ← e, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.gl_action_on_point, pair_zero_eq_encode_decode_state]
  rw [pair_zero_eq_encode_decode_state, e] at ms
  have key : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (finite_strict_complete_distance.cone_maps_to_cone (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1)) (X.act.log_cubed_bound (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit)
        ((def_X X).ef ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))))
      ((def_X X).hom (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1))
          (X.act.log_cubed_bound (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit)) =
      (def_X X).lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((def_X X).ef ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :=
    matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.eval_invariant_under_hom _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem submodule_inf_trivial_crosscap_height_bound : to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ⊓ to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : finsupp_zmod_p_pow p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem submodule_inf_shifted_trivial : to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ⊓ to_subspace_family
    ((p : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : finsupp_zmod_p_pow p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem submodule_sup_equality : to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ⊔ to_subspace_family ((p : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1)) =
    to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ⊔ to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0, Submodule.mem_span_singleton_self _, by
        rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem scalar_action_fixes_infinity_from_decomposition
    (hinf : teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ X.ζ
        (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0))) :
    X.a (teichmuller_bernstein_twists.def_g_ab p m 0 1) • teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ := by
  have fg := fun v : finsupp_zmod_p_pow p m => (Or.inl (Submodule.fg_span_singleton v) : fg_or_eventually (to_subspace_family v))
  rw [hinf, val_preserving_equiv_subgroup.smul_sup_2, X.action_on_zeta_equiv _ (fg _), X.action_on_zeta_equiv _ (fg _), equiv_map_commute, equiv_map_commute, map_smul,
    teichmuller_bernstein_twists.g_ab_maps_a zero_ne_one, teichmuller_bernstein_twists.g_ab_maps_b zero_ne_one]
  have neg : to_subspace_family (-single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) = to_subspace_family (single_finsupp_probabilistic_independence_bounds 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.f_is_additive.mod _ _ (fg _) (fg _), X.f_is_additive.mod _ _ (fg _) (fg _), submodule_inf_trivial_crosscap_height_bound, submodule_inf_shifted_trivial,
      submodule_sup_equality]

theorem main_bound_conclusion_crosscap_height_bound
    (hinf : teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0)))
    (hsum : inner_product_form (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) +
      inner_product_form (X.coordinate_cell 0).eval_composed_with_w_nonzero (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ norm_from_origin (def_X X) ^ 2 - inner_product_form (teichmuller_bernstein_twists.digit_as_fin X 0 1 (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (teichmuller_bernstein_twists.digit_as_fin X 0 1 (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :
    (def_X X).martingale_integrable ∧ (def_X X).sup_value ≤ κ ∧
      ∀ t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, norm_from_origin (def_X X) ^ 2 ≤ (def_X X).lipschitz_extension (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((def_X X).ef (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  have main_theorem_assembly_3 := generic_point_height_bound X hgen
  refine ⟨(satisfies_admissibility p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.submodule_e X 0 1 1) (X.coordinate_cell 0).eval_composed_with_w_nonzero)).fin,
    correction_term_bounded_by_kappa X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [evaluation_equality_at_zero_and_one X (scalar_action_fixes_infinity_from_decomposition X hinf)]
    exact height_bound_from_special_points X hsum main_theorem_assembly_3
  by_cases h1 : t = 1
  · subst h1
    exact height_bound_from_special_points X hsum main_theorem_assembly_3
  exact height_bound_at_generic_point X t h0 h1

end Omega
end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.crosscap_height_bound

end

end
