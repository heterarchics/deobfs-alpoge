module

public import Proofs.witt_vector_word_props
public import Proofs.torus_zeta_congruence
public import Proofs.integral_tor_communication
public import Proofs.equiv_group_action_support
public import Proofs.asymptotic_relation_properties
public import Proofs.witt_teichmuller_lift
public import Proofs.level_set_submodule
public import Proofs.witt_conjugation_wedge
public import Proofs.gaussian_weighted_products
public import Proofs.finsupp_char_coeff
public import Proofs.step_function_symmetry
public import Proofs.monoid_algebra_ideal_lift

@[expose] public section

open Filter
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds spectral_character_approximation.witt_vector_p_adic_framework

namespace witt_ideal_teichmuller_lift


section Swap
variable {p m : ℕ}

def swap_finsupp_equiv (a b : ℕ) : transfer_structure_congruence p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

theorem swap_finsupp_equiv_apply (a b : ℕ) (v : finsupp_zmod_p_pow p m) (l : ℕ) : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1 v l = v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

theorem swap_finsupp_equiv_single_apply (a b l : ℕ) : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]

variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem swap_eq_zero_iff (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm

theorem swap_finsupp_equiv_zero (v : finsupp_zmod_p_pow p m) : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1 v 0 = v 0 := by
  rw [swap_finsupp_equiv_apply, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swap_finsupp_equiv_single_zero : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 := by
  rw [swap_finsupp_equiv_single_apply, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swap_commutes_with_zero_lev (u : finsupp_zmod_p_pow p m) :
    swap_finsupp_equiv a b * unit_from_truncation 0 u = unit_from_truncation 0 ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u) * swap_finsupp_equiv a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1 (u.erase 0) = ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u).erase 0 := by
    ext l
    rw [swap_finsupp_equiv_apply, Finsupp.erase_apply, Finsupp.erase_apply, swap_finsupp_equiv_apply]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((swap_eq_zero_iff ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (swap_eq_zero_iff ha hb l).1 hl)]
  rw [elementary_row_equiv_apply, elementary_row_equiv_apply, map_add, map_smul, e, swap_finsupp_equiv_zero ha hb]

theorem swap_is : level_set_preservation_module_map_teichmuller (swap_finsupp_equiv a b : transfer_structure_congruence p m) (Finsupp.single 0 1) (Finsupp.single 0 1) := fun c => by
  have e : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [cyclic_permutation, level_set_submodule, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap

section sum_elimination_family_construction
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type} {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem swap_commutes_with_X_witt_ideal_teichmuller_lift_2 (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    X.a (swap_finsupp_equiv a b) * X.combined_subspace 0 u D t = X.combined_subspace 0 ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u) D t * X.a (swap_finsupp_equiv a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [equivariant_zeta_structure.zero_exponent, equivariant_zeta_structure.zero_exponent, mul_one, one_mul]
  · have c := torus_zeta_congruence.commute_a_with_torus_element X (swap_is (p := p) (m := m) ha hb) D t
    have hS : X.a (swap_finsupp_equiv a b) * X.a (unit_from_truncation 0 u) = X.a (unit_from_truncation 0 ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u)) * X.a (swap_finsupp_equiv a b) := by
      rw [← map_mul, ← map_mul, swap_commutes_with_zero_lev ha hb]
    rw [equivariant_zeta_structure.combined_subspace, equivariant_zeta_structure.combined_subspace, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val, map_inv]
    set A := X.a (swap_finsupp_equiv a b)
    set T := units_to_order_iso_sub ((X.coordinate_cell 0).tor p D t)
    have scalar_multiple_of_set_sequence : A * T = T * A := c.eq
    have h_comm : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (unit_from_truncation 0 u) * T) = (A * T⁻¹) * X.a (unit_from_truncation 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (unit_from_truncation 0 u)) * T := by rw [h_comm]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (unit_from_truncation 0 ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u)) * (A * T) := by rw  [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (unit_from_truncation 0 ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u)) * T * A := by rw [scalar_multiple_of_set_sequence]; simp only [mul_assoc]

theorem swap_commutes_with_X_witt_ideal_teichmuller_lift_3 (D : ℕ) (w : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    X.a (swap_finsupp_equiv a b) * X.gaussian_weight D w =
      X.gaussian_weight D (w.map fun l => ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 l.1, l.2)) * X.a (swap_finsupp_equiv a b) := by
  induction w with
  | nil => simp [equivariant_zeta_structure.gaussian_weight]
  | cons l w ih =>
    simp only [equivariant_zeta_structure.gaussian_weight, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, swap_commutes_with_X_witt_ideal_teichmuller_lift_2 X ha hb, mul_assoc, ih, mul_assoc]

theorem swap_fixes_zeta : X.a (swap_finsupp_equiv a b) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0)) = X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0)) := by
  rw [X.zeta_mul_action _ (satisfies_torus_zeta_congruence _), equivariant_torus_zeta_congruence, swap_finsupp_equiv_single_zero ha hb]

theorem swap_smul_X (w : indexed_list_type p m ι) (D : ℕ) (i : ι) :
    X.a (swap_finsupp_equiv a b) • X.field_element_at_index_definition w D i = X.field_element_at_index_definition (w.map fun l => ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 l.1, l.2)) D i := by
  rw [equivariant_zeta_structure.field_element_at_index_definition, equivariant_zeta_structure.field_element_at_index_definition, equivariant_zeta_structure.power_2, equivariant_zeta_structure.power_2, ← mul_smul, swap_commutes_with_X_witt_ideal_teichmuller_lift_3 X ha hb, mul_smul, swap_fixes_zeta X ha hb]
  simp [indexed_list_type.at, List.map_map, Function.comp_def]

omit ha hb in
theorem swap_map_x (w : indexed_list_type p m ι) :
    finsupp_char_to_coeff (w.map fun l => ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (swap_finsupp_equiv a b : transfer_structure_congruence p m).1.toLinearMap.toAddMonoidHom (finsupp_char_to_coeff w) := by
  induction w with
  | nil => simp [finsupp_char_to_coeff]
  | cons l w ih =>
    rw [List.map_cons, eval_cons_decomposition_module_map_teichmuller, eval_cons_decomposition_module_map_teichmuller, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl

theorem swap_X_x (x : adjoin_degree_subfield p m ι) :
    approx_convergence p (fun D i => X.a (swap_finsupp_equiv a b) • X.one_point_to_k x D i)
      (X.one_point_to_k (Finsupp.mapRange.addMonoidHom (swap_finsupp_equiv a b : transfer_structure_congruence p m).1.toLinearMap.toAddMonoidHom x)) :=
  (approx_convergence.of_equality fun D i => by rw [equivariant_zeta_structure.one_point_to_k, swap_smul_X X ha hb]).trans
    ((X.to_witt_ring_over_predicate _).trans (approx_convergence.of_equality fun D i => by rw [swap_map_x, inverse_of_embedding_module_map_teichmuller]))
end sum_elimination_family_construction

theorem swap_vanishing {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (hδ : δ ∈ witt_ideal (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ (m + 1)) :
    approx_convergence p (X.one_point_to_k (char_coeff_map_range δ (single_finsupp_probabilistic_independence_bounds a))) (X.one_point_to_k (0 : adjoin_degree_subfield p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (swap_finsupp_equiv 1 a : transfer_structure_congruence p m).1.toLinearMap.toAddMonoidHom (char_coeff_map_range δ (single_finsupp_probabilistic_independence_bounds 1)) =
      char_coeff_map_range δ (single_finsupp_probabilistic_independence_bounds a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, eval_coeff_smul, eval_coeff_smul]
    change (swap_finsupp_equiv 1 a : transfer_structure_congruence p m).1 (δ.coeff t • single_finsupp_probabilistic_independence_bounds 1) = _
    rw [map_zsmul, swap_finsupp_equiv_single_apply, Equiv.swap_apply_left]
  have h₁ := (X.congruence_from_power_membership (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ => X.a (swap_finsupp_equiv 1 a)
  rw [eval_zero_module_map_teichmuller] at h₁
  have h₂ := swap_X_x X one_ne_zero ha (char_coeff_map_range δ (single_finsupp_probabilistic_independence_bounds 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (approx_convergence.of_equality fun D i => ?_))
  rw [equivariant_zeta_structure.coeff_map_zero, swap_fixes_zeta X one_ne_zero ha]

section evaluation_continuity_factorization
variable {p m : ℕ} [Fact p.Prime]

def to_nat_indexed_pairs (p : ℕ) [Fact p.Prime] : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p →+* (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p i).symm : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p ≃+* algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p).toRingHom

def map_witt_components (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : indexed_list_type p m ℕ := u.map fun l => (l.1, to_nat_indexed_pairs p l.2)

theorem ghost_component_commute {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) (D : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    X.power_2 D (witt_vector_word_truncate D u) = X.field_element_at_index_definition (map_witt_components u) D D := by
  simp only [equivariant_zeta_structure.field_element_at_index_definition, indexed_list_type.at, map_witt_components, witt_vector_word_truncate, List.map_map, Function.comp_def]
  rfl

def witt_teichmuller_sum_witt_ideal_teichmuller_lift (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : integer_monoid_algebra (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • single_element (to_nat_indexed_pairs p l.2)).sum

theorem finite_support_decomposition_witt_ideal_teichmuller_lift (S : Finset ℕ) (w : finsupp_zmod_p_pow p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (single_finsupp_probabilistic_independence_bounds a : finsupp_zmod_p_pow p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)), smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))

theorem witt_sum_decomposition (S : Finset ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    finsupp_char_to_coeff (map_witt_components u) = ∑ a ∈ S, char_coeff_map_range (witt_teichmuller_sum_witt_ideal_teichmuller_lift a u) (single_finsupp_probabilistic_independence_bounds a) := by
  induction u with
  | nil => simp [map_witt_components, finsupp_char_to_coeff, witt_teichmuller_sum_witt_ideal_teichmuller_lift, eval_zero_module_map_teichmuller]
  | cons l u ih =>
    have e : map_witt_components (l :: u) = (l.1, to_nat_indexed_pairs p l.2) :: map_witt_components u := rfl
    rw [e, eval_cons_decomposition_module_map_teichmuller, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [witt_teichmuller_sum_witt_ideal_teichmuller_lift, List.map_cons, List.sum_cons, eval_additive_module_map_teichmuller, Finset.sum_add_distrib, eval_smul_single_module_map_teichmuller_3]
    rw [← Finsupp.single_finsetSum, finite_support_decomposition_witt_ideal_teichmuller_lift S l.1 (hS l List.mem_cons_self)]

theorem ghost_map_teichmuller (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    average_gap p (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (witt_teichmuller_sum_witt_ideal_teichmuller_lift a u) = WittVector.map (to_nat_indexed_pairs p) (witt_vector_word_sum u a) := by
  induction u with
  | nil => simp [witt_teichmuller_sum_witt_ideal_teichmuller_lift, witt_vector_word_sum]
  | cons l u ih =>
    have e : witt_vector_word_sum (l :: u) = WittVector.teichmuller p l.2 • finsupp_zmod_to_witt_vector_map l.1 + witt_vector_word_sum u := by
      simp [witt_vector_word_sum]
    simp only [witt_teichmuller_sum_witt_ideal_teichmuller_lift, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, teichmuller_frobenius_identity_module_map_teichmuller, Finsupp.smul_apply, finsupp_zmod_to_witt_vector_map, Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast, mul_comm]
end evaluation_continuity_factorization

private theorem perfect_ring_instance (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (p := p)).comp_left⟩

theorem teichmuller_congruence {p m : ℕ} [Fact p.Prime] {u u' : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}
    (h : (witt_vector_word_sum u).SubmoduleRelation (m + 1) (witt_vector_word_sum u')) (a : ℕ) :
    witt_teichmuller_sum_witt_ideal_teichmuller_lift a u - witt_teichmuller_sum_witt_ideal_teichmuller_lift a u' ∈ witt_ideal (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ (m + 1) := by
  have := perfect_ring_instance p
  refine vershkin_divides_pow p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (to_nat_indexed_pairs p) c, ?_⟩
  rw [map_sub, ghost_map_teichmuller, ghost_map_teichmuller, ← map_sub, hc, map_mul, map_pow, map_natCast]

section dimension_bound_under_perturbation
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

theorem perturbation_preserves_rank (z : adjoin_degree_subfield p m ι) {a : ℕ} (ha : a ≠ 0) {δ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}
    (hδ : δ ∈ witt_ideal (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ (m + 1)) : approx_convergence p (X.one_point_to_k (z + char_coeff_map_range δ (single_finsupp_probabilistic_independence_bounds a))) (X.one_point_to_k z) :=
  (X.add_coefficient_product z _).symm.trans (((swap_vanishing X ha hδ).smul fun D i => X.nested_aeval_evaluation_map z D i).trans
    ((X.add_coefficient_product z 0).trans (approx_convergence.of_equality fun D i => by rw [add_zero])))

theorem finite_perturbation_preserves_rank (z : adjoin_degree_subfield p m ι) (S : Finset ℕ) (δ : ℕ → integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ witt_ideal (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ (m + 1)) :
    approx_convergence p (X.one_point_to_k (z + ∑ a ∈ S, char_coeff_map_range (δ a) (single_finsupp_probabilistic_independence_bounds a))) (X.one_point_to_k z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using approx_convergence.norm_self_le _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (char_coeff_map_range _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (perturbation_preserves_rank X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end dimension_bound_under_perturbation

end witt_ideal_teichmuller_lift

open witt_ideal_teichmuller_lift in
theorem main_theorem_module_witt_vector_fundamentals : witt_ideal_teichmuller_lift := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 boolean_component_weight l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (boolean_component_weight l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : finsupp_char_to_coeff (map_witt_components u) = finsupp_char_to_coeff (map_witt_components u') + ∑ a ∈ S, char_coeff_map_range (witt_teichmuller_sum_witt_ideal_teichmuller_lift a u - witt_teichmuller_sum_witt_ideal_teichmuller_lift a u') (single_finsupp_probabilistic_independence_bounds a) := by
    rw [witt_sum_decomposition S u (hS u hu fun l hl => List.mem_append_left _ hl),
      witt_sum_decomposition S u' (hS u' hu' fun l hl => List.mem_append_right _ hl), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, eval_additive_module_map_teichmuller, eval_negation]
    abel
  have Z_satisfies_relation := finite_perturbation_preserves_rank X (finsupp_char_to_coeff (map_witt_components u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, teichmuller_congruence hc a⟩
  rw [← e] at Z_satisfies_relation
  obtain ⟨c, hc⟩ := ((X.to_witt_ring_over_predicate _).trans Z_satisfies_relation).trans (X.to_witt_ring_over_predicate _).symm
  exact ⟨c, hc.mono fun D hD => by rw [ghost_component_commute, ghost_component_commute]; exact hD D⟩

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
