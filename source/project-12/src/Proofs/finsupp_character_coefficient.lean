module

public import Proofs.teichmuller_product_witt
public import Proofs.witt_vector_teichmuller_lift
import Proofs.commutation_with_torus_action

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

abbrev adjoin_degree_subfield (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →₀ finsupp_zmod_p_pow p m
def state_predicate (𝔴 : indexed_weighted_list_type p m ι) : adjoin_degree_subfield p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def eval_option_pl_u (x : adjoin_degree_subfield p m ι) : indexed_weighted_list_type p m ι := x.support.toList.map fun t => (x t, t)
def char_coeff_map_range (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (w : finsupp_zmod_p_pow p m) : adjoin_degree_subfield p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem coeff_char_roundtrip (x : adjoin_degree_subfield p m ι) : state_predicate (eval_option_pl_u x) = x := by
  rw [state_predicate, eval_option_pl_u, List.map_map]
  exact (Finset.sum_map_toList _ _).trans (Finsupp.sum_single x)
theorem to_finsupp_add (𝔴 w_perm : indexed_weighted_list_type p m ι) : state_predicate (𝔴 ++ w_perm) = state_predicate 𝔴 + state_predicate w_perm := by simp [state_predicate]
theorem eval_add_module_map_teichmuller (χ χ' : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (w : finsupp_zmod_p_pow p m) : char_coeff_map_range (χ + χ') w = char_coeff_map_range χ w + char_coeff_map_range χ' w := by
  ext1 t
  simp [char_coeff_map_range, add_smul]
theorem eval_neg_module_map_teichmuller (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (w : finsupp_zmod_p_pow p m) : char_coeff_map_range (-χ) w = -char_coeff_map_range χ w := by
  ext1 t
  simp [char_coeff_map_range]
theorem eval_zero_module_map_teichmuller (w : finsupp_zmod_p_pow p m) : char_coeff_map_range (0 : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) w = 0 := by simp [char_coeff_map_range]
theorem eval_smul_single_module_map_teichmuller_2 (z : ℤ) (t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (w : finsupp_zmod_p_pow p m) : char_coeff_map_range (z • single_element t) w = Finsupp.single t (z • w) := by
  simp [char_coeff_map_range, single_element]
theorem to_finsupp_cons (l : finsupp_zmod_p_pow p m × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (𝔴 : indexed_weighted_list_type p m ι) : state_predicate (l :: 𝔴) = Finsupp.single l.2 l.1 + state_predicate 𝔴 := by
  simp [state_predicate]
theorem eval_apply_x (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (w : finsupp_zmod_p_pow p m) (t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : char_coeff_map_range χ w t = χ.coeff t • w := rfl
theorem eval_mul_map_domain_module_map_teichmuller_2 (s : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (w : finsupp_zmod_p_pow p m) :
    char_coeff_map_range (single_element s * χ) w = (char_coeff_map_range χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [eval_zero_module_map_teichmuller]
  | add χ χ' h h' => rw [mul_add, eval_add_module_map_teichmuller, eval_add_module_map_teichmuller, Finsupp.mapDomain_add, h, h']
  | single t z => simp [char_coeff_map_range, single_element, MonoidAlgebra.single_mul_single]
theorem support_pair_fst_eq {x : adjoin_degree_subfield p m ι} {l : finsupp_zmod_p_pow p m × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (h : l ∈ eval_option_pl_u x) : l.1 = x l.2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  rfl
theorem eval_add_single_vanishes {a b : ℕ} (hab : a ≠ b) (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) {y : adjoin_degree_subfield p m ι} (hy : ∀ t, y t a = 0)
    (t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds b) + y : adjoin_degree_subfield p m ι) t a = 0 := by
  rw [Finsupp.add_apply, Finsupp.add_apply, hy, eval_apply_x, Finsupp.smul_apply, Finsupp.single_eq_of_ne hab,
    _root_.smul_zero, add_zero]
private theorem to_finsupp_map_mul (s : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (𝔴 : indexed_weighted_list_type p m ι) :
    state_predicate (𝔴.map fun l => (l.1, s * l.2)) = (state_predicate 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [state_predicate]
  | cons l 𝔴 ih => rw [List.map_cons, to_finsupp_cons, to_finsupp_cons, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def eval_shift_hom (a b : ℕ) : adjoin_degree_subfield p m ι →+ adjoin_degree_subfield p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (single_finsupp_probabilistic_independence_bounds b : finsupp_zmod_p_pow p m)).toAddMonoidHom
private theorem eval_shift_hom_apply (a b : ℕ) (x : adjoin_degree_subfield p m ι) (t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : eval_shift_hom a b x t = x t a • single_finsupp_probabilistic_independence_bounds b := rfl
private theorem to_finsupp_flatMap_decompose (a b : ℕ) (s : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (𝔴 : indexed_weighted_list_type p m ι) :
    state_predicate (𝔴.flatMap fun l => [l, (l.1 a • single_finsupp_probabilistic_independence_bounds b, s * l.2)]) = state_predicate 𝔴 + (eval_shift_hom a b (state_predicate 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [state_predicate]
  | cons l 𝔴 ih =>
    have h : eval_shift_hom a b (Finsupp.single l.2 l.1 : adjoin_degree_subfield p m ι) = Finsupp.single l.2 (l.1 a • single_finsupp_probabilistic_independence_bounds b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, to_finsupp_add, ih, to_finsupp_cons, to_finsupp_cons, to_finsupp_cons, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show state_predicate ([] : indexed_weighted_list_type p m ι) = 0 from rfl]
    abel

namespace equivariant_zeta_structure
private theorem equiv_erase_cons (x : adjoin_degree_subfield p m ι) (t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    equiv_valuation_valuation_equivalence_properties p (X.field_element_at_index_definition (eval_option_pl_u x)) (X.field_element_at_index_definition ((x t, t) :: eval_option_pl_u (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · refine equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_
    rw [cons_decomposition_of_witt_ring_over_predicate_3, ht, conjugation_element_trivial_u, one_smul, Finsupp.erase_of_notMem_support (by simpa using ht)]
  · have h : eval_option_pl_u (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [eval_option_pl_u, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, eval_option_pl_u]
    refine X.perm_implies_approx_convergence (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'
private theorem equiv_to_finsupp_support (𝔴 : indexed_weighted_list_type p m ι) : equiv_valuation_valuation_equivalence_properties p (X.field_element_at_index_definition 𝔴) (X.field_element_at_index_definition (eval_option_pl_u (state_predicate 𝔴))) := by
  induction 𝔴 with
  | nil => exact equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => by simp [state_predicate, eval_option_pl_u]
  | cons l 𝔴 ih =>
    have h := (ih.trans (X.equiv_erase_cons (state_predicate 𝔴) l.2)).smul fun D i => X.weight_function_sum_of_ratios 0 l.1 D (l.2 i)
    refine ((equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => X.cons_decomposition_of_witt_ring_over_predicate_3 l 𝔴 D i).trans h).trans
      ((equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_).trans (X.equiv_erase_cons (state_predicate (l :: 𝔴)) l.2).symm)
    rw [to_finsupp_cons, cons_decomposition_of_witt_ring_over_predicate_3, cons_decomposition_of_witt_ring_over_predicate_3, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply,
      Finsupp.single_eq_same, conjugation_element_additive, mul_smul]
theorem equiv_of_same_index {𝔴 w_perm : indexed_weighted_list_type p m ι} (h : state_predicate 𝔴 = state_predicate w_perm) : equiv_valuation_valuation_equivalence_properties p (X.field_element_at_index_definition 𝔴) (X.field_element_at_index_definition w_perm) :=
  (X.equiv_to_finsupp_support 𝔴).trans (h ▸ (X.equiv_to_finsupp_support w_perm).symm)
def nested_aeval_evaluation_map (x : adjoin_degree_subfield p m ι) : ℕ → ι → val_preserving_equiv_subgroup (Ω.Sub Unit) := X.product_at_index_definition (eval_option_pl_u x)
def one_point_to_k (x : adjoin_degree_subfield p m ι) : ℕ → ι → Ω.F := X.field_element_at_index_definition (eval_option_pl_u x)
theorem coeff_equiv_coeff_map (𝔴 : indexed_weighted_list_type p m ι) : equiv_valuation_valuation_equivalence_properties p (X.field_element_at_index_definition 𝔴) (X.one_point_to_k (state_predicate 𝔴)) := X.equiv_of_same_index (coeff_char_roundtrip _).symm
theorem coeff_map_zero (D : ℕ) (i : ι) : X.one_point_to_k (0 : adjoin_degree_subfield p m ι) D i = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) := by
  simp [one_point_to_k, eval_option_pl_u, additive_char_nilpotent]
theorem coeff_map_add_scalar_mul (𝔴 : indexed_weighted_list_type p m ι) (x : adjoin_degree_subfield p m ι) : equiv_valuation_valuation_equivalence_properties p (fun D i => X.product_at_index_definition 𝔴 D i • X.one_point_to_k x D i) (X.one_point_to_k (state_predicate 𝔴 + x)) :=
  (equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => (X.additive_char_append 𝔴 (eval_option_pl_u x) D i).symm).trans (X.equiv_of_same_index (by rw [to_finsupp_add, coeff_char_roundtrip, coeff_char_roundtrip]))
theorem coeff_map_add_witt_ring_over_predicate (x y : adjoin_degree_subfield p m ι) : equiv_valuation_valuation_equivalence_properties p (fun D i => X.nested_aeval_evaluation_map x D i • X.one_point_to_k y D i) (X.one_point_to_k (x + y)) := by
  simpa only [coeff_char_roundtrip, nested_aeval_evaluation_map] using X.coeff_map_add_scalar_mul (eval_option_pl_u x) y
theorem scalar_acts_trivially_on_zeta_witt_ring_over_predicate (x : adjoin_degree_subfield p m ι) (D : ℕ) (i : ι) {N : cost_structure p m} (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) :
    X.nested_aeval_evaluation_map x D i • X.ζ N = X.ζ N := by
  rw [nested_aeval_evaluation_map]
  induction eval_option_pl_u x with
  | nil => exact one_smul _ _
  | cons l 𝔴 ih => rw [cons_decomposition_of_witt_ring_over_predicate_2, mul_smul, ih, X.conjugation_element_fixes_zeta 0 _ D _ h hN]
theorem coeff_map_single_witt_ring_over_predicate (w : finsupp_zmod_p_pow p m) : equiv_valuation_valuation_equivalence_properties p (X.one_point_to_k (Finsupp.single (1 : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) w)) fun _ _ => (X.pair_lift_map w).up := by
  have h : state_predicate [(w, (1 : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))] = Finsupp.single 1 w := by simp [state_predicate]
  refine (h ▸ (X.coeff_equiv_coeff_map [(w, 1)]).symm).trans (equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_)
  have h1 : Units.mk0 (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) one_ne_zero = 1 := Units.ext rfl
  rw [cons_decomposition_of_witt_ring_over_predicate_3, additive_char_nilpotent]
  change X.weight_function_sum_of_ratios 0 w D 1 • _ = _
  rw [weight_function_sum_of_ratios, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.action_on_zeta_equiv _ (dual_map_satisfies_property _), equiv_map_commute, elementary_row_equiv_apply, Finsupp.single_eq_same, one_smul]
  rfl
theorem coeff_map_in_over_set {𝒩 : Set (cost_structure p m)} {W : cost_structure p m} (hW : ∀ u ∈ W, to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩)
    {x : adjoin_degree_subfield p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.one_point_to_k x D i) := by
  refine X.over_norm hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact support_pair_fst_eq hl' ▸ h l'.2

variable {a b : ℕ} (ha : a ≠ 0) (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) {y : adjoin_degree_subfield p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem coeff_map_unit_scaling (r : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : equiv_valuation_valuation_equivalence_properties p (fun D i => units_to_order_iso ((X.coordinate_cell a).tor p D (r i)) • X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + y) D i)
    (X.one_point_to_k (char_coeff_map_range (single_element (fun i => (r i : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * χ) (single_finsupp_probabilistic_independence_bounds a) + y)) := by
  have c₁ : ∀ D i, commutation_integrality_torus (X.cell_as_element_of_omega (Finsupp.single 0 1 + Finsupp.single a 1)) (X.nested_aeval_evaluation_map (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a)) D i) :=
    X.central_element_for_multivariate_divided_power fun x hx l _ hl => by
      obtain rfl : l = a := by
        by_contra h
        exact hl (by rw [support_pair_fst_eq hx, eval_apply_x, Finsupp.smul_apply, Finsupp.single_eq_of_ne h, _root_.smul_zero])
      simp [ha, ha.symm]
  have c₂ : ∀ D i, commutation_integrality_torus (X.coordinate_cell a) (X.nested_aeval_evaluation_map y D i) := X.central_element_for_multivariate_divided_power fun x hx l _ hl => by
    have h : l ≠ a := fun h => hl (by rw [support_pair_fst_eq hx, h, hy])
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne ha.symm]
  have y₀ : uniformly_bounded_sequence (X.coordinate_cell 0) p (X.one_point_to_k y) := X.cofinite_transfer_yields_uniform_bound _
  have h_uniform_bounded : uniformly_bounded_sequence (X.coordinate_cell a) p (X.one_point_to_k y) :=
    (uniformly_bounded_sequence.norm_at_zero_bound fun _ _ => X.single_index_compatible_with_zeta (dual_map_satisfies_property (single_finsupp_probabilistic_independence_bounds 0)) (holds_for_module_map_teichmuller _ 0)).central_element_preserves_divided_power c₂
  have fix : ∀ D i, units_to_order_iso ((X.coordinate_cell a).tor p D (r i)) • X.one_point_to_k y D i = X.one_point_to_k y D i := fun D i => by
    rw [one_point_to_k, factors_as_times_zeta, ← mul_smul, ← nested_aeval_evaluation_map, ← (c₂ D i).central_element_commutes_with_torus, mul_smul, coordinate_cell, torus_action_fixes_zeta_generator]
  have q₀ := (X.cofinite_transfer_yields_uniform_bound (eval_option_pl_u (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + y))).small_norm_equiv (X.coeff_map_add_witt_ring_over_predicate _ y).symm
  have h_compat_chain := single_index_add_compatible ((single_index_add_compatible y₀ h_uniform_bounded).central_element_preserves_divided_power c₁) (neg_index_preserves_relation q₀)
  rw [add_neg_cancel_comm] at h_compat_chain
  have s₁ := ((additive_index_combines_scalars q₀ h_compat_chain r).smul fun D i => units_to_order_iso ((X.coordinate_cell 0).tor p D (r i))⁻¹).symm
  have s₂ := (additive_index_combines_scalars y₀ h_uniform_bounded r).smul fun D i => units_to_order_iso ((X.coordinate_cell 0).tor p D (r i))⁻¹ * X.nested_aeval_evaluation_map (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a)) D i
  have s₃ := X.coeff_map_add_scalar_mul ((eval_option_pl_u (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a))).map fun x => (x.1, (fun i => (r i : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * x.2)) y
  rw [to_finsupp_map_mul, coeff_char_roundtrip, ← eval_mul_map_domain_module_map_teichmuller_2] at s₃
  refine ((X.coeff_map_add_witt_ring_over_predicate _ y).symm.smul _).trans (((equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_).trans s₁).trans
    (((equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_).trans s₂).trans ((equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_).trans s₃)))
  · rw [map_mul, mul_smul, map_inv]
    exact (inv_smul_smul _ _).symm
  · rw [mul_smul, ← mul_smul _ (X.nested_aeval_evaluation_map _ D i), ← (c₁ D i).central_element_commutes_with_torus, mul_smul]
  · rw [map_mul, mul_smul (units_to_order_iso _) (units_to_order_iso _), ← X.conjugation_by_torus_maps, mul_smul _ (units_to_order_iso _)]
    exact congrArg _ (congrArg _ (fix D i))
theorem coeff_map_elementary_add (hb : b ≠ 0) (hab : a ≠ b) (s : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    equiv_valuation_valuation_equivalence_properties p (fun D i => X.weight_function_sum_of_ratios a (single_finsupp_probabilistic_independence_bounds b) D (s i) • X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + y) D i)
      (X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + (char_coeff_map_range (single_element s * χ) (single_finsupp_probabilistic_independence_bounds b) + y))) := by
  classical
  let r : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := fun i => if h : s i = 0 then 1 else Units.mk0 _ h
  let ε : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun i => if s i = 0 then 0 else 1
  let g : ι → val_preserving_equiv_subgroup (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b))
  have hs : single_element ε * single_element (fun i => (r i : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = single_element s := by
    rw [single_element, single_element, MonoidAlgebra.single_mul_single, one_mul, single_element]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [ε, r, h]
  have hγ : ∀ D i, X.weight_function_sum_of_ratios a (single_finsupp_probabilistic_independence_bounds b) D (s i) =
      (units_to_order_iso ((X.coordinate_cell a).tor p D (r i)))⁻¹ * g i * units_to_order_iso ((X.coordinate_cell a).tor p D (r i)) := fun D i => by
    by_cases h : s i = 0 <;> simp [weight_function_sum_of_ratios, r, g, h]
  have hy' := eval_add_single_vanishes hab (single_element s * χ) hy
  set χ' := single_element (fun i => (r i : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * χ with hχ'
  have hc : eval_shift_hom a b (char_coeff_map_range χ' (single_finsupp_probabilistic_independence_bounds a) + y) = char_coeff_map_range χ' (single_finsupp_probabilistic_independence_bounds b) := by
    ext1 t
    rw [eval_shift_hom_apply, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, eval_apply_x, eval_apply_x, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := (X.coeff_map_unit_scaling ha χ hy r).smul fun _ i => g i
  have s₂ := X.coeff_equiv_coeff_map ((eval_option_pl_u (char_coeff_map_range χ' (single_finsupp_probabilistic_independence_bounds a) + y)).flatMap fun l => [l, (l.1 a • single_finsupp_probabilistic_independence_bounds b, ε * l.2)])
  rw [to_finsupp_flatMap_decompose, coeff_char_roundtrip, hc, ← eval_mul_map_domain_module_map_teichmuller_2, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := (s₁.trans ((equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => X.flat_map_scalar_mul_eq_smul_conditional ha hb hab s _ D i).trans s₂)).trans (X.coeff_map_unit_scaling ha χ hy' r).symm
  refine (equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_).trans ((s₃.smul fun D i => (units_to_order_iso ((X.coordinate_cell a).tor p D (r i)))⁻¹).trans
    (equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]
theorem coeff_map_elementary_add_inverse (hb : b ≠ 0) (hab : a ≠ b) (s : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    equiv_valuation_valuation_equivalence_properties p (fun D i => (X.weight_function_sum_of_ratios a (single_finsupp_probabilistic_independence_bounds b) D (s i))⁻¹ • X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + y) D i)
      (X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + (char_coeff_map_range (-(single_element s * χ)) (single_finsupp_probabilistic_independence_bounds b) + y))) := by
  have hy' := eval_add_single_vanishes hab (-(single_element s * χ)) hy
  have h := X.coeff_map_elementary_add ha χ hy' hb hab s
  rw [eval_neg_module_map_teichmuller, add_neg_cancel_left, ← eval_neg_module_map_teichmuller] at h
  exact (h.smul fun D i => (X.weight_function_sum_of_ratios a (single_finsupp_probabilistic_independence_bounds b) D (s i))⁻¹).symm.trans (equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => inv_smul_smul _ _)
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
