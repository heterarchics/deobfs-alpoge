module

public import Proofs.weighted_list_product
public import Proofs.level_set_module_maps

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

section commutes_with_all_tovs
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def commutation_integrality_torus (N : filtration_pair M) (e : val_preserving_equiv_subgroup (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.map_algEndo (N.over_of_apply f)) = (e.1 S).map_algEndo (N.over_of_apply f)

namespace commutation_integrality_torus
variable {N : filtration_pair M} {e e' : val_preserving_equiv_subgroup (M.Sub Unit)}
theorem multiset_nil : commutation_integrality_torus N 1 := fun _ _ => rfl
theorem mul (h : commutation_integrality_torus N e) (h' : commutation_integrality_torus N e') : commutation_integrality_torus N (e * e') := fun f S => by
  change e.1 (e'.1 _) = (e.1 (e'.1 S)).map_algEndo _
  rw [h', h]
theorem finset_prod_x {l : List (val_preserving_equiv_subgroup (M.Sub Unit))} (h : ∀ e ∈ l, commutation_integrality_torus N e) : commutation_integrality_torus N l.prod :=
  List.prod_induction _ (fun _ _ => mul) multiset_nil h
theorem stdBasis_x {u : (weighted_family M)ˣ} (h : N.commutes_with_all_tovs u.1) : commutation_integrality_torus N (units_to_order_iso u) := fun f S => by
  change (S.map_algEndo _).map_algEndo u.1 = (S.map_algEndo u.1).map_algEndo _
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul, ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul, (h f).eq]
theorem commutation_preserves_relation (h : commutation_integrality_torus N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : good_shift_structure (N.over_of_apply f) x y c) :
    good_shift_structure (N.over_of_apply f) (e • x) (e • y) c := fun a => by
  rw [val_preserving_equiv_subgroup.smul_step_eq_step_div, val_preserving_equiv_subgroup.smul_step_eq_step_div, ← h]
  exact e.1.monotone (s a)
theorem central_element_commutes_with_torus (h : commutation_integrality_torus N e) (p D : ℕ) (t : Kˣ) : e * units_to_order_iso (N.tor p D t) = units_to_order_iso (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end commutation_integrality_torus

theorem uniformly_bounded_sequence.central_element_preserves_divided_power {N : filtration_pair M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : uniformly_bounded_sequence N p y) {e : ℕ → ι → val_preserving_equiv_subgroup (M.Sub Unit)}
    (he : ∀ D i, commutation_integrality_torus N (e D i)) : uniformly_bounded_sequence N p fun D i => e D i • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD i f hf hp => (he D i).commutation_preserves_relation (hD i f hf hp)⟩
end commutes_with_all_tovs

section valuation_pullback_relations
variable {p m : ℕ}
theorem divided_power_commutation_relation {k : ℕ →₀ ℤ} {a : ℕ} {u : finsupp_zmod_p_pow p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    level_set_preservation_module_map_teichmuller (elementary_row_equiv a u) k k := witt_vector_add_eq (mem_single_coordinate_iff.2 fun l hl => by
  by_cases hla : l = a
  · rw [hla, Finsupp.erase_same]
  · rw [Finsupp.erase_ne hla]
    exact not_not.1 fun hu => hl (h l hla hu))
theorem divided_power_product_decomposition {a : ℕ} (ha : a ≠ 0) {w : finsupp_zmod_p_pow p m} (hw : w 0 = 0) (u : finsupp_zmod_p_pow p m) :
    elementary_row_equiv a w * elementary_row_equiv 0 u = elementary_row_equiv 0 (u + u a • w.erase a) * elementary_row_equiv a w := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change (elementary_row_equiv a w).1 ((elementary_row_equiv 0 u).1 v) = (elementary_row_equiv 0 _).1 ((elementary_row_equiv a w).1 v)
  have h0 : (w.erase a) 0 = 0 := by rw [Finsupp.erase_ne ha.symm, hw]
  have h1 : (u a • w.erase a).erase 0 = u a • w.erase a :=
    Finsupp.erase_of_notMem_support (by simp [h0])
  simp only [elementary_row_equiv_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_ne ha, h0, Finsupp.erase_add, h1,
    smul_eq_mul, mul_zero, add_zero, add_smul, smul_add, mul_smul]
  abel
theorem dual_map_satisfies_property (v : finsupp_zmod_p_pow p m) : fg_or_eventually (to_subspace_family v) := Or.inl (Submodule.fg_span_singleton v)
theorem holds_for_module_map_teichmuller (k : ℕ →₀ ℤ) (a : ℕ) : diophantine_approximation_main_4 k (to_subspace_family (single_finsupp_probabilistic_independence_bounds a : finsupp_zmod_p_pow p m)) :=
  ghost_component_bound_of_le (c := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (Finsupp.single_mem_supported _ _ rfl))
end valuation_pullback_relations

variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
theorem fixed_point_implies_central {g : transfer_structure_congruence p m} {N : filtration_pair Ω} (h : X.busemann_linf_action g N = N) : commutation_integrality_torus N (X.a g) := fun f S => by
  change (X.act.hom g).app Unit _ = ((X.act.hom g).app Unit S).map_algEndo _
  rw [app_unit_commutes_with, N.map_commutes_with_tov (X.act.hom_is_group_hom g)]
  exact congrArg (fun N' : filtration_pair Ω => matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo (N'.over_of_apply f) _) h
theorem central_element_for_torus_twisted_divided_power {k : ℕ →₀ ℤ} {a : ℕ} {u : finsupp_zmod_p_pow p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    commutation_integrality_torus (X.cell_as_element_of_omega k) (X.indicator_nnreal_module_map_teichmuller a u D t) := by
  unfold indicator_nnreal_module_map_teichmuller
  split_ifs with ht
  · exact commutation_integrality_torus.multiset_nil
  · have hc : (X.cell_as_element_of_omega k).commutes_with_all_tovs ((X.coordinate_cell a).tor p D (Units.mk0 t ht)).1 := X.single_index_compatible_with_action _ _ _
    exact ((commutation_integrality_torus.stdBasis_x hc.mem_inv_x).mul (X.fixed_point_implies_central (X.action_maps_single_index (divided_power_commutation_relation h)))).mul (commutation_integrality_torus.stdBasis_x hc)
theorem central_element_for_multivariate_divided_power {k : ℕ →₀ ℤ} {𝔴 : indexed_weighted_list_type p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0) (D : ℕ) (i : ι) :
    commutation_integrality_torus (X.cell_as_element_of_omega k) (X.product_at_index_definition 𝔴 D i) := by
  refine commutation_integrality_torus.finset_prod_x fun e he => ?_
  simp only [indexed_weighted_list_type.at, List.map_map, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.central_element_for_torus_twisted_divided_power (h x hx) D _
theorem torus_action_fixes_zeta_generator (k : ℕ →₀ ℤ) (a D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    units_to_order_iso ((X.cell_as_element_of_omega k).tor p D t) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds a)) = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds a)) :=
  smul_eq_self_of_stab_all_steps fun c => filtration_pair.stab_lift (X.single_index_compatible_with_zeta (dual_map_satisfies_property _) (holds_for_module_map_teichmuller k a) c) _

theorem cons_decomposition_of_witt_ring_over_predicate_2 (x : finsupp_zmod_p_pow p m × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (𝔴 : indexed_weighted_list_type p m ι) (D : ℕ) (i : ι) :
    X.product_at_index_definition (x :: 𝔴) D i = X.indicator_nnreal_module_map_teichmuller 0 x.1 D (x.2 i) * X.product_at_index_definition 𝔴 D i := by simp [product_at_index_definition, prod_X_over_list, indexed_weighted_list_type.at]
theorem nil_decomposition_of (D : ℕ) (i : ι) : X.product_at_index_definition ([] : indexed_weighted_list_type p m ι) D i = 1 := rfl
theorem factors_as_times_zeta (𝔴 : indexed_weighted_list_type p m ι) (D : ℕ) (i : ι) : X.field_element_at_index_definition 𝔴 D i = X.product_at_index_definition 𝔴 D i • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) := rfl
theorem cons_decomposition_of_witt_ring_over_predicate_3 (x : finsupp_zmod_p_pow p m × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (𝔴 : indexed_weighted_list_type p m ι) (D : ℕ) (i : ι) :
    X.field_element_at_index_definition (x :: 𝔴) D i = X.indicator_nnreal_module_map_teichmuller 0 x.1 D (x.2 i) • X.field_element_at_index_definition 𝔴 D i := by rw [factors_as_times_zeta, cons_decomposition_of_witt_ring_over_predicate_2, mul_smul, factors_as_times_zeta]
theorem conjugation_by_torus_maps (𝔴 : indexed_weighted_list_type p m ι) (r : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (D : ℕ) (i : ι) :
    units_to_order_iso ((X.coordinate_cell 0).tor p D (r i))⁻¹ * X.product_at_index_definition 𝔴 D i * units_to_order_iso ((X.coordinate_cell 0).tor p D (r i)) =
      X.product_at_index_definition (𝔴.map fun x => (x.1, (fun i => (r i : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [nil_decomposition_of]
  | cons x 𝔴 ih =>
    rw [List.map_cons, cons_decomposition_of_witt_ring_over_predicate_2, cons_decomposition_of_witt_ring_over_predicate_2, ← ih]
    simp only [Pi.mul_apply]
    rw [← conjugation_element_torsion_action, map_inv]
    group
theorem commutation_of_a_and_divided_power {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) * X.indicator_nnreal_module_map_teichmuller 0 u D t = X.indicator_nnreal_module_map_teichmuller 0 (u + u a • single_finsupp_probabilistic_independence_bounds b) D t * X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) := by
  unfold indicator_nnreal_module_map_teichmuller
  split_ifs with ht
  · rw [mul_one, one_mul]
  have hc : commutation_integrality_torus (X.coordinate_cell 0) (X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b))) := X.fixed_point_implies_central (X.action_maps_single_index (divided_power_commutation_relation fun l _ hl => by
    obtain rfl : l = b := by
      by_contra h
      exact hl (Finsupp.single_eq_of_ne h)
    rw [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb]))
  have h₁ : Commute (X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b))) (units_to_order_iso ((X.coordinate_cell 0).tor p D (Units.mk0 t ht))) := hc.central_element_commutes_with_torus p D _
  have h₂ := congrArg X.a (divided_power_product_decomposition ha (w := single_finsupp_probabilistic_independence_bounds b) (Finsupp.single_eq_of_ne hb.symm) u)
  rw [map_mul, map_mul, Finsupp.erase_single_ne hab] at h₂
  rw [map_inv, ← mul_assoc, ← mul_assoc, h₁.inv_right.eq, mul_assoc _ (X.a _) (X.a _), h₂, mul_assoc, mul_assoc,
    h₁.eq]
  simp only [mul_assoc]
open Classical in
theorem flat_map_scalar_mul_eq_smul_conditional {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (𝔴 : indexed_weighted_list_type p m ι) (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b))) • X.field_element_at_index_definition 𝔴 D i =
      X.field_element_at_index_definition (𝔴.flatMap fun x => [x, (x.1 a • single_finsupp_probabilistic_independence_bounds b, (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, additive_char_nilpotent]
    split_ifs
    · exact one_smul _ _
    · rw [X.action_on_zeta_equiv _ (dual_map_satisfies_property _), equiv_map_commute, elementary_row_equiv_apply, Finsupp.single_eq_of_ne ha, zero_smul, add_zero]
  | cons x 𝔴 ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, cons_decomposition_of_witt_ring_over_predicate_3, cons_decomposition_of_witt_ring_over_predicate_3, cons_decomposition_of_witt_ring_over_predicate_3, ← ih]
    by_cases hs : s i = 0
    · simp [hs, conjugation_element_zero_t]
    · simp only [hs, ite_false, Pi.mul_apply, one_mul, ← mul_smul]
      rw [X.commutation_of_a_and_divided_power ha hb hab, conjugation_element_additive, mul_assoc]
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
