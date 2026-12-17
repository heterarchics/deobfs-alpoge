module

public import Proofs.gaussian_weighted_products
public import Proofs.equiv_group_action_support

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

section commutes_with_all_tovs
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def commutation_integrality_torus (N : filtration_pair M) (e : val_preserving_equiv_subgroup (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.sub_map_by_endomorphism (N.of_Over_pair f)) = (e.1 S).sub_map_by_endomorphism (N.of_Over_pair f)

namespace commutation_integrality_torus
variable {N : filtration_pair M} {e e' : val_preserving_equiv_subgroup (M.Sub Unit)}
theorem one_2 : commutation_integrality_torus N 1 :=
  fun _ _ => rfl
theorem mul (h : commutation_integrality_torus N e) (h' : commutation_integrality_torus N e') : commutation_integrality_torus N (e * e') :=
  fun f S => (congrArg e.1 (h' f S)).trans (h f _)
theorem height_prod_le {l : List (val_preserving_equiv_subgroup (M.Sub Unit))} (h : ∀ e ∈ l, commutation_integrality_torus N e) : commutation_integrality_torus N l.prod :=
  List.prod_induction _ (fun _ _ => mul) one_2 h
theorem lift_mul_invariance {u : (weighted_family M)ˣ} (h : N.commutes_with_all_tovs u.1) : commutation_integrality_torus N (units_to_order_iso_sub u) :=
  fun f S => by
    change (S.sub_map_by_endomorphism _).sub_map_by_endomorphism u.1 = (S.sub_map_by_endomorphism u.1).sub_map_by_endomorphism _
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul, (h f).eq]
theorem integral_scaling_preserves_relation (h : commutation_integrality_torus N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : good_shift_structure (N.of_Over_pair f) x y c) :
    good_shift_structure (N.of_Over_pair f) (e • x) (e • y) c :=
  fun a => by
    rw [val_preserving_equiv_subgroup.smul_step_eq_apply, val_preserving_equiv_subgroup.smul_step_eq_apply, ← h]
    exact e.1.monotone (s a)
theorem integral_commutes_with_tor (h : commutation_integrality_torus N e) (p D : ℕ) (t : Kˣ) :
    e * units_to_order_iso_sub (N.tor p D t) = units_to_order_iso_sub (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end commutation_integrality_torus

theorem eventually_bounded_family.integral_smul_preserves {N : filtration_pair M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : eventually_bounded_family N p y)
    {e : ℕ → ι → val_preserving_equiv_subgroup (M.Sub Unit)}
    (he : ∀ D i, commutation_integrality_torus N (e D i)) : eventually_bounded_family N p fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i f hf hp => (he D i).integral_scaling_preserves_relation (hD i f hf hp)
end commutes_with_all_tovs

section valuation_pullback_relations
variable {p m : ℕ}
theorem eq_module_map_teichmuller {k : ℕ →₀ ℤ} {a : ℕ} {u : localization_at_prime_derivation_existence_localization p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    level_set_preservation_module_map_teichmuller (unit_from_truncation a u) k k :=
  erase_relation (mem_single_support_iff.2 fun l hl => by
    by_cases e : l = a
    · rw [e, Finsupp.erase_same]
    · rw [Finsupp.erase_ne e]
      exact not_not.1 fun hu => hl (h l e hu))
theorem commutation {a : ℕ} (ha : a ≠ 0) {w : localization_at_prime_derivation_existence_localization p m} (hw : w 0 = 0) (u : localization_at_prime_derivation_existence_localization p m) :
    unit_from_truncation a w * unit_from_truncation 0 u = unit_from_truncation 0 (u + u a • w.erase a) * unit_from_truncation a w :=
  Subtype.ext (LinearEquiv.ext fun v => Finsupp.ext fun l => by
    change ((unit_from_truncation a w).1 ((unit_from_truncation 0 u).1 v)) l = ((unit_from_truncation 0 _).1 ((unit_from_truncation a w).1 v)) l
    simp only [elementary_row_equiv_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply, smul_eq_mul]
    split_ifs <;> simp_all <;> ring)
theorem satisfies_torus_zeta_congruence (v : localization_at_prime_derivation_existence_localization p m) : fg_or_eventually (closure_transfer_across_spans v) :=
  .inl (Submodule.fg_span_singleton _)
theorem has_property_module_map_teichmuller_3 (k : ℕ →₀ ℤ) (a : ℕ) : diophantine_approximation_main_3 k (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p m)) :=
  bounded_by_delta_implies_property ((Submodule.span_singleton_le_iff_mem _ _).2
    (mem_single_support_iff.2 fun l hl => Finsupp.single_eq_of_ne fun e => hl (by rw [e])))
end valuation_pullback_relations

variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
theorem fixed_point_implies_integral {g : transfer_structure_congruence p m} {N : filtration_pair Ω} (h : X.map_submodule_by_action g N = N) : commutation_integrality_torus N (X.a g) :=
  fun f S => by
    change (X.act.hom g).app Unit (S.sub_map_by_endomorphism _) = ((X.act.hom g).app Unit S).sub_map_by_endomorphism _
    rw [hom_app_unit_commutes_with_unit_action, N.hom_commutes_with (X.act.hom_is_group_hom g), show N.map (X.act.hom_is_group_hom g) = N from h]
theorem is_integral_witt_ring_over_predicate_2 {k : ℕ →₀ ℤ} {a : ℕ} {u : localization_at_prime_derivation_existence_localization p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a)
    (D : ℕ) (t : positive_valuation_set p) :
    commutation_integrality_torus (X.linear_map_from_multiset k) (X.indicator_nnreal_module_map_teichmuller a u D t) := by
  unfold indicator_nnreal_module_map_teichmuller
  split
  · exact commutation_integrality_torus.one_2
  · exact ((commutation_integrality_torus.lift_mul_invariance (X.single_index_compatible_with_action k _ _).action_preserves_membership).mul (X.fixed_point_implies_integral (X.equivariance_of_witt_ring_over_predicate_2 (eq_module_map_teichmuller h)))).mul
      (commutation_integrality_torus.lift_mul_invariance (X.single_index_compatible_with_action k _ _))
theorem is_integral_witt_ring_over_predicate_3 {k : ℕ →₀ ℤ} {𝔴 : indexed_list_type p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0)
    (D : ℕ) (i : ι) :
    commutation_integrality_torus (X.linear_map_from_multiset k) (X.product_at_index_definition 𝔴 D i) := by
  unfold product_at_index_definition eqv_scaling indexed_list_type.at
  refine commutation_integrality_torus.height_prod_le fun e he => ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.is_integral_witt_ring_over_predicate_2 (h x hx) D _
theorem torus_action_fixes_zeta_generator (k : ℕ →₀ ℤ) (a D : ℕ) (t : (positive_valuation_set p)ˣ) :
    units_to_order_iso_sub ((X.linear_map_from_multiset k).tor p D t) • X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a)) = X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a)) :=
  unit_action_trivial_on_full_stabilizer fun c => filtration_pair.stab_of_distinguished (X.unnamed_witt_ring_over_predicate (satisfies_torus_zeta_congruence _) (has_property_module_map_teichmuller_3 k a) c) _

theorem cons_decomposition_of_witt_ring_over_predicate_2 (x : localization_at_prime_derivation_existence_localization p m × (ι → positive_valuation_set p)) (𝔴 : indexed_list_type p m ι) (D : ℕ) (i : ι) :
    X.product_at_index_definition (x :: 𝔴) D i = X.indicator_nnreal_module_map_teichmuller 0 x.1 D (x.2 i) * X.product_at_index_definition 𝔴 D i := by simp [product_at_index_definition, eqv_scaling, indexed_list_type.at]
theorem factors_as_times_zeta (𝔴 : indexed_list_type p m ι) (D : ℕ) (i : ι) : X.lie_ideal_is_full 𝔴 D i = X.product_at_index_definition 𝔴 D i • X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0)) := rfl
theorem cons_decomposition_witt_ring_over_predicate (x : localization_at_prime_derivation_existence_localization p m × (ι → positive_valuation_set p)) (𝔴 : indexed_list_type p m ι) (D : ℕ) (i : ι) :
    X.lie_ideal_is_full (x :: 𝔴) D i = X.indicator_nnreal_module_map_teichmuller 0 x.1 D (x.2 i) • X.lie_ideal_is_full 𝔴 D i :=
  (by rw [factors_as_times_zeta, factors_as_times_zeta, cons_decomposition_of_witt_ring_over_predicate_2, mul_smul])
theorem conjugation_identity_witt_ring_over_predicate (𝔴 : indexed_list_type p m ι) (r : ι → (positive_valuation_set p)ˣ) (D : ℕ) (i : ι) :
    units_to_order_iso_sub ((X.coordinate_cell 0).tor p D (r i))⁻¹ * X.product_at_index_definition 𝔴 D i * units_to_order_iso_sub ((X.coordinate_cell 0).tor p D (r i)) =
      X.product_at_index_definition (𝔴.map fun x => (x.1, (fun i => (r i : positive_valuation_set p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [product_at_index_definition, eqv_scaling, indexed_list_type.at]
  | cons x 𝔴 ih =>
    simp only [List.map_cons, cons_decomposition_of_witt_ring_over_predicate_2, Pi.mul_apply]
    rw [← ih, ← tor_conj_wedge_action]
    simp only [map_inv, mul_assoc, mul_inv_cancel_left]
theorem commutation_of_X_a_and_X {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : localization_at_prime_derivation_existence_localization p m) (D : ℕ) (t : positive_valuation_set p) :
    X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) * X.indicator_nnreal_module_map_teichmuller 0 u D t = X.indicator_nnreal_module_map_teichmuller 0 (u + u a • single_finsupp_probabilistic_independence_bounds b) D t * X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) := by
  have hS : commutation_integrality_torus (X.coordinate_cell 0) (X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b))) := X.fixed_point_implies_integral (X.equivariance_of_witt_ring_over_predicate_2 (eq_module_map_teichmuller fun l _ hl => by
    have hlb : l = b := not_not.1 fun e => hl (Finsupp.single_eq_of_ne e)
    rw [hlb, Finsupp.single_eq_of_ne hb, Finsupp.single_eq_of_ne ha]))
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [zero_exponent, zero_exponent, mul_one, one_mul]
  have h1 := hS.integral_commutes_with_tor p D t⁻¹
  rw [map_inv] at h1
  have h_approx_cond_3 : X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) * X.a (unit_from_truncation 0 u) =
      X.a (unit_from_truncation 0 (u + u a • single_finsupp_probabilistic_independence_bounds b)) * X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) := by
    rw [← map_mul, ← map_mul, commutation ha (Finsupp.single_eq_of_ne hb.symm) u,
      Finsupp.erase_single_ne hab]
  rw [indicator_nnreal_module_map_teichmuller, indicator_nnreal_module_map_teichmuller, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
    ← mul_assoc, ← mul_assoc, h1]
  simp only [mul_assoc]
  rw [← mul_assoc (X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b))) (X.a (unit_from_truncation 0 u)), h_approx_cond_3]
  simp only [mul_assoc, hS.integral_commutes_with_tor p D t]
open Classical in
theorem flatMap_expansion_of_X {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → positive_valuation_set p) (𝔴 : indexed_list_type p m ι)
    (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b))) • X.lie_ideal_is_full 𝔴 D i =
      X.lie_ideal_is_full (𝔴.flatMap fun x => [x, (x.1 a • single_finsupp_probabilistic_independence_bounds b,
        (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, additive_char_empty_list_eval]
    split_ifs
    · exact one_smul _ _
    · rw [X.zeta_mul_action _ (satisfies_torus_zeta_congruence _), equivariant_torus_zeta_congruence, erase_fixes_other_single _ ha.symm]
  | cons x 𝔴 ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, cons_decomposition_witt_ring_over_predicate, ← ih, Pi.mul_apply]
    by_cases hs : s i = 0
    · simp only [hs, if_true, zero_mul, zero_exponent, one_smul]
    · simp only [hs, if_false, one_mul]
      conv_lhs => rw [smul_smul, X.commutation_of_X_a_and_X ha hb hab, X.additive_exponent, mul_smul, mul_smul]
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
