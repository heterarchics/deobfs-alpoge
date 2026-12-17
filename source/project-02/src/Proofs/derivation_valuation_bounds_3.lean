import Proofs.valuation_derivation_data

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

namespace height_monotonicity_and_roots
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem le {O : ValuationSubring L} {d : Derivation K L L} {κ a a' : L} (drop_first_var_aeval : κ ≠ 0)
    (h : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (ha : O.valuation (d a) = O.valuation κ)
    (h' : O.valuation a' < 1) : O.valuation a' ≤ O.valuation a := by
  by_contra n
  rw [not_le] at n
  have p : 0 < O.valuation a' := zero_le.trans_lt n
  have a0 : a' ≠ 0 := fun e => by simp [e] at p
  have conditional_select : 0 < O.valuation κ := (Valuation.pos_iff _).2 drop_first_var_aeval
  have hw : O.valuation (a / a') < 1 := by rwa [map_div₀, div_lt_one₀ p]
  have small : ∀ x y : L, O.valuation x < 1 → O.valuation y < 1 → O.valuation (x • d y) < O.valuation κ := by
    intro x y hx hy
    rw [smul_eq_mul, map_mul]
    exact (mul_le_mul_right (h y ((O.valuation_le_one_iff y).1 hy.le)) _).trans_lt (mul_lt_of_lt_one_left conditional_select hx)
  have e : d a = a' • d (a / a') + (a / a') • d a' := by rw [← d.leibniz, mul_div_cancel₀ _ a0]
  exact (e ▸ ha).not_lt (Valuation.map_add_lt _ (small _ _ h' hw) (small _ _ hw h'))

theorem T_r_determine_point {O : ValuationSubring L} {d : Derivation K L L} {κ κ' a a' : L} (drop_first_var_aeval : κ / a ≠ 0) (m : a ∈ O) (m' : a' ∈ O)
    (h₁ : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (h₂ : ∃ f ∈ O, O.valuation (d f) = O.valuation κ)
    (h₃ : O.valuation a < 1 → O.valuation (d a) = O.valuation κ)
    (h₁' : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ') (h₂' : ∃ f ∈ O, O.valuation (d f) = O.valuation κ')
    (h₃' : O.valuation a' < 1 → O.valuation (d a') = O.valuation κ') (i : O.valuation a < 1 ↔ O.valuation a' < 1) :
    O.valuation (κ / a) = O.valuation (κ' / a') := by
  obtain ⟨f, hf, e⟩ := h₂
  obtain ⟨f', hf', e'⟩ := h₂'
  have eval2_hom_from_base : O.valuation κ = O.valuation κ' := le_antisymm (e ▸ h₁' f hf) (e' ▸ h₁ f' hf')
  have ceiling_quotient_formula := (div_ne_zero_iff.1 drop_first_var_aeval).1
  rw [map_div₀, map_div₀, eval2_hom_from_base]
  congr 1
  by_cases c : O.valuation a < 1
  · exact le_antisymm (le ceiling_quotient_formula h₁ ((h₃' (i.1 c)).trans eval2_hom_from_base.symm) c) (le ceiling_quotient_formula h₁ (h₃ c) (i.1 c))
  · rw [((O.valuation_le_one_iff a).2 m).antisymm (not_lt.1 c),
      ((O.valuation_le_one_iff a').2 m').antisymm (not_lt.1 (mt i.2 c))]

theorem hahn_derivative_as_derivation [CharZero K] (C : smooth_proper_integral_curve K) : ∃ d : Derivation K C.field C.field, d ≠ 0 := by
  obtain ⟨-, ⟨t, ht⟩, h⟩ := pole_instance.conjecture_main_props K C.field (pole_instance.valuation_local_props K C).1
  have n : D K C.field t ≠ 0 := fun e => one_ne_zero (α := C.field) ((h t ht).1 (by simp [e]))
  rw [Ne, ← Module.forall_dual_apply_eq_zero_iff C.field, not_forall] at n
  obtain ⟨l, hl⟩ := n
  exact ⟨LinearMap.compDer l (D K C.field), fun e => hl (Derivation.congr_fun e t)⟩

theorem map_ne_x {E : Type} [Field E] {σ : E →+* K} {n : ℕ} {a : Fin n → E} (h : σ ∘ a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h (funext fun _ => map_zero σ)

end height_monotonicity_and_roots
open height_monotonicity_and_roots

theorem prop_level_13_implies_weighted_family_ultraproduct_valuation_hierarchy (h : level12_prop_structure) : weighted_family := by
  intro Φ Φ' g m _
  obtain ⟨N, hN⟩ := h.h_bounded_height_7 Φ Φ'
  obtain ⟨c, hc⟩ := h.measure_minkowski_2 Φ.k Φ'.k N Φ.pos Φ'.pos
  refine ⟨c, fun F _ _ P w w' _ hw hw' => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨⟨C, p, hp⟩, -⟩ := pole_instance.base_change_compatibility_condition_holds F K P.C
  obtain ⟨x, hx⟩ : ∃ x : C.pointed_stalk_hom, p x.sequence_term = P.x.sequence_term := ⟨_, admissible_curve_pullback_valuation.pullback_lift_projection hp P.x⟩
  obtain ⟨t, i, hi, morphism_evaluation_at_points, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.good_config_one_point_action Φ m F K P w C p x hw hp hx
  obtain ⟨t', i', hi', hZ', E', _, _, σ', a', b', ha', hb', rfl⟩ := h.good_config_one_point_action Φ' m F K P w' C p x hw' hp hx
  obtain ⟨d, hd⟩ := hahn_derivative_as_derivation C
  have off : x.sequence_term ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  obtain ⟨S, hq, hS⟩ := h.derivation_bound_4 Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (morphism_evaluation_at_points ▸ e))
  obtain ⟨S', hq', hS'⟩ := h.derivation_bound_4 Φ' K ⟨C, t', i', hi'⟩ x d hd (fun e => off (hZ' ▸ e))
  have both : ∀ O : ValuationSubring C.field, Over K O → S.Le S' O ∧ S'.Le S O := fun O hO => by
    obtain ⟨-, e, he⟩ := pole_instance.valuation_local_props K C
    obtain ⟨z, hz⟩ := e.surjective ⟨O, hO⟩
    have hz' : O.toSubring = stalk_image_subring z := by rw [← (he z).1, hz]
    obtain ⟨κ, α, m₁, s, h₁, h₂, h₃, h₄⟩ := hS z O hz'
    obtain ⟨κ', α', m₁', s', h₁', h₂', h₃', witness_6⟩ := hS' z O hz'
    have e := T_r_determine_point s.1 m₁ m₁' h₁ h₂ h₃ h₁' h₂' h₃' (h₄.trans ((Set.ext_iff.1 (morphism_evaluation_at_points.trans hZ'.symm) z).trans witness_6.symm))
    exact ⟨((h.model_bounded_3 _ O _ _ _ _ _ _ Φ.pos S.nonzero_condition_2 s).2 _ _ _ _ _ _ Φ'.pos S'.nonzero_condition_2 s').2 e.le,
      ((h.model_bounded_3 _ O _ _ _ _ _ _ Φ'.pos S'.nonzero_condition_2 s').2 _ _ _ _ _ _ Φ.pos S.nonzero_condition_2 s).2 e.ge⟩
  have all := hN K C.field d S S' (hq ▸ (implies_conclusion_h_statement pole_instance _ K ⟨C, t, i, hi⟩).1.2.1)
    (hq' ▸ (implies_conclusion_h_statement pole_instance _ K ⟨C, t', i', hi'⟩).1.2.1) fun O hO => (both O hO).1
  obtain ⟨e, he⟩ := pole_instance.opaque_main_result_conclusion K C
  obtain ⟨r₁, r₂⟩ := h.derivation_coefficient_conditions Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (he x) ha hb
  obtain ⟨r₃, r₄⟩ := h.derivation_coefficient_conditions Φ' K ⟨C, t', i', hi'⟩ x d S' _ _ _ hq' (he x) ha' hb'
  obtain ⟨l, relative_measure_of_cell_submodule, hl⟩ := h.main_estimate_prop K C.field _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ (e x).2 r₁ r₂ r₃ r₄ (both _ (e x).2.1).1
    (both _ (e x).2.1).2 all
  exact hc K E E' σ σ' _ _ _ _ a b a' b' l (map_ne_x ha.1) (map_ne_x hb.1) (map_ne_x ha'.1) (map_ne_x hb'.1) relative_measure_of_cell_submodule hl

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
