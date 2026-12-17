module
public import Proofs.valuation_height_framework
import Proofs.product_formula_instance
import Proofs.degree_bound_growth_iterate
import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (property_monotone_degree_transcendence_basis_existence_3_3 field_val_agrees_with_phi valuation_val_mul)

namespace valuation_basic_properties

theorem bound_monotone_down {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main c) = 1) : w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial_as_positive_nat_valuation_wronskian_derivation_main c = factorial_as_positive_nat_valuation_wronskian_derivation_main a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (product_formula_axioms_instance_valuation_wronskian_derivation_main F).2.1 w
  rw [he, (hl (factorial_as_positive_nat_valuation_wronskian_derivation_main a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (factorial_as_positive_nat_valuation_wronskian_derivation_main a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem valuation_one_is_one_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 1 = 1 := by
  rw [field_val_agrees_with_phi z z.A.one_mem]
  exact map_one z.φ

theorem valuation_zero_is_zero_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  rw [field_val_agrees_with_phi z z.A.zero_mem]
  exact map_zero z.φ

theorem valuation_unit_contradiction {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : O.valuation x ≤ 1) (h2 : O.valuation x⁻¹ < 1) : False := by
  have h := (mul_le_of_le_one_left' h1 : O.valuation x * O.valuation x⁻¹ ≤ O.valuation x⁻¹)
  rw [← map_mul, mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ (h.trans_lt h2)

end valuation_basic_properties

open valuation_basic_properties in
theorem lift_preserves_valuation_subring_existence : valuation_basic_properties := by
  classical
  intro G G' h_inj_result hL hC wronskian_vanishing_membership E g F _ _ z w hcard hz hw
  have hG := h_inj_result.1
  set g₀ := G g
  have h_g_le_g0 : g ≤ g₀ := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g
  have h_g_le_g : g₀ ≤ G' g := h_inj_result.le (i := 1) le_rfl (by norm_num)
  have hτ : Fintype.card E.τ ≤ g₀ := hcard.trans h_g_le_g0
  obtain ⟨h_finite_2, hSc⟩ := hC E g₀ hτ
  let S : Set E.K := {f | bounded_dependence_with_constant g₀ E.y f}
  have : Fintype S := h_finite_2.fintype
  have h_card_sum_2 : Fintype.card S ≤ G g₀ := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  set g₁ := G^[2] g
  have h_growth_rate_2 : G g₀ ≤ g₁ := le_rfl
  have h_g_mono : g₀ ≤ g₁ := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g₀
  have g1_le_gprime : g₁ ≤ G' g := h_inj_result.le (i := 2) le_rfl (by norm_num)
  have h_iterate_le_3 : G g₁ ≤ G' g := h_inj_result.le (i := 3) (Function.iterate_succ_apply' G 2 g).ge (by norm_num)
  let α := {f : S // w (z.val f) ≤ 1}
  let β := {f : S // w (z.val f) < 1}
  let a : α → E.K := fun f => f.1.1
  let b : β → E.K := fun f => f.1.1
  have hFa : E.good_tuple_structure_truncated_gauge_approximation g₁ a :=
    ⟨hτ.trans h_g_mono, (Fintype.card_subtype_le _).trans (h_card_sum_2.trans h_growth_rate_2), fun f => property_monotone_degree_transcendence_basis_existence_3_3 h_g_mono f.1.2⟩
  have h_norm_bound_2 : E.good_tuple_structure_truncated_gauge_approximation g₁ b :=
    ⟨hτ.trans h_g_mono, (Fintype.card_subtype_le _).trans (h_card_sum_2.trans h_growth_rate_2), fun f => property_monotone_degree_transcendence_basis_existence_3_3 h_g_mono f.1.2⟩
  have hgen : exponent_bound_membership (G g₁) E.y z := fun f hf => hz f (property_monotone_degree_transcendence_basis_existence_3_3 h_iterate_le_3 hf)
  have hw₁ : theory_with_continuous_lub.bound (.inr w) (factorial_as_positive_nat_valuation_wronskian_derivation_main g₁) = 1 := bound_monotone_down _ g1_le_gprime hw
  have hw₂ : theory_with_continuous_lub.bound (.inr w) (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g₁)) = 1 := bound_monotone_down _ h_iterate_le_3 hw
  obtain ⟨O, rationals_in_val_subring, h_witness_51⟩ : ∃ O : ValuationSubring E.K, rationals_and_elements_in_valuation_subring O a ∧ ∀ j, O.valuation (b j) < 1 := by
    by_contra hno
    push_neg at hno
    obtain ⟨j, hj⟩ := wronskian_vanishing_membership E g₁ α β a b hFa h_norm_bound_2 hno F z (.inr w) hgen fun i => by
      rw [hw₁]
      exact i.2
    rw [hw₂, one_mul] at hj
    exact not_lt.mpr hj j.2
  refine ⟨O, rationals_in_val_subring.1, fun x hx => ?_⟩
  have hx₀ : bounded_dependence_with_constant g₀ E.y x := property_monotone_degree_transcendence_basis_existence_3_3 h_g_le_g0 hx
  have hxi : bounded_dependence_with_constant g₀ E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x (property_monotone_degree_transcendence_basis_existence_3_3 h_g_le_g hx₀)
  have inv_x_in_z_a : x⁻¹ ∈ z.A := hz _ (property_monotone_degree_transcendence_basis_existence_3_3 h_g_le_g hxi)
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← valuation_val_mul z hxA inv_x_in_z_a, mul_inv_cancel₀ h0, valuation_one_is_one_height_bound_algebraic_independence]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have h_z_nonzero : w (z.val 0) = 0 := by rw [valuation_zero_is_zero_height_bound_algebraic_independence, map_zero]
  have intermediate_field_element_is_algebraic : w (z.val x) ≤ 1 → x ∈ O := fun h => rationals_in_val_subring.2 ⟨⟨x, hx₀⟩, h⟩
  have h_teichmuller_lift : w (z.val x) < 1 → O.valuation x < 1 := fun h => h_witness_51 ⟨⟨x, hx₀⟩, h⟩
  have h_inv_in_o : w (z.val x⁻¹) ≤ 1 → x⁻¹ ∈ O := fun h => rationals_in_val_subring.2 ⟨⟨x⁻¹, hxi⟩, h⟩
  have h_surjective_3 : w (z.val x⁻¹) < 1 → O.valuation x⁻¹ < 1 := fun h => h_witness_51 ⟨⟨x⁻¹, hxi⟩, h⟩
  refine ⟨⟨fun h_x_ne_zero => ?_, intermediate_field_element_is_algebraic⟩, ⟨fun boolean_component_weight => ?_, h_teichmuller_lift⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_z_nonzero] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact valuation_unit_contradiction O h0 ((O.valuation_le_one_iff x).mpr h_x_ne_zero) (h_surjective_3 hlt)
  · by_contra independent_on_Z
    push_neg at independent_on_Z
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_z_nonzero] at independent_on_Z
      exact absurd independent_on_Z (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ independent_on_Z
    exact valuation_unit_contradiction O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr (h_inv_in_o hle)) (by rwa [inv_inv])

end bounded_height_framework.height_bound_valuation_framework
