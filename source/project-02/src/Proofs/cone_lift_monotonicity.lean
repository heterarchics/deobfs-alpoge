import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace cone_lift_transfer_property

theorem evaluation_divisibility_monotone {g g' : ℕ} (h : g ≤ g') {ι L : Type} [CommRing L] {y : ι → L} {x : L}
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (bounded_poly_closure_properties_holds _ Unit g g' H H).1 h hb, he⟩

theorem monotone_in_order_parameter {L : Type} [Field L] [CharZero L] {n s s' : ℕ} {τ : Fin n → L}
    {O : ValuationSubring L} (h : s ≤ s') (hs : bounded_approximation_structure s τ O) : bounded_approximation_structure s' τ O := by
  obtain ⟨z, hz, log_height_upper_bound_height_bounds_and_monotonicity, hp⟩ := hs
  exact ⟨z, hz, fun i => evaluation_divisibility_monotone h (log_height_upper_bound_height_bounds_and_monotonicity i), hp⟩

theorem field_power_division_identity {L : Type} [Field L] (x a : L) (s : ℕ) :
    x / a ^ (2 * s + 2) = x / a ^ s * a⁻¹ ^ (s + 2) := by
  simp only [div_eq_mul_inv, inv_pow]
  rw [mul_assoc, ← mul_inv, ← pow_add]
  congr 3
  ring

theorem bound_by_exponential {G G' : ℕ → ℕ} (hL : Lift G G') (s : ℕ) : G (2 * s + 2) ≤ G' s := by
  have h1 : s + 1 ≤ G^[1] s := hL.1.iterate_growth_bound_growing_function_iteration_bounds 1 s
  have h2 : (s + 1) + (s + 1) ≤ G^[1 + 1] s := hL.1.c_plus_8_le_C h1 h1
  have h3 : 2 * s + 2 ≤ G^[1 + 1] s := by
    have : 2 * s + 2 = (s + 1) + (s + 1) := by ring
    rw [this]; exact h2
  exact hL.le (hL.1.iterate_bound_apply_g h3) (by norm_num)

end cone_lift_transfer_property

theorem cone_lift_transfer_property : cone_lift_transfer_1 := by
  intro h_remainder_25 G G' hL h_intro_120 h_weighted_homog_sum h_meromorphic_entries h_zero_locus_line s n X hs
  obtain ⟨-, hP⟩ := h_remainder_25 n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, weighted_monomial_function⟩ := hP s hs
  let C : reduction_axioms.transcendence_basis_structure d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hG : G (2 * s + 2) ≤ G' s := cone_lift_transfer_property.bound_by_exponential hL s
  have pair_weight_measure_pos : C.good_tuple_structure_truncated_gauge_approximation (2 * s + 2) C.y := ⟨weighted_monomial_function.1, fun i => by
    show bounded_dependence_with_constant _ (y ∘ T) _
    rw [hyT]; exact weighted_monomial_function.2 i⟩
  have hτ : C.τ = X.τ := hyT
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨H, hH, hB, hO⟩ := h_intro_120 (2 * s + 2) d C pair_weight_measure_pos
    rw [hτ] at hO
    exact ⟨H, hH, (bounded_poly_closure_properties_holds _ Unit _ _ H H).1 hG hB,
      fun O hc frame_derivative_formula x hx j => (hO O hc frame_derivative_formula).2 x hx j⟩
  · obtain ⟨N, e, he, homogeneous_submodule_as_span⟩ := h_weighted_homog_sum (2 * s + 2) d C pair_weight_measure_pos
    rw [hτ] at homogeneous_submodule_as_span
    refine ⟨N, e, ⟨he.1.trans hG, fun i => ?_⟩, fun x hx hinf => homogeneous_submodule_as_span x hx fun l O hO => ?_⟩
    · have h := cone_lift_transfer_property.evaluation_divisibility_monotone hG (he.2 i)
      rw [hτ] at h
      exact h
    · have hinv : (X.τ l)⁻¹ ∈ O := by
        have h := (hO 0).1.2 l
        simpa using h
      rw [cone_lift_transfer_property.field_power_division_identity]
      exact mul_mem (hinf l O hO) (pow_mem hinv _)
  · intro N w O hw
    have hw' : C.good_tuple_structure_truncated_gauge_approximation (2 * s + 2) w := ⟨hw.1.trans (by omega), fun i => by
      have h := cone_lift_transfer_property.evaluation_divisibility_monotone (by omega : s ≤ 2 * s + 2) (hw.2 i)
      rw [← hτ] at h
      exact h⟩
    refine ⟨fun hgen hc φ hφ => ?_, fun aeval_homogeneous_scaling_span_integrality_transcendence hl => ?_⟩
    · rw [← hτ] at hgen
      obtain ⟨O', h_coeff_eq_15, h2', h_g3_fixed⟩ := h_meromorphic_entries (2 * s + 2) d N C w φ O pair_weight_measure_pos hw' hgen hc hφ
      rw [hτ] at h_coeff_eq_15
      exact ⟨O', cone_lift_transfer_property.monotone_in_order_parameter hG h_coeff_eq_15, h2', h_g3_fixed⟩
    · have h_smooth_frac := cone_lift_transfer_property.monotone_in_order_parameter (by omega : s ≤ 2 * s + 2) aeval_homogeneous_scaling_span_integrality_transcendence
      rw [← hτ] at h_smooth_frac
      obtain ⟨a, ha, hab, hc⟩ := h_zero_locus_line (2 * s + 2) d N C w O pair_weight_measure_pos hw' h_smooth_frac hl
      exact ⟨a, ha, fun i => (hab i).trans (Nat.pow_le_pow_right (by norm_num) hG), hc⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
