module
public import Proofs.power_bound_function
import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

theorem exists_good_column_elimination {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m m' : ℕ} (hx : jacobian_nondegeneracy_algebraic_independence_bounding T ρ x)
    (hρ : ∀ i ∉ T, bounded_height_number_field_structure m (ρ i)) (hex : bounded_algebraic_dependence m' fun t : T => x t) :
    ∃ s ∈ T, ∃ ρ' : ι → MvPolynomial ι ℤ, jacobian_nondegeneracy_algebraic_independence_bounding (T.erase s) ρ' x ∧
      (∀ i ∉ T.erase s, bounded_height_number_field_structure (max_with_power_bound m m') (ρ' i)) ∧ ∀ i ∉ T, ρ' i = ρ i := by
  obtain ⟨H, hH, h_second_component_16, h_remaining_13⟩ := hex
  have hsize : m' * (m' + 1) ≤ (m' + 1) ^ (m' + 1) := by
    rcases Nat.eq_zero_or_pos m' with rfl | hm
    · simp
    · calc m' * (m' + 1) ≤ (m' + 1) ^ 2 := by nlinarith
        _ ≤ (m' + 1) ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨H', s, h_exists_hom, h0, h1⟩ := h_second_component_16.exists_derivative_nonvanishing_factor hH h_remaining_13 hsize
  set P : MvPolynomial ι ℤ := rename Subtype.val H' with hP
  have hPx : aeval x P = 0 := by rw [hP, aeval_rename]; exact h0
  have hPs : aeval x (pderiv (s : ι) P) ≠ 0 := by
    rw [hP, pderiv_rename Subtype.val_injective, aeval_rename]; exact h1
  have hPl : ∀ l ∉ T, pderiv l P = 0 := by
    intro l hl
    refine pderiv_eq_zero_of_notMem_vars fun boolean_component_weight => hl ?_
    obtain ⟨t, -, rfl⟩ := mem_vars_rename Subtype.val H' boolean_component_weight
    exact t.2
  have hPb : bounded_height_number_field_structure ((m' + 1) ^ (m' + 1)) P := h_exists_hom.rename Subtype.val
  have h_mul_le_13 : (s : ι) ∉ T.erase s := Finset.notMem_erase _ _
  have update_unchanged : ∀ i ∉ T, Function.update ρ s P i = ρ i := fun i hi =>
    Function.update_of_ne (fun (h : i = s) => hi (h ▸ s.2)) _ _
  have hnotMem : ∀ i ∉ T.erase s, i ≠ (s : ι) → i ∉ T := fun i hi his hT =>
    hi (Finset.mem_erase.mpr ⟨his, hT⟩)
  refine ⟨s, s.2, Function.update ρ s P, ⟨fun i hi => ?_, fun v boolean_component_weight existence_of_differentiable_determinant_function => ?_⟩, fun i hi => ?_,
    update_unchanged⟩
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact hPx
    · rw [update_unchanged i (hnotMem i hi his)]; exact hx.1 i (hnotMem i hi his)
  · have hs0 : v s = 0 := by
      have h := existence_of_differentiable_determinant_function s h_mul_le_13
      rw [Function.update_self, Finset.sum_eq_single (s : ι)] at h
      · exact (mul_eq_zero.mp h).resolve_right hPs
      · intro l _ hl
        by_cases h_u_exists : l ∈ T
        · rw [boolean_component_weight l (Finset.mem_erase.mpr ⟨hl, h_u_exists⟩), zero_mul]
        · rw [hPl l h_u_exists, map_zero, mul_zero]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    refine hx.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hls : l = s
      · rw [hls]; exact hs0
      · exact boolean_component_weight l (Finset.mem_erase.mpr ⟨hls, hl⟩)
    · have h := existence_of_differentiable_determinant_function i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [update_unchanged i hi] at h
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact bounded_height_number_field_structure.mono (le_max_right _ _) hPb
    · rw [update_unchanged i (hnotMem i hi his)]
      exact bounded_height_number_field_structure.mono (le_max_left _ _) (hρ i (hnotMem i hi his))

end algebraic_independence_bounding

end valuation_height_bounds_4.derivations_and_power_series_independence
