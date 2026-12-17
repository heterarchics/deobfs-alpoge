module
public import Proofs.column_elimination_valuation

@[expose] public section

namespace valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem bounded_step_existence {ι F : Type} [Fintype ι] [Field F]
    [CharZero F] {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (w : ℕ → ℕ)
    (n : ℕ) :
    ∀ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), T.card = n → j + T.card ≤ T₀.card →
      T ⊆ T₀ → jacobian_nondegeneracy_algebraic_independence_bounding T ρ x → (∀ i ∉ T, bounded_height_number_field_structure ((bound_via_function w)^[j] m₀) (ρ i)) →
      (∀ i ∉ T₀, ρ i = ρ₀ i) →
      ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
        jacobian_nondegeneracy_algebraic_independence_bounding T ρ x ∧ (∀ i ∉ T, bounded_height_number_field_structure ((bound_via_function w)^[j] m₀) (ρ i)) ∧
        (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ bounded_algebraic_dependence (w ((bound_via_function w)^[j] m₀)) fun t : T => x t := by
  classical
  induction n with
  | zero =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : bounded_algebraic_dependence (w ((bound_via_function w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, -⟩ := exists_good_column_elimination hx hb hex
      rw [Finset.card_eq_zero] at hn
      simp [hn] at hs
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩
  | succ n ih =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : bounded_algebraic_dependence (w ((bound_via_function w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, ρ', hx', hb', h_one_le_rho⟩ := exists_good_column_elimination hx hb hex
      have hcard : (T.erase s).card = n := by rw [Finset.card_erase_of_mem hs]; omega
      refine ih (j + 1) (T.erase s) ρ' hcard (by omega) ((Finset.erase_subset s T).trans hT) hx'
        ?_ ?_
      · intro i hi
        rw [Function.iterate_succ_apply']
        exact hb' i hi
      · intro i hi
        rw [h_one_le_rho i fun h => hi (hT h), hρ i hi]
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩

theorem bounded_step_from_initial {ι F : Type} [Fintype ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ}
    (hx : jacobian_nondegeneracy_algebraic_independence_bounding T₀ ρ₀ x) (hρ : ∀ i ∉ T₀, bounded_height_number_field_structure m₀ (ρ₀ i)) (w : ℕ → ℕ) :
    ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
      jacobian_nondegeneracy_algebraic_independence_bounding T ρ x ∧ (∀ i ∉ T, bounded_height_number_field_structure ((bound_via_function w)^[j] m₀) (ρ i)) ∧
      (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ bounded_algebraic_dependence (w ((bound_via_function w)^[j] m₀)) fun t : T => x t :=
  bounded_step_existence w T₀.card 0 T₀ ρ₀ rfl (by simp) subset_rfl hx
    (by simpa using hρ) fun _ _ => rfl

end valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding
