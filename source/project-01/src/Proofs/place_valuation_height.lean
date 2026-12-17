import Proofs.height_place_inequality_bounds
import Proofs.height_product_formula

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework_2.witt_vector_valuation_filtration.product_formula_2.valuation_transfer_main
open diophantine_approximation_height_bounds (ht)

private theorem infinite_place_valuation_bound_witt_vector_valuation_filtration_3 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι}
    {κ₁ : FinitePlace F → monomial_kind ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (infinite_place_coefficient_data v).e l → v (x l) ≤ 1) ∧ ((infinite_place_coefficient_data v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact absolute_value_sign_from_power_bounds v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem finite_place_valuation_bound_witt_vector_valuation_filtration_3 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι}
    {κ₁ : FinitePlace F → monomial_kind ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact absolute_value_sign_from_power_bounds w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact absolute_value_sign_from_power_bounds w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem log_height_eq_degree_times_height_witt_vector_valuation_filtration_3 {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem place_height_inequality_holds : place_height_inequality := by
  intro F ι φ _ _ _ _ K D W x J u infinite_place_coefficient_data κ₁ S sh a b l₁ e t hx hK ha hb
  have key := height_shift_by_exponent (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using infinite_place_valuation_bound_witt_vector_valuation_filtration_3 hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using finite_place_valuation_bound_witt_vector_valuation_filtration_3 hx hK w l₁)
  rw [key, log_height_eq_degree_times_height_witt_vector_valuation_filtration_3]
  exact le_of_eq (by ring)

end bounded_height_framework_2.witt_vector_valuation_filtration
