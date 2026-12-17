import Proofs.iterated_ackermann_bound
import Proofs.height_bound_statements
import Proofs.minkowski_discriminant_bound

namespace bounded_height_framework.algebraic_number_theory_minkowski
open E E.hydra_growth_complexity_bounds V.algebraic_independence_bounding NumberField Module
open diophantine_approximation_height_bounds (sub_fin_succ)

section
variable {B : ℕ → ℕ} (hB : ∀ j, B j ≤ sub_fin_succ 8 (j + 180))
include hB

theorem busy_beaver_growth_bound (k : ℕ) : equiv_structure 6 (k + 20) 170 (approximation_teichmuller.equal_sums_powers_main.tower_base_function B k) := by
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → equiv_structure h (k + 20) 0 j := fun hj =>
    tower_bound_of_single_exp (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), B j ≤ 2 ^ 2 ^ sub_fin_succ 6 (k + 20 + 160) := fun j hj =>
    (hB j).trans (f_h_monotone 8 (by have := Finset.mem_range.1 hj; omega))
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have H_product_rule : equiv_structure 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show equiv_structure 6 (k + 20) 160 (2 ^ 2 ^ sub_fin_succ 6 (k + 20 + 160)) from le_rfl)).weight_dominate hsum
  exact ((((small le_rfl).pow_step (small (h := 5) le_rfl))).add H_product_rule).mono (by decide)

theorem busy_beaver_ackermann_bound (g : ℕ) : approximation_teichmuller.equal_sums_powers_main.tower_iterate B g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  refine (iterate_iterate_ack_bound (fun k => ?_) 7 g).trans (iterate_ack_bound_algebraic_independence_bounding 11 5 g)
  refine le_trans (busy_beaver_growth_bound hB k) (le_trans (helper_function_bounded_by_ack4 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := ack_lower_bound_exp (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega
end

theorem approximation_teichmuller.equal_sums_powers_main.all_height_bounds_conjunction_parametrized_height_bounds_3.mono {G G' : ℕ → ℕ} (h : approximation_teichmuller.equal_sums_powers_main.all_height_bounds_conjunction_parametrized_height_bounds_3 G) (le : ∀ g, G g ≤ G' g) :
    approximation_teichmuller.equal_sums_powers_main.all_height_bounds_conjunction_parametrized_height_bounds_3 G' := by
  have bounded : ∀ {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ}, main_estimates_and_descent (G g) H → main_estimates_and_descent (G' g) H := fun hH =>
    ⟨hH.1.trans (le _), hH.2.trans (Nat.pow_le_pow_right two_pos (le _))⟩
  have total_coefficient_gap : ∀ {σ F : Type} [CommRing F] {g : ℕ} {t : σ → F}, has_small_degree_annihilator (G g) t → has_small_degree_annihilator (G' g) t :=
    fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, bounded hH, h₁⟩
  have geometric_bound_sequence : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], height_error_bound (G g) F ≤ height_error_bound (G' g) F :=
    fun g F _ _ => (compute_bound_expression_properties F).2.1 _ _ (le g)
  have rel : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F],
      (finrank ℚ F : ℝ) * height_error_bound (G g) F ≤ finrank ℚ F * height_error_bound (G' g) F :=
    fun g F _ _ => mul_le_mul_of_nonneg_left (geometric_bound_sequence g F) (Nat.cast_nonneg _)
  obtain ⟨frames, iterated_derivation_evaluation, eval_sum_or_single, exists_derivation_on_quotient_by_principal_ideal, dominance_via_pointwise_bounds⟩ := h
  refine ⟨fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ x v h₃ => ?_, fun g σ ν B _ _ _ _ _ _ β ρ h₁ h₂ F _ _ x v h₃ => ?_,
    fun g n h₁ F _ _ x => ?_, fun g n N Φ h₁ h₂ h₃ h₄ F _ _ x h₅ h₆ => ?_,
    fun g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F _ _ y h₅ => ?_⟩
  · exact (frames g σ ν ρ h₁ h₂ F x v h₃).imp total_coefficient_gap fun h a b ha hb => (h a b ha hb).trans (add_le_add le_rfl (rel g F))
  · exact (iterated_derivation_evaluation g σ ν B β ρ h₁ h₂ F x v h₃).imp
      (fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, ⟨hH.1, hH.2.1.trans (le g), fun α => (hH.2.2 α).trans (le g)⟩, h₁⟩)
      fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (eval_sum_or_single g n h₁ F x).imp total_coefficient_gap fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (exists_derivation_on_quotient_by_principal_ideal g n N Φ h₁ h₂ h₃ h₄ F x h₅ h₆).imp
      (fun ⟨H, k, h₀, hk, hH, h₁⟩ => ⟨H, k, h₀, hk, bounded hH, h₁⟩) fun h => h.trans (rel g F)
  · exact (dominance_via_pointwise_bounds g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F y h₅).imp total_coefficient_gap fun h => h.trans (add_le_add le_rfl (geometric_bound_sequence g F))

end bounded_height_framework.algebraic_number_theory_minkowski
