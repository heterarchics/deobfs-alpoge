module
public import Proofs.sieve_truncated_sequence
import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.finite_probability_expectation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {Γ Δ : Type}

open Classical in
theorem indicator_expectation_fintype [Fintype Γ] (A : Finset Γ) :
    (𝔼 x : Γ, if x ∈ A then (1 : ℝ) else 0) = A.card / Fintype.card Γ := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  simp

open Classical in
theorem probability_membership_fintype [Fintype Γ] {E : saturation_set → Γ} (hE : proper_analytic_action_data E) (A : Finset Γ) :
    probability_x (fun o => E o ∈ A) = A.card / Fintype.card Γ := by
  rw [modular_update_probability.uniform_probability_expectation hE]
  convert indicator_expectation_fintype A

open Classical in
theorem expectation_indicator_pair_eq_product [Fintype Γ] [Fintype Δ] {E : saturation_set → Γ} (hE : proper_analytic_action_data E) (A : Set (Γ × Δ)) :
    (𝔼 c : Δ, probability_x fun o => (E o, c) ∈ A) = 𝔼 x : Γ × Δ, if x ∈ A then (1 : ℝ) else 0 := by
  have key : ∀ c : Δ, (probability_x fun o => (E o, c) ∈ A) = 𝔼 g : Γ, if (g, c) ∈ A then (1 : ℝ) else 0 := fun c => by
    convert modular_update_probability.uniform_probability_expectation hE (fun g => (g, c) ∈ A)
  simp_rw [key]
  rw [Finset.expect_comm, ← Finset.univ_product_univ, Finset.expect_product]

open Classical in
theorem existence_of_approximate_second_coordinate [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ]
    {V : saturation_set → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (analyticity_hyp_2 : ∀ A : Finset (Γ × Δ), probability_x (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : saturation_set → Γ} (h_box_reduction : proper_analytic_action_data Ê) (h₀ : probability_x (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : saturation_set → Δ, proper_analytic_action_data (pair_height_add Ê Z) ∧ probability_x (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ := by
  have hV2 : Loc fun o => (V o).2 := modular_update_probability.loc_pair_fst_snd hV hV (fun a _ => a.2)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, hi, kernel_nonzero⟩ := modular_update_probability.exists_independent_complement_rename (Z := Ê) (V := fun o => (V o).2) h_box_reduction.1 hV2
    (τ := τ + τ₀) (by
      intro A
      have h1 : probability_x (fun o => (Ê o, (V o).2) ∈ A) ≤ probability_x (fun o => V o ∈ A) +
          probability_x (fun o => (Ê o, (V o).2) ≠ V o) := modular_update_probability.prob_coupling_bound (fun o => (Ê o, (V o).2)) V (· ∈ A)
      have h2 : (probability_x fun o => (Ê o, (V o).2) ≠ V o) = probability_x fun o => Ê o ≠ (V o).1 :=
        modular_update_probability.probability_congr fun o => by simp [Prod.ext_iff]
      have h3 : (probability_x fun o => V o ∈ A) ≤ A.toFinset.card / Fintype.card (Γ × Δ) + τ := by
        have := analyticity_hyp_2 A.toFinset
        simpa using this
      have h4 : (𝔼 c : Δ, probability_x fun o => (Ê o, c) ∈ A) = A.toFinset.card / Fintype.card (Γ × Δ) := by
        rw [expectation_indicator_pair_eq_product h_box_reduction A, ← indicator_expectation_fintype A.toFinset]
        refine Finset.expect_congr rfl fun x _ => ?_
        simp [Set.mem_toFinset]
      linarith)
  exact ⟨Z, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_box_reduction, one_point_weighted_sum_probabilistic_independence_bounds, hi.symm⟩, kernel_nonzero⟩

open Classical in
theorem injective_map_image_bound {α : Type} [Fintype α] [Fintype Γ] {T : saturation_set → α} (hT : proper_analytic_action_data T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    probability_x (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + probability_x (fun o => T o ∉ G) := by
  set S : Finset α := Finset.univ.filter fun a => φ a ∈ A ∧ a ∈ G with hS
  have h1 : probability_x (fun o => φ (T o) ∈ A) ≤ probability_x (fun o => T o ∈ S) + probability_x (fun o => T o ∉ G) :=
    modular_update_probability.measure_subadditivity_union fun o hB hC hA => hB (by simp [hS, hA, not_not.1 hC])
  have h2 : probability_x (fun o => T o ∈ S) = S.card / Fintype.card α := probability_membership_fintype hT S
  have h3 : S.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro a ha
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at ha ⊢
      exact ha.1
    · intro a ha b hb e
      simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hφ ha.2 hb.2 e
  have h4 : (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card Γ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | h0
    · have hA : A.card = 0 := by
        have := A.card_le_univ
        omega
      have hS0 : S.card = 0 := by omega
      simp [hS0, hA]
    · calc (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card α :=
            div_le_div_of_nonneg_right (by exact_mod_cast h3) (by positivity)
        _ ≤ A.card / Fintype.card Γ :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h0) (by exact_mod_cast hc)
  linarith

end additive_combinatorics_sieve.finite_probability_expectation
