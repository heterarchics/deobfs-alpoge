import Mathlib
import Proofs.abc_approximation_bounds
import Proofs.zero_count_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_counting_estimates

open Metric

theorem existence_of_finite_zero_set {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ : ℝ) (obtain_laurent : ℂ) (hρ : 0 < ρ)
    (rank_bound_inequality_2 : ∀ a α, P a α → rank_bound_inequality μ κ ρ (fun z => c a z α) obtain_laurent) (hθ : 0 < scaled_length μ κ) :
    ∃ Z : Finset ℂ, obtain_laurent ∈ Z ∧ (∀ z ∈ Z, z ∈ ball obtain_laurent (scaled_length μ κ * ρ)) ∧
      (Z.card : ℝ) ≤ 1 + (Fintype.card (Σ a, J a) : ℝ) * μ ∧
      ∀ a α z, P a α → z ∈ ball obtain_laurent (scaled_length μ κ * ρ) → c a z α = 0 → z ∈ Z := by
  let sigma_family_sets : (Σ a, J a) → Set ℂ := fun x =>
    {z | z ∈ ball obtain_laurent (scaled_length μ κ * ρ) ∧ P x.1 x.2 ∧ c x.1 z x.2 = 0}
  have h_range_encard : ∀ x, (sigma_family_sets x).encard ≤ μ := by
    intro x
    by_cases hP : P x.1 x.2
    · have hsub : sigma_family_sets x ⊆ {z | z ∈ ball obtain_laurent (scaled_length μ κ * ρ) ∧ (fun z => c x.1 z x.2) z = 0} :=
        fun z hz => ⟨hz.1, hz.2.2⟩
      refine (Set.encard_le_encard hsub).trans ?_
      exact main_result_10 μ κ ρ _ obtain_laurent hρ (rank_bound_inequality_2 _ _ hP)
    · have : sigma_family_sets x = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hP hz.2.1
      rw [this, Set.encard_empty]
      simp
  have hfin : ∀ x, (sigma_family_sets x).Finite := fun x => Set.finite_of_encard_le_coe (h_range_encard x)
  refine ⟨insert obtain_laurent (Finset.univ.biUnion fun x => (hfin x).toFinset), Finset.mem_insert_self _ _,
    ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact mem_ball_self (mul_pos hθ hρ)
    · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.1 hz
      exact ((hfin x).mem_toFinset.1 hx).1
  · have hcard : ∀ x, (hfin x).toFinset.card ≤ μ := by
      intro x
      have h := h_range_encard x
      rw [(hfin x).encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    have h1 := Finset.card_insert_le obtain_laurent (Finset.univ.biUnion fun x => (hfin x).toFinset)
    have h2 : (Finset.univ.biUnion fun x => (hfin x).toFinset).card ≤
        Fintype.card (Σ a, J a) * μ := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ x, (hfin x).toFinset.card ≤ ∑ _x : (Σ a, J a), μ := Finset.sum_le_sum fun x _ => hcard x
        _ = Fintype.card (Σ a, J a) * μ := by simp
    have h3 : (insert obtain_laurent (Finset.univ.biUnion fun x => (hfin x).toFinset)).card ≤
        1 + Fintype.card (Σ a, J a) * μ := by omega
    exact_mod_cast h3
  · intro a α z hP hz h0
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨⟨a, α⟩, Finset.mem_univ _, (hfin _).mem_toFinset.2 ⟨hz, hP, h0⟩⟩)

theorem log_one_over_eta_ge_one {η : ℝ} (hη : 0 < η) (h_extra_58 : η ≤ 1 / 4) : 1 ≤ Real.log (1 / η) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h4 : 4 ≤ 1 / η := by
    rw [le_div_iff₀ hη]
    linarith
  linarith [Real.exp_one_lt_d9]

theorem inverse_square_ge_sixteen {r : ℝ} (hr : 0 < r) (h_r_le_r_pow4 : r ≤ 1 / 4) : 16 ≤ r⁻¹ ^ 2 := by
  have h4 : 4 ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hr]
    linarith
  nlinarith

end abc_analytic_foundation.A.abc_counting_estimates
