import Proofs.tower_height_recursive_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

theorem tower_height_at_least_one (k : ℕ) : 1 ≤ tower_height k := Nat.one_le_two_pow

def covering_system_property_hilbert_nullstellensatz_core (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) : Prop :=
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List problem_data, (∀ T ∈ 𝒯, T.problem_valid ∧ k < T.k ∧ T.k ≤ tower_height k) ∧
      ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
        (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * tower_height k : ℕ) : ℝ) ≤ J → diophantine_approximation_conditions s k ((Q + 1) * tower_height k) J z ρ u g τ γ →
        ∃ T ∈ 𝒯, ∃ y : T.V → T.ι → ℤ, T.Val Q J y ∧
          ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), T.k < p → T.k ≤ N → N ^ 3 ≤ p →
            T.rule_inequality p N y (fun v l => negation_vector (y v l) / J) → modular_vanishing_criterion n s k p z ρ u g τ γ

theorem covering_system_implies_tower_height_bound (h : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), covering_system_property_hilbert_nullstellensatz_core ι κ φ n s k) :
    cover_property_bounded_height_framework tower_height := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  obtain ⟨𝒯, hwf, chi_exists⟩ := h ι κ φ n s k h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  refine ⟨𝒯, fun T hT => ⟨(hwf T hT).1, (hwf T hT).2.2⟩, fun J₀ Q hH => ?_⟩
  intro J z ρ u g τ γ M left_kernel_of_one_minus_eps hz hρ hu hM rho_edge_bound
  have h_bound_ratio := tower_height_at_least_one k
  have h_j0_le_tower : J₀ ≤ (J₀ + Q + 1) * tower_height k := by
    have := Nat.le_mul_of_pos_right (J₀ + Q + 1) h_bound_ratio
    omega
  have h_mul_le_right_2 : (Q + 1) * tower_height k ≤ (J₀ + Q + 1) * tower_height k := Nat.mul_le_mul_right _ (by omega)
  have j_squared_eq_neg_one : (J₀ : ℝ) ≤ J := le_trans (by exact_mod_cast h_j0_le_tower) left_kernel_of_one_minus_eps
  have hbound_2 : (((Q + 1) * tower_height k : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast h_mul_le_right_2) left_kernel_of_one_minus_eps
  have j_nonneg : (0 : ℝ) ≤ J := le_trans (by positivity) hbound_2
  obtain ⟨T, hT, y, hV, hK⟩ := chi_exists Q J z ρ u g τ γ hbound_2 ⟨hz, hρ, hu⟩
  obtain ⟨_, h_length_bound_4, _⟩ := hwf T hT
  have neg_vec_le_tj : negation_vector M ≤ T.k * J :=
    le_trans rho_edge_bound (mul_le_mul_of_nonneg_right (by exact_mod_cast h_length_bound_4.le) j_nonneg)
  obtain ⟨p, hp, N, h_mem_filter_snd, h_cd_positive, hN, h_scaled_bound_7, hr⟩ := hH T hT J j_squared_eq_neg_one y hV M hM neg_vec_le_tj
  exact ⟨p, hp, h_mem_filter_snd, lt_trans h_length_bound_4 h_cd_positive, hK p N h_cd_positive hN h_scaled_bound_7 hr⟩

end bounded_height_framework.hilbert_nullstellensatz_core
