module

public import Proofs.lattice_approximation_bound
public import Proofs.height_shift_inequality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.weight_and_locality_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem weight_triangle_inequality_weight_and_locality_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (x y : w.A.M.F) : norm_from_origin x ≤ norm_from_origin y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0]

theorem loc_composed_with_map {Γ Δ : Type} {Z : product_finite_type → Γ} (h : Loc Z) (f : Γ → Δ) : Loc fun o => f (Z o) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, ?_⟩
  intro x y hxy
  exact congrArg f (hI hxy)

theorem loc_composed_measurable {Γ Δ : Type} (Z : product_finite_type → Γ) (f : Γ → Δ) : measurable_wrt (fun o => f (Z o)) Z :=
  fun o o' h => by simp only [h]

theorem loc_scaled_composition_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ : Type} {Z : product_finite_type → Γ} (h : Loc Z) (f : Γ → Δ) (t : ℝ≥0) :
    stabilizer_of_coloring Z (t • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => f (Z o)) :=
  (fixed_set_of_cocycle_nonempty_closed Z).1.smul t _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (loc_composed_with_map h f)) (loc_composed_measurable Z f))

theorem sum_delta_bound {k : ℕ} (δ n : Fin (k + 1) → ℝ) {σ' ε T lo : ℝ} (hσ : 0 ≤ σ') (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (h_lo_nonneg_2 : 0 ≤ lo) (hlo : 4 * lo ≤ k * σ') (h1 : ∀ u : Fin k, δ u.castSucc = 1 + 3 * σ' * ε)
    (h2 : δ (Fin.last k) = 1 + 4 * lo * ε) (hn1 : ∀ u : Fin k, n u.castSucc ≤ δ u.castSucc + 2 * σ' * T)
    (hn2 : n (Fin.last k) ≤ δ (Fin.last k) + 2 * lo * T) :
    ∑ u, δ u ≤ ((k + 1 : ℕ) : ℝ) + 4 * k * σ' * ε ∧ ∑ u, n u ≤ ∑ u, δ u + 3 * k * σ' * T := by
  have h_delta_eq : ∑ u, δ u = k * (1 + 3 * σ' * ε) + (1 + 4 * lo * ε) := by
    rw [Fin.sum_univ_castSucc, h2]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have en : ∑ u, n u ≤ ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) + (δ (Fin.last k) + 2 * lo * T) := by
    rw [Fin.sum_univ_castSucc]
    exact add_le_add (Finset.sum_le_sum fun u _ => hn1 u) hn2
  have h_sum_eq_4 : ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) = k * (1 + 3 * σ' * ε) + k * (2 * σ' * T) := by
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have scaled_lo_bound : 4 * lo * ε ≤ k * σ' * ε := mul_le_mul_of_nonneg_right hlo hε
  have h_beta_bound_2 : 2 * lo * T ≤ k * σ' * T := by nlinarith
  push_cast
  constructor
  · rw [h_delta_eq]; nlinarith
  · rw [h_sum_eq_4, h2] at en
    rw [h_delta_eq]
    nlinarith

end spectral_character_approximation.global_zeta_properties.weight_and_locality_bounds
