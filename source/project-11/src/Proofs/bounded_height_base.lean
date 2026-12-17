import Proofs.index_type_convenience

section

noncomputable section
namespace bounded_height_framework
open height_bound_monomial_system

def oracle_property (combined_degree_bound_bounded_height_framework : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ combined_degree_bound_bounded_height_framework k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → witt_vector_submodule_bounds (ι × Fin d) (κ × Fin d) Unit n s (combined_degree_bound_bounded_height_framework k) J₀ Q →
    number_field_smoothness d ι κ n s k J₀ ((Q + 1) * combined_degree_bound_bounded_height_framework k)

theorem lower_bounds_bounded_height_framework {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (index_type_convenience r) ≤ threshold_k d r s l m κ ∧ 7 ≤ threshold_k d r s l m κ ∧ d + 1 ≤ threshold_k d r s l m κ ∧ m + 1 ≤ threshold_k d r s l m κ := by
  have h1 : m + 1 ≤ spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1) := by
    have : m + 1 ≤ spectral_decomposition_core m := by unfold spectral_decomposition_core; nlinarith
    nlinarith [Nat.zero_le (exists_renaming_subgroup d κ (d + 1)), Nat.zero_le (spectral_decomposition_core m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (index_type_convenience r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [threshold_k, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have reduction_coordinate_height_dichotomy : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have z_sub_x_ne_zero : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h_sub_ne_zero : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem at_least_two_bounded_height_framework (d t : ℕ) : 2 ≤ rank_bound_height_bound_monomial_system d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold rank_bound_height_bound_monomial_system
  nlinarith

theorem nonneg_bounded_height_framework {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ diophantine_approximation_height_bounds.normalized_varying_places_height x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem indicator_prop_linear_zero (ε A : ℝ) : diophantine_approximation_height_bounds.good_point_structure_auxiliary_data_good_points 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

end bounded_height_framework
