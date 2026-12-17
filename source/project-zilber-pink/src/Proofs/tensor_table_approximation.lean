module

public import Mathlib

@[expose] public section

open UniqueFactorizationMonoid

namespace entropy_decomposition_determinant

def quadruple_equality_indicator (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

structure tensor_table_structure (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

noncomputable def tensor_table_structure.tensor_table_evaluate {N : ℕ} (t : tensor_table_structure N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ y_sum_var_2, ∑ i₂₃, ∑ w_sum_idx, ∑ idx_sum_four, (t.table 0 (x 0) y_sum_var_2 w_sum_idx : ℝ) * (t.table 1 (x 1) y_sum_var_2 idx_sum_four : ℝ) *
    (t.table 2 (x 2) i₂₃ idx_sum_four : ℝ) * (t.table 3 (x 3) i₂₃ w_sum_idx : ℝ)) / 2 ^ t.h

def approximable_by_tables (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → tensor_table_structure N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * quadruple_equality_indicator N x - ∑ j, (t j).tensor_table_evaluate x - Z x| ≤ acc

def no_small_accuracy_approximation_entropy_decomposition_determinant : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ approximable_by_tables N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

def no_half_accuracy_approximation : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ approximable_by_tables N J (1 / 2) (1 / 2 ^ (C * N))

theorem approximable_by_tables.scaling_invariance_entropy_decomposition_determinant {N J : ℕ} {θ acc : ℝ} (k : ℕ) (H : approximable_by_tables N J θ acc) :
    approximable_by_tables N J (2 ^ k * θ) (2 ^ k * acc) := by
  classical
  obtain ⟨t, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := H
  let S : Fin J → (Fin 4 → Fin (2 ^ N)) → ℤ := fun j x => ∑ a, ∑ b, ∑ c, ∑ d,
    ((t j).table 0 (x 0) a c : ℤ) * (t j).table 1 (x 1) a d * (t j).table 2 (x 2) b d *
      (t j).table 3 (x 3) b c
  let t' : Fin J → tensor_table_structure N := fun j =>
    if k ≤ (t j).h then { t j with h := (t j).h - k } else { t j with table := fun _ _ _ _ => 0 }
  let W : Fin J → (Fin 4 → Fin (2 ^ N)) → ℤ := fun j x =>
    if k ≤ (t j).h then 0 else S j x * 2 ^ (k - (t j).h)
  have key : ∀ j x, (t' j).tensor_table_evaluate x + W j x = 2 ^ k * (t j).tensor_table_evaluate x := by
    intro j x
    by_cases hk : k ≤ (t j).h
    · rw [show t' j = { t j with h := (t j).h - k } from if_pos hk]
      simp only [W, if_pos hk, tensor_table_structure.tensor_table_evaluate, Int.cast_zero, add_zero]
      rw [pow_sub₀ _ two_ne_zero hk]
      field_simp
    · rw [show t' j = { t j with table := fun _ _ _ _ => 0 } from if_neg hk]
      simp only [W, if_neg hk, tensor_table_structure.tensor_table_evaluate, S]
      push_cast [SignType.intCast_cast]
      rw [pow_sub₀ _ two_ne_zero (by omega)]
      field_simp
      simp
  refine ⟨t', fun x => 2 ^ k * Z x + ∑ j, W j x, fun x => ?_⟩
  have hs : ∑ j, (t' j).tensor_table_evaluate x + ∑ j, (W j x : ℝ) = 2 ^ k * ∑ j, (t j).tensor_table_evaluate x := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => key j x
  have e : 2 ^ k * θ * quadruple_equality_indicator N x - ∑ j, (t' j).tensor_table_evaluate x - ((2 ^ k * Z x + ∑ j, W j x : ℤ) : ℝ)
      = 2 ^ k * (θ * quadruple_equality_indicator N x - ∑ j, (t j).tensor_table_evaluate x - Z x) := by
    push_cast; linear_combination (-1 : ℝ) * hs
  rw [e, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (one_point_weighted_sum_probabilistic_independence_bounds x) (by positivity)

theorem approximable_by_tables.mono {N J : ℕ} {θ acc acc' : ℝ} (h : acc ≤ acc')
    (H : approximable_by_tables N J θ acc) : approximable_by_tables N J θ acc' :=
  let ⟨t, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := H; ⟨t, Z, fun x => (one_point_weighted_sum_probabilistic_independence_bounds x).trans h⟩

theorem no_half_accuracy_approximation.implies_base_property (H : no_half_accuracy_approximation) : no_small_accuracy_approximation_entropy_decomposition_determinant := by
  obtain ⟨δ, C, hδ, hN⟩ := H
  refine ⟨δ, C + 1, hδ, (hN.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, h1⟩ J left_kernel_of_one_minus_eps hR
  set m := (C + 1) * N - 1
  have hM : (C + 1) * N = m + 1 := (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos C) h1)).symm
  have e : (2 : ℝ) ^ m * (1 / 2 ^ ((C + 1) * N)) = 1 / 2 := by rw [hM, pow_succ]; field_simp
  refine hN J left_kernel_of_one_minus_eps (e ▸ (hR.scaling_invariance_entropy_decomposition_determinant m).mono ?_)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

end entropy_decomposition_determinant
