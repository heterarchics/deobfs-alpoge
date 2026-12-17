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

noncomputable def tensor_table_structure.gen_element_of_index_schanuel_main_existence {N : ℕ} (t : tensor_table_structure N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ y_sum_var, ∑ i₂₃, ∑ w_sum_idx, ∑ idx_sum_four, (t.table 0 (x 0) y_sum_var w_sum_idx : ℝ) * (t.table 1 (x 1) y_sum_var idx_sum_four : ℝ) *
    (t.table 2 (x 2) i₂₃ idx_sum_four : ℝ) * (t.table 3 (x 3) i₂₃ w_sum_idx : ℝ)) / 2 ^ t.h

def approximable_by_tables (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → tensor_table_structure N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * quadruple_equality_indicator N x - ∑ j, (t j).gen_element_of_index_schanuel_main_existence x - Z x| ≤ acc

def no_small_accuracy_approximation_entropy_decomposition_determinant : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ approximable_by_tables N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

def no_half_accuracy_approximation : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ approximable_by_tables N J (1 / 2) (1 / 2 ^ (C * N))

theorem approximable_by_tables.approximable_scaling {N J : ℕ} {θ acc : ℝ} (k : ℕ) (H : approximable_by_tables N J θ acc) :
    approximable_by_tables N J (2 ^ k * θ) (2 ^ k * acc) := by
  obtain ⟨t, Z, morphism_evaluation_at_points⟩ := H
  have hint : ∀ (s : tensor_table_structure N) x, ∃ n : ℤ, s.gen_element_of_index_schanuel_main_existence x = n / 2 ^ s.h := fun s x =>
    ⟨∑ y_sum_var, ∑ i₂₃, ∑ w_sum_idx, ∑ idx_sum_four, (s.table 0 (x 0) y_sum_var w_sum_idx : ℤ) * (s.table 1 (x 1) y_sum_var idx_sum_four : ℤ) *
      (s.table 2 (x 2) i₂₃ idx_sum_four : ℤ) * (s.table 3 (x 3) i₂₃ w_sum_idx : ℤ), by simp [tensor_table_structure.gen_element_of_index_schanuel_main_existence]⟩
  let t' : Fin J → tensor_table_structure N := fun j => { t j with h := (t j).h - k }
  have hdiff : ∀ j x, ∃ n : ℤ, 2 ^ k * (t j).gen_element_of_index_schanuel_main_existence x = (t' j).gen_element_of_index_schanuel_main_existence x + n := by
    intro j x
    obtain ⟨n, hn⟩ := hint (t j) x
    have hn' : (t' j).gen_element_of_index_schanuel_main_existence x = n / 2 ^ ((t j).h - k) := by
      have : (t j).gen_element_of_index_schanuel_main_existence x * 2 ^ (t j).h = n := by rw [hn]; field_simp
      rw [← this]; simp [tensor_table_structure.gen_element_of_index_schanuel_main_existence, t']
    rcases le_total k (t j).h with hk | hk
    · refine ⟨0, ?_⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hn', hn, hd, Nat.add_sub_cancel_left, pow_add]; field_simp; simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      refine ⟨(2 ^ d - 1) * n, ?_⟩
      rw [hn', hn, Nat.sub_eq_zero_of_le hk, hd, pow_add]; push_cast; field_simp; ring
  choose n hn using hdiff
  refine ⟨t', fun x => 2 ^ k * Z x + ∑ j, n j x, fun x => ?_⟩
  have : 2 ^ k * θ * quadruple_equality_indicator N x - ∑ j, (t' j).gen_element_of_index_schanuel_main_existence x - ((2 ^ k * Z x + ∑ j, n j x : ℤ) : ℝ)
      = 2 ^ k * (θ * quadruple_equality_indicator N x - ∑ j, (t j).gen_element_of_index_schanuel_main_existence x - Z x) := by
    rw [mul_sub, mul_sub, Finset.mul_sum]; simp only [hn, Finset.sum_add_distrib]; push_cast; ring
  rw [this, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (morphism_evaluation_at_points x) (by positivity)

theorem approximable_by_tables.mono {N J : ℕ} {θ acc acc' : ℝ} (h : acc ≤ acc') (H : approximable_by_tables N J θ acc) :
    approximable_by_tables N J θ acc' :=
  let ⟨t, Z, morphism_evaluation_at_points⟩ := H; ⟨t, Z, fun x => (morphism_evaluation_at_points x).trans h⟩

theorem no_half_accuracy_approximation.half_accuracy_implies_no_small_accuracy (H : no_half_accuracy_approximation) : no_small_accuracy_approximation_entropy_decomposition_determinant := by
  obtain ⟨δ, C, hδ, H⟩ := H
  refine ⟨δ, C + 1, hδ, (H.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, h1⟩ J left_kernel_of_one_minus_eps hI
  obtain ⟨k, hk⟩ : ∃ k, (C + 1) * N = k + 1 := ⟨(C + 1) * N - 1, by have : 1 ≤ (C + 1) * N := Nat.mul_pos (by omega) h1; omega⟩
  have h2 := hI.approximable_scaling k
  have e1 : (2 : ℝ) ^ k * (1 / 2 ^ ((C + 1) * N)) = 1 / 2 := by rw [hk, pow_succ]; field_simp
  rw [e1] at h2
  refine hN J left_kernel_of_one_minus_eps (h2.mono ?_)
  have e2 : 2 * (C + 1) * N = k + (C * N + (N + 1)) := by nlinarith
  rw [e2, pow_add, pow_add]
  have : (1 : ℝ) ≤ 2 ^ (N + 1) := one_le_pow₀ (by norm_num)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < 2 ^ k * 2 ^ (C * N) by positivity]

end entropy_decomposition_determinant
