import Proofs.diophantine_height_bounds_2

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
open NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_3 (scaled_k_pow8 four_times_k shifted_ratio)

namespace mean_log_abs_norm_properties

variable {F : Type} [Field F] [NumberField F]

theorem weight_of_zero_is_zero (hH : house_bound_and_subadditive_height) : local_height_weight (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : log_house (0 : 𝓞 F) = 0 := by simp [bounded_height_framework.height_bound_monomial_system.log_house, NumberField.house]
  linarith

theorem weight_submultiplicative_product (hH : house_bound_and_subadditive_height) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    local_height_weight (M * ∏ i ∈ Finset.range t, f i) ≤ local_height_weight M + ∑ i ∈ Finset.range t, local_height_weight (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end mean_log_abs_norm_properties

open mean_log_abs_norm_properties in
theorem main_divisibility_and_height_bound_holds : main_divisibility_and_height_bound := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M left_kernel_of_one_minus_eps hz hg hM h_main_3
  have transition_matrix_existence : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast transition_matrix_existence
  have h_k_pos : (0 : ℝ) < k := by linarith
  have k_ne_m : (k : ℝ) ≠ 0 := ne_of_gt h_k_pos
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr h_k_pos
  have hL : ∀ j, 0 ≤ local_height_weight (z (u j)) ∧ local_height_weight (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have kernel_nonzero : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, weight_of_zero_is_zero hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : product_with_multiplier s z u M ≠ 0 := by
    unfold product_with_multiplier
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact kernel_nonzero j j.isLt
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ((four_times_k k : ℕ) : ℝ) = 4 * k := by simp [four_times_k]
  have scaled_k_pow8_eq : ((scaled_k_pow8 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [scaled_k_pow8]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨h_gj_eq_zero, h_diag_bound_2, hγ'⟩ := hg j hj
    have four_k_positive : (0 : ℝ) < 4 * k := by linarith
    have e1 : shifted_ratio k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [shifted_ratio, eval2_homogeneous_scaling_compatible_embedding_lifting]
    refine ⟨?_, kernel_nonzero j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans h_gj_eq_zero (le_trans (Nat.le_self_pow (by norm_num) k) (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold product_with_multiplier
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i)) (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) four_k_positive.le
    · have e2 : (g j : ℝ) * (local_height_weight (z (u j)) / ((four_times_k k : ℕ) * J)) = (g j * (local_height_weight (z (u j)) / J)) / (4 * k) := by
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; field_simp
      rw [e1, e2, scaled_k_pow8_eq]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) = (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have transfer_prop_a : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have h_j_bound_2 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have eval_homogeneous_division_equivalence : (γ j + 1 / k) / (4 * k) ≤ (g j * (local_height_weight (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have length_le_diam : local_height_weight (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ left_kernel_of_one_minus_eps]; linarith [(hL j).2]
      have h_div_nonneg_3 : 0 ≤ local_height_weight (z (u j)) / J := div_nonneg (hL j).1 left_kernel_of_one_minus_eps.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast h_gj_eq_zero
      have := mul_le_mul hgk length_le_diam h_div_nonneg_3 (by linarith)
      nlinarith
  · have h_alg_indep_basis : local_height_weight (product_with_multiplier s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold product_with_multiplier
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (weight_submultiplicative_product hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, local_height_weight (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [scaled_k_pow8_eq, eval2_homogeneous_scaling_compatible_embedding_lifting]
    have truncated_lemma : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right truncated_lemma (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
