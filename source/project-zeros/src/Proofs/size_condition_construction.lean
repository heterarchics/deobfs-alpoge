module
public import Proofs.mixed_radix_approximation
public import Proofs.matrix_sieve_construction
public import Proofs.pairwise_independence_equiv

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem main_construction_under_size_conditions {ω : prime_weight_structure} {S ζ : ℝ} {n Y N' : ℕ} [NeZero (Y * N')] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hS : 1 ≤ S) (quadratic_form_decomp : S ^ 5 ≤ (Y : ℝ)) (volume_real_thin_eq : ω.frame_prop_condition Y ζ) (hζ : ζ ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    field_condition_prop ω S n (paired_index_functions_vector Y N') (Y * N') Y := by
  have log_height_nonneg : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_bound_plus_kappa : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX, hXe⟩ := mixed_radix_surjective hY hN (N' := N')
    exact ⟨X, hX, by simp [paired_index_functions_vector, hXe]⟩
  · obtain ⟨g, hg₁, hg₂⟩ := group_element_shift_property hY hN (N' := N')
    exact ⟨g, by simpa [paired_index_functions_vector] using hg₁, by simpa [paired_index_functions_vector] using hg₂⟩
  · intro P hP
    obtain ⟨evals_vanish, h_diag⟩ := volume_real_thin_eq P hP
    have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
    have hq_inv : 0 < (P : ℕ) := P.2.pos
    refine ⟨?_, ?_⟩
    · intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    ·
      have h_find_spec : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) hP2 n
      have fin_succ_lt : (1 : ℝ) ≤ 2 * Y := by linarith
      have h_rat_between : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
      have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := h_rat_between ▸ hq
      have h_pos_n : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
      have v_le_bound_expr : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
      have hmN : (P : ℕ) ^ n ≤ N' := by
        have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (Y : ℝ) ≤ 2 * Y := by linarith
            _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ fin_succ_lt (by norm_num)
        have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
          have := h1.trans v_le_bound_expr
          nlinarith
        exact_mod_cast h_find_spec.trans h2
      obtain ⟨E₁, E₂, hU, hI, he₁, he₂⟩ := approximation_error_bound_additive_combinatorics_sieve_3 (m := (P : ℕ) ^ n) hY hN
        (Nat.one_le_pow _ _ hq_inv) hmN (N' := N')
      have h_sum_bound_3 : 2 * (((P : ℕ) ^ n : ℕ) : ℝ) / N' ≤ delta_i S := by
        have h_pow_lower_bound_5 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
          calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
            _ = (S ^ 5) ^ 5 := by ring
            _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) quadratic_form_decomp 5
        have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
          have h_size_bound : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
          rw [h_size_bound] at v_le_bound_expr
          nlinarith [pow_pos log_height_nonneg 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
        rw [delta_i, div_le_iff₀ h_pos_n]
        push_cast
        rw [inv_pow]
        calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
          _ ≤ (S ^ 20)⁻¹ * N' := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
            calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
                  mul_le_mul_of_nonneg_left h_pow_lower_bound_5 (by positivity)
              _ ≤ N' := hA
      refine ⟨![E₁, E₂], ⟨pairwise_independent_iff.2 hU, ?_⟩, by simpa [paired_index_functions_vector] using hI⟩
      intro α
      fin_cases α
      · simpa [paired_index_functions_vector] using he₁.trans (by exact_mod_cast h_sum_bound_3)
      · simpa [paired_index_functions_vector] using he₂.trans (by exact_mod_cast h_sum_bound_3)

end additive_combinatorics_sieve
