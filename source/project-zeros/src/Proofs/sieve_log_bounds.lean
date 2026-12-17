module

public import Proofs.zmod_tuple_bijections
public import Proofs.small_basis_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

private theorem log_le_linear_bound_sieve_constructions {Θ : ℝ} (hΘ : 100 ≤ Θ) : Real.log Θ ≤ Θ / 5 := by
  have h := Real.log_le_rpow_div (x := Θ) (ε := 1 / 2) (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ Θ by linarith)
  have eval_sum_result : (10 : ℝ) ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hΘ
  nlinarith

private theorem log_product_bound_sieve_constructions {Θ : ℝ} {C κ m N : ℕ} (hN : 1 ≤ N) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hm : 1 ≤ m)
    (hΘ : 100 ≤ Θ) (h_c_le_theta : (C : ℝ) ≤ Θ) (kappa_le_theta : (κ : ℝ) ≤ Θ) (h_m_le_theta : (m : ℝ) ≤ Θ)
    (h_lattice_norm_bound : Real.log N ≤ Θ) :
    Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 := by
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast hN
  have spectrum_map_comp : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_card_le_m : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_kappa_ge_one hm1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have h_log_bound_164 : Real.log C ≤ Real.log Θ := Real.log_le_log (by linarith) h_c_le_theta
  have h_log_bound_167 : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
    have h2 : Real.log ((κ : ℝ) * m) ≤ Real.log (Θ ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have h1 : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
    mul_le_mul h_m_le_theta h_log_bound_164 (Real.log_nonneg spectrum_map_comp) (by linarith)
  have h2 : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) :=
    mul_le_mul h_c_le_theta h_log_bound_167 (Real.log_nonneg h_card_le_m) (by linarith)
  have h5 := log_le_linear_bound_sieve_constructions hΘ
  have reduction_coordinate_height_dichotomy : Θ * Real.log Θ ≤ Θ * (Θ / 5) := mul_le_mul_of_nonneg_left h5 (by linarith)
  nlinarith

private theorem entrywise_bound_preserved {κ m : ℕ} {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {obtain_divisibility : ℝ}
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ obtain_divisibility) :
    ∀ z ∈ curried_finset_map E, ∀ α, |((z α : ℤ) : ℝ)| ≤ obtain_divisibility := by
  intro z hz α
  simp only [curried_finset_map, Finset.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure a ha α.1 α.2

private theorem evaluation_map_injective_scaling_evaluation_bounds {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) :
    Function.Injective (lifted_eval 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

theorem main_existence_theorem_sieve_constructions_2 : ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ (Θ : ℝ) (κ m N : ℕ) [NeZero N], 1 ≤ κ → 1 ≤ m →
    100 ≤ Θ → (C : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → Real.log N ≤ Θ →
    ∃ E : Finset (Fin κ → Fin (m + 1) → ℤ), (curried_finset_map E).Nonempty ∧
      Function.Injective (lifted_eval (curried_finset_map E) N) ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) ∧
      (∀ x α, |(lifted_eval (curried_finset_map E) N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ∧
      Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 ∧
      (∑ v, complement_weight v * ∑ i : Fin m,
          entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              apply_transform v (lift_modular (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (triangular_number_shifted m : ℝ) * combined_subspace + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) := by
  obtain ⟨consistency_on_inl, h_convex_hull, hreg⟩ := convex_hull_of_map
  refine ⟨⌈8 * consistency_on_inl⌉₊, ?_⟩
  intro C hC Θ κ m N _ hκ hm hΘ h_c_le_theta kappa_le_theta h_m_le_theta h_lattice_norm_bound
  obtain ⟨E, obtain_divisibility, kernel_nonzero_2, hRb, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hH⟩ := hreg m κ hκ
  have h_mv_poly_subst_adjoin : 8 * consistency_on_inl ≤ (C : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hC)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have spectrum_map_comp : 1 ≤ C := by exact_mod_cast (show (1 : ℝ) ≤ C by linarith)
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_card_le_m : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_kappa_ge_one hm1
  have nonvanishing_log_representation := log_product_bound_sieve_constructions (N := N) (by exact_mod_cast hN1) spectrum_map_comp hκ hm hΘ h_c_le_theta kappa_le_theta h_m_le_theta h_lattice_norm_bound
  have term_ihntzz : 0 ≤ obtain_divisibility := by
    obtain ⟨y, hy⟩ := kernel_nonzero_2
    exact (abs_nonneg _).trans (homogeneous_poly_eval_bound_galois_valuation_analytic_structure y hy ⟨0, hκ⟩ 0)
  have hsq : (((m + 1) * κ : ℕ) : ℝ) ^ 2 ≤ 4 * ((κ : ℝ) * m) ^ 2 := by
    push_cast
    have h1 : ((m : ℝ) + 1) * κ ≤ 2 * ((κ : ℝ) * m) := by nlinarith
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * κ := by positivity
    calc (((m : ℝ) + 1) * κ) ^ 2 ≤ (2 * ((κ : ℝ) * m)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 4 * ((κ : ℝ) * m) ^ 2 := by ring
  have index_membership : 8 * consistency_on_inl ^ m ≤ (C : ℝ) ^ m := by
    have z_sub_x_ne_zero : (8 : ℝ) ≤ 8 ^ m := by
      calc (8 : ℝ) = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hm
    calc 8 * consistency_on_inl ^ m ≤ 8 ^ m * consistency_on_inl ^ m :=
          mul_le_mul_of_nonneg_right z_sub_x_ne_zero (by positivity)
      _ = (8 * consistency_on_inl) ^ m := (mul_pow _ _ _).symm
      _ ≤ (C : ℝ) ^ m := pow_le_pow_left₀ (by positivity) h_mv_poly_subst_adjoin m
  have implication_chain : 2 ≤ C := by exact_mod_cast (show (2 : ℝ) ≤ C by linarith)
  have h_one_le_pow_9 : ((κ : ℝ) * m) ^ 2 ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ h_card_le_m implication_chain
  have hX1 : 1 ≤ ((κ : ℝ) * m) ^ 2 * consistency_on_inl ^ m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_card_le_m) (one_le_pow₀ h_convex_hull)
  have bound_by_complex_alg : obtain_divisibility ≤ 4 * ((κ : ℝ) * m) ^ 2 * consistency_on_inl ^ m :=
    hRb.trans (mul_le_mul_of_nonneg_right hsq (by positivity))
  have h_growth_bound_9 : obtain_divisibility + 1 ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C :=
    calc obtain_divisibility + 1 ≤ ((κ : ℝ) * m) ^ 2 * (8 * consistency_on_inl ^ m) := by nlinarith
      _ ≤ ((κ : ℝ) * m) ^ C * (C : ℝ) ^ m := mul_le_mul h_one_le_pow_9     index_membership (by positivity) (by positivity)
      _ = (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := mul_comm _ _
  have h_shift_finite : 1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul hN1 h1 (by norm_num) (by linarith)
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring
  have h_count_bound : obtain_divisibility ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) :=
      le_mul_of_one_le_left (by positivity) hN1
    rw [← mul_assoc] at h1
    linarith
  refine ⟨E, kernel_nonzero_2.map, evaluation_map_injective_scaling_evaluation_bounds _, ?_, ?_, h_shift_finite, nonvanishing_log_representation, hH N⟩
  · intro y hy k l
    calc |((y k l : ℤ) : ℝ)| ≤ obtain_divisibility := homogeneous_poly_eval_bound_galois_valuation_analytic_structure y hy k l
      _ ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := h_count_bound
      _ = Real.exp (Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)) :=
          (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Θ ^ 2) := Real.exp_le_exp.mpr nonvanishing_log_representation
  · intro x α
    have hz := entrywise_bound_preserved homogeneous_poly_eval_bound_galois_valuation_analytic_structure x.1.1 x.1.2 α
    have cons_le_sum_pairs : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := by positivity
    have h_weight_cond : ((x.2 α).val : ℝ) < N := by exact_mod_cast ZMod.val_lt (x.2 α)
    have hT : (lifted_eval (curried_finset_map E) N x α : ℝ) = (N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ) := by
      simp [lifted_eval]
    rw [hT]
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by linarith
    calc |(N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ)|
        ≤ |(N : ℝ) * (x.1.1 α : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
      _ = (N : ℝ) * |(x.1.1 α : ℝ)| + ((x.2 α).val : ℝ) := by
          rw [abs_mul, abs_of_nonneg valuation_bound_submodule_2, abs_of_nonneg cons_le_sum_pairs]
      _ ≤ (N : ℝ) * obtain_divisibility + N := by nlinarith
      _ = (N : ℝ) * (obtain_divisibility + 1) := by ring
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul_of_nonneg_left h_growth_bound_9 valuation_bound_submodule_2
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring

end spectral_character_approximation.Filter
