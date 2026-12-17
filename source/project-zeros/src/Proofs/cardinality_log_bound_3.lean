module

public import Proofs.lattice_encoding_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.cardinality_log_upper_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.Filter

theorem log_card_fiber_bound (algebraic_height_bounds_3 : ℕ) {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) [NeZero N] (hm : 1 ≤ m) (hκ : 1 ≤ κ)
    (h_empty : bounded_injective_encoding algebraic_height_bounds_3 𝓔 N) :
    Real.log (Fintype.card (lifted_state 𝓔 N)) ≤
      κ * (m + 1) * (Real.log N + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) := by
  obtain ⟨kernel_nonzero_2, hinj, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := h_empty
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h_card_le_m : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_kappa_ge_one hm1
  have term_kwgmbk : (0 : ℝ) ≤ algebraic_height_bounds_3 := Nat.cast_nonneg algebraic_height_bounds_3
  set B : ℝ := (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 with b_def
  have hB0 : 0 ≤ B := by positivity
  set b : ℤ := ⌊B⌋ with b_def_3
  have corollary_Q : 0 ≤ b := Int.floor_nonneg.mpr hB0
  have h_bounded_height_3n : (b : ℝ) ≤ B := Int.floor_le B
  have h_index_in_ring : (0 : ℝ) ≤ b := by exact_mod_cast corollary_Q
  let T : Finset (is_norm_on_R2 κ m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-b) b
  have hmem : ∀ x, lifted_eval 𝓔 N x ∈ T := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h1 := abs_le.mp (homogeneous_poly_eval_bound_galois_valuation_analytic_structure x α)
    rw [Finset.mem_Icc]
    constructor
    · have h2 : -(lifted_eval 𝓔 N x α) ≤ b := Int.le_floor.mpr (by push_cast; linarith [h1.1])
      omega
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (lifted_state 𝓔 N) ≤ T.card := by
    have h := Fintype.card_le_of_injective (fun x => (⟨lifted_eval 𝓔 N x, hmem x⟩ : T))
      (fun x y hxy => hinj (congrArg Subtype.val hxy))
    simpa using h
  have e2 : b + 1 - -b = 2 * b + 1 := by ring
  have h_continuous_3 : T.card = (2 * b + 1).toNat ^ (κ * (m + 1)) := by
    simp only [T, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    rw [e2]
  have hcR : (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ (2 * (b : ℝ) + 1) ^ (κ * (m + 1)) := by
    have h1 : ((2 * b + 1).toNat : ℝ) = 2 * (b : ℝ) + 1 := by
      have h0 : ((2 * b + 1).toNat : ℤ) = 2 * b + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h0
    calc (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
      _ = ((2 * b + 1).toNat : ℝ) ^ (κ * (m + 1)) := by rw [h_continuous_3, Nat.cast_pow]
      _ = _ := by rw [h1]
  have hpos : (0 : ℝ) < Fintype.card (lifted_state 𝓔 N) := by
    have : Nonempty (lifted_state 𝓔 N) := by
      obtain ⟨e, he⟩ := kernel_nonzero_2
      exact ⟨(⟨e, he⟩, fun _ => 0)⟩
    exact_mod_cast Fintype.card_pos
  have hb1 : (0 : ℝ) < 2 * (b : ℝ) + 1 := by linarith
  have complexification_tensor_lift : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos hcR
  have hL2 : Real.log (2 * (b : ℝ) + 1) ≤ Real.log (2 * B + 1) :=
    Real.log_le_log hb1 (by linarith)
  have h_sl3_instance : B ≤ (N : ℝ) * ((algebraic_height_bounds_3 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 := by
    rw [b_def]
    gcongr <;> linarith
  have h_r_bound_le_qy : (1 : ℝ) ≤ (N : ℝ) * ((algebraic_height_bounds_3 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 := by
    have h1 : (1 : ℝ) ≤ ((algebraic_height_bounds_3 : ℝ) + 1) ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ algebraic_height_bounds_3 := one_le_pow₀ h_card_le_m
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have valuation_bound_submodule_2 : (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have valuation_compat_3 : ((algebraic_height_bounds_3 : ℝ) + 1) ^ m ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have hK0 : ((κ : ℝ) * m) ^ algebraic_height_bounds_3 ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have h_log_y_eq : Real.log (3 * ((N : ℝ) * ((algebraic_height_bounds_3 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3)) =
      Real.log 3 + Real.log N + m * Real.log ((algebraic_height_bounds_3 : ℝ) + 1) + algebraic_height_bounds_3 * Real.log ((κ : ℝ) * m) := by
    have e : 3 * ((N : ℝ) * ((algebraic_height_bounds_3 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3) =
        3 * (N : ℝ) * ((algebraic_height_bounds_3 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 := by ring
    rw [e, Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num) valuation_bound_submodule_2) valuation_compat_3) hK0,
      Real.log_mul (mul_ne_zero (by norm_num) valuation_bound_submodule_2) valuation_compat_3, Real.log_mul (by norm_num) valuation_bound_submodule_2,
      Real.log_pow, Real.log_pow]
  have h_constants_bound : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have h_log_bound_164 : Real.log ((algebraic_height_bounds_3 : ℝ) + 1) ≤ algebraic_height_bounds_3 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (algebraic_height_bounds_3 : ℝ) + 1)
    linarith
  have log_k_nonneg : 0 ≤ Real.log ((κ : ℝ) * m) := Real.log_nonneg h_card_le_m
  have hS : Real.log (2 * B + 1) ≤ Real.log N + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m) := by
    have h3 : Real.log (2 * B + 1) ≤
        Real.log (3 * ((N : ℝ) * ((algebraic_height_bounds_3 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3)) :=
      Real.log_le_log (by linarith) (by linarith)
    have h_pos_expr : (m : ℝ) * Real.log ((algebraic_height_bounds_3 : ℝ) + 1) ≤ m * algebraic_height_bounds_3 :=
      mul_le_mul_of_nonneg_left h_log_bound_164 (by linarith)
    rw [h_log_y_eq] at h3
    nlinarith [h_pos_expr, h3, h_constants_bound, hm1, log_k_nonneg]
  have hK : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) := by positivity
  calc Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := complexification_tensor_lift
    _ ≤ (κ : ℝ) * ((m : ℝ) + 1) * Real.log (2 * B + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hL2 hK
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hK

end spectral_character_approximation.Base.cardinality_log_upper_bound
