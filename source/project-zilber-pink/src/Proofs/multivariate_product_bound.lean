module
public import Proofs.crt_bilinear_bounds
public import Proofs.finite_support_weight_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

def define_multivariate_product_function (Ps : Finset Nat.Primes) (X : ∀ α, saturation_set → ZMod (q α)) (s : Nat.Primes → σ → ℝ≥0) :
    matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A :=
  mk_finite_support_element Ps fun P => convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) (s P)

theorem log_bound_for_product_function (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, saturation_set → ZMod (q α)}
    (hX : proper_analytic_action_data fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0) (minkowski_construction : Nat.Primes → ℝ)
    (hs : ∀ P α, (s P α : ℝ) ≤ minkowski_construction P) {z : ℝ} (hz : ∀ α, Real.log (q α) ≤ z) :
    weighted_log_distance (define_multivariate_product_function w (Ω := Ω) (v := v) Ps X s) ≤
      ∑ P ∈ Ps, Real.log P * (minkowski_construction P * Real.sqrt (Fintype.card σ * z)) := by
  unfold define_multivariate_product_function
  refine weight_bound_sum_log_M _ _ fun P hP => ?_
  have h1 := crt_projection_distance_bound w hq hX P (s P) (hs P) hz
  rw [(w.A.pl P).dist_projection_to_origin_eq_norm] at h1
  have h2 : p_adic_norm_formula (convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) (s P)).is_rat_of ≤
      |minkowski_construction P| * Real.sqrt (Fintype.card σ * z) := by
    have h3 := Real.abs_le_sqrt (h := h1)
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h3
    exact le_trans (le_abs_self _) h3
  rcases isEmpty_or_nonempty σ with he | kernel_nonzero
  · have h0 : (Fintype.card σ : ℝ) = 0 := by simp
    rw [h0, zero_mul, Real.sqrt_zero, mul_zero] at h2 ⊢
    exact h2
  · obtain ⟨α₀⟩ := kernel_nonzero
    have hM : 0 ≤ minkowski_construction P := le_trans (NNReal.coe_nonneg _) (hs P α₀)
    rwa [abs_of_nonneg hM] at h2

theorem complex_shifted_distance_inequality (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (saturation_set → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, proper_analytic_action_data X → (S α X).step_mean = 0) {X : ∀ α, saturation_set → ZMod (q α)}
    (hX : proper_analytic_action_data fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0)
    (minkowski_construction : Nat.Primes → ℝ≥0) (hs : ∀ P α, s P α ≤ minkowski_construction P) (r : ℕ) (hr : 1 ≤ r) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ P ∈ Ps, ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ P ∈ Ps, ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_scaling_3 : τ ≤ 1 / 4) (hnorm : ∀ α, p_adic_norm_formula (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ P ∈ Ps, ∀ α (Δ : Type) [Fintype Δ] (Z : saturation_set → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (coprimality_of_Z_up (X α) (κ ∘ Z)) ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) (S α (X α) ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : saturation_set → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ fin_sum_inclusion (S α (X α)) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z))
    (h_morphism_eval_4 : ∀ α, fin_sum_inclusion (S α (X α)) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) ≤ κ₂) :
    combine_integrals (define_multivariate_product_function w (Ω := Ω) (v := v) Ps X s) (span_of_finset_pairwise Finset.univ (fun α => S α (X α)) ⊞₂
                       ((2 * r : ℕ) : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)) -
        2 * combine_integrals (define_multivariate_product_function w (Ω := Ω) (v := v) Ps X s)
          ((r : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)) ≤
      ∑ P ∈ Ps, Real.log P * (∑ α, (s P α : ℝ) * Real.log P +
        minkowski_construction P * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * mutual_info_fano_fintype (2 * τ) T))) +
        2 * p_adic_norm_formula (span_of_finset_pairwise Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)).is_rat_of) := by
  classical
  unfold combine_integrals define_multivariate_product_function
  rw [support_of_finite_product_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [mk_finite_support_n_at_prime _ hP]
  set t : σ → ℝ≥0 := fun α => s P α / minkowski_construction P with t_def
  have hst : s P = minkowski_construction P • t := by
    funext α
    simp only [t_def, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (minkowski_construction P) 0 with h0 | h0
    · have h := hs P α
      rw [h0] at h ⊢
      simpa using le_antisymm h zero_le
    · rw [mul_div_cancel₀ _ h0]
  have main_hypothesis_bundle_instance : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hs P α) zero_le
  have bound_monotone_exponent := main_composite_bilinear_bound w hq S hS hS0 hX P (s P) t (minkowski_construction P) hst main_hypothesis_bundle_instance r hr (hT P hP) (hτ P hP) h_scaling_3 hnorm
    (hshift P hP) hpos h_morphism_eval_4
  have diag_conjugator_low_eigenvalue := crt_bilinear_lower_bound w hq hX P (s P) (r : ℝ≥0)
  have nonvanishing_log_representation : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have e : ∑ α, (s P α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) =
      ∑ α, (s P α : ℝ) * Real.log P + 2 * ((r : ℝ≥0) : ℝ) * ∑ α, (s P α : ℝ) * Real.log (v α) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    push_cast
    ring
  rw [e] at bound_monotone_exponent
  have h1 := mul_le_mul_of_nonneg_left bound_monotone_exponent nonvanishing_log_representation
  have h2 := mul_le_mul_of_nonneg_left diag_conjugator_low_eigenvalue nonvanishing_log_representation
  nlinarith [h1, h2]

end additive_combinatorics_sieve
