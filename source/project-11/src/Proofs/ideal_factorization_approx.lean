import Proofs.weil_height_norm_bounds
import Proofs.prime_factorization_bounds
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open NumberField UniqueFactorizationMonoid
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (mk_word ex tensor_decomposition_full)

private theorem ex_mul_bound_le_v {r v : ℕ} (boolean_component_weight : 0 < v) : ex r (mk_word r v) * tensor_decomposition_full r v ≤ v := by
  unfold ex mk_word tensor_decomposition_full
  split_ifs with h₁ h₂ <;> simp_all [Fin.ext_iff, Nat.mul_div_le]

private theorem real_sub_one_two_div_r_le_product {r v : ℕ} (hr : 1 ≤ r) (boolean_component_weight : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (mk_word r v) : ℝ) - 1) * tensor_decomposition_full r v := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold ex mk_word tensor_decomposition_full
  split_ifs with h₁ h₂
  · simp_all [Fin.ext_iff]
  · simp only [Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · have h₃ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₄ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast (not_le.1 h₁).le
    have h₅ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith [(Nat.cast_div_le : ((v / r : ℕ) : ℝ) ≤ v / r)]
  · simp_all

private theorem log_abs_norm_product_equals_sum {F : Type} [Field F] [NumberField F]
    (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ) (ht : ∀ P ∈ t, P ≠ ⊥) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod fun P hP ↦ pow_ne_zero _ (by simpa [Ideal.absNorm_eq_zero_iff] using ht P hP)]
  simp [Real.log_pow]

theorem ideal_factorization_approximation_2 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
      (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - ideal_log_abs_norm_weil_height_bounds I ≤
        ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) := by
  classical
  set s := (normalizedFactors I).toFinset with hs
  set v : Ideal (𝓞 F) → ℕ := fun P ↦ (normalizedFactors I).count P
  have boolean_component_weight : ∀ P ∈ s, 0 < v P := fun P hP ↦ Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)
  have hs0 : ∀ P ∈ s, P ≠ ⊥ := fun P hP ↦
    (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  have h_sym_in_implies : ∏ P ∈ s, P ^ v P = I := by
    rw [← Finset.prod_multiset_count]
    exact associated_iff_eq.1 (prod_normalizedFactors hI)
  refine ⟨fun j ↦ ∏ P ∈ s with mk_word r (v P) = j, P ^ tensor_decomposition_full r (v P), ?_, ?_⟩
  · calc ∏ j, (∏ P ∈ s with mk_word r (v P) = j, P ^ tensor_decomposition_full r (v P)) ^ ex r j
        = ∏ P ∈ s, P ^ (ex r (mk_word r (v P)) * tensor_decomposition_full r (v P)) := by
          rw [← Finset.prod_fiberwise s (fun P ↦ mk_word r (v P))]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun P hP ↦ ?_
          rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]
      _ ∣ ∏ P ∈ s, P ^ v P :=
          Finset.prod_dvd_prod_of_dvd _ _ fun P hP ↦ pow_dvd_pow _ (ex_mul_bound_le_v (boolean_component_weight P hP))
      _ = I := h_sym_in_implies
  · have log_abs_norm_sum : Real.log (Ideal.absNorm I : ℝ) =
        ∑ P ∈ s, (v P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      rw [← log_abs_norm_product_equals_sum s v hs0, h_sym_in_implies]
    have h_log_height_eq_2 : ∑ j, ((ex r j : ℝ) - 1) *
        Real.log (Ideal.absNorm (∏ P ∈ s with mk_word r (v P) = j, P ^ tensor_decomposition_full r (v P)) : ℝ) =
        ∑ P ∈ s, ((ex r (mk_word r (v P)) : ℝ) - 1) *
          ((tensor_decomposition_full r (v P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      rw [← Finset.sum_fiberwise s (fun P ↦ mk_word r (v P))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [log_abs_norm_product_equals_sum _ _ fun P hP ↦ hs0 P (Finset.mem_filter.1 hP).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [h_log_height_eq_2, log_abs_norm_sum, ideal_log_abs_norm_weil_height_bounds, ← hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have h₁ := real_sub_one_two_div_r_le_product (by omega : 1 ≤ r) (boolean_component_weight P hP)
    have h₂ : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    linarith [mul_le_mul_of_nonneg_right h₁ h₂]

end multivariate_polynomial_homogeneous.weil_height_bounds_2
