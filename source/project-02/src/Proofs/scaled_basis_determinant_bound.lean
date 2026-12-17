import Proofs.reduced_basis_valuation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.scaled_basis_norm_bounds

open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem norm_of_scaled_basis_vector_scaled_basis_norm_bounds {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V} (h : orthogonal_basis b ν e) (k : Fin r) (a : Ω) :
    ν (a • e k) = b a := by
  have := h (Pi.single k a)
  simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [this]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.le_sup_of_le (Finset.mem_univ k) (by simp))
  by_cases hi : i = k
  · simp [hi]
  · simp [hi]

theorem det_valuation_bound_product {s : ℕ} (M : Matrix (Fin s) (Fin s) Ω) (c : Fin s → ℝ≥0) (h : ∀ i j, b (M i j) ≤ c j) :
    b M.det ≤ ∏ j, c j := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun π _ => ?_
  have hp : b (∏ i, M (π i) i) ≤ ∏ j, c j := by
    rw [map_prod]
    exact Finset.prod_le_prod fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> rw [h1]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, Valuation.map_neg]

end bounded_height_framework.reduced_basis_valuation.scaled_basis_norm_bounds

namespace bounded_height_framework.reduced_basis_valuation

open scaled_basis_norm_bounds
open scoped NNReal

theorem reduced_basis_det_valuation_implies_drop_lower_bound_via_dual : prop_b_c_g := by
  intro _ h_intro_var_14 Ω V _ _ _ b ν ν' W s l c σ hν hν' hle hc hσ hD
  obtain ⟨r, e, c', h_deformation, h_witness_3, orthogonal_basis_2, h_annulus_bound⟩ := h_intro_var_14 Ω V b ν ν' W hν hν'
  rw [h_annulus_bound]
  set D := (Matrix.of fun i j => l j (σ i)).det
  set f : Fin r → V := fun k => c' k • e k
  have euler_eval_in_span : ∀ k, e k ∈ W := fun k => h_deformation ▸ Submodule.subset_span ⟨k, rfl⟩
  have h_orthogonal_6 : ∀ k, f k ∈ W := fun k => W.smul_mem _ (euler_eval_in_span k)
  have hf1 : ∀ k, ν' (f k) = 1 := fun k => by
    simpa using norm_of_scaled_basis_vector_scaled_basis_norm_bounds orthogonal_basis_2 k 1
  have b_comp_c_le_one : ∀ k, b (c' k) ≤ 1 := fun k => by
    rw [← norm_of_scaled_basis_vector_scaled_basis_norm_bounds h_witness_3 k, ← hf1 k]
    exact hle _ (h_orthogonal_6 k)
  have h_ratio_bound_7 : ∀ k, c' k ≠ 0 := fun k hk => by
    have h1 := norm_of_scaled_basis_vector_scaled_basis_norm_bounds orthogonal_basis_2 k 1
    have h0 := norm_of_scaled_basis_vector_scaled_basis_norm_bounds orthogonal_basis_2 k 0
    simp only [one_smul, zero_smul, map_one, map_zero] at h1 h0
    simp only [f, hk, zero_smul] at h1
    exact one_ne_zero (h1.symm.trans h0)
  have diophantine_approximation_height_bound_3 : ∀ j k, b (l j (f k)) ≤ c j := fun j k => by
    simpa [hf1 k] using (hc j).2 _ (h_orthogonal_6 k)
  have hS : ∀ i, ∃ S : Fin r → Ω, ∑ k, S k • e k = σ i := fun i => by
    rw [← Submodule.mem_span_range_iff_exists_fun, h_deformation]
    exact (hσ i).1
  choose S h_sum_eq_13 using hS
  have hS1 : ∀ i k, b (S i k) ≤ 1 := fun i k => by
    refine le_trans ?_ (hσ i).2
    rw [← h_sum_eq_13 i, h_witness_3 (S i)]
    exact Finset.le_sup (f := fun k => b (S i k)) (Finset.mem_univ k)
  let A := Matrix.detRowAlternating.compLinearMap (LinearMap.pi l)
  have hg : ∀ g : Fin s → Fin r, Function.Injective g →
      b (A (fun i => e (g i)) * ∏ k, c' k) ≤ ∏ j, c j := by
    intro g hgi
    have h_good_sequence : (∏ i, c' (g i)) * A (fun i => e (g i)) = A (fun i => f (g i)) := by
      rw [← smul_eq_mul]
      exact (A.toMultilinearMap.map_smul_univ _ _).symm
    rw [← Finset.prod_mul_prod_compl (Finset.univ.image g),
      Finset.prod_image fun x _ y _ h => hgi h, ← mul_assoc, mul_comm (A _), h_good_sequence, map_mul, map_prod]
    calc _ ≤ (∏ j, c j) * 1 :=
          mul_le_mul' (det_valuation_bound_product _ c fun i j => diophantine_approximation_height_bound_3 j (g i))
            (Finset.prod_le_one fun k _ => b_comp_c_le_one k)
      _ = _ := mul_one _
  have h_sum_sieve : D = ∑ g : Fin s → Fin r, (∏ i, S i (g i)) * A (fun i => e (g i)) := by
    show A σ = _
    have h_sigma_in_s : σ = fun i => ∑ k, S i k • e k := funext fun i => (h_sum_eq_13 i).symm
    rw [h_sigma_in_s]
    show A.toMultilinearMap _ = _
    rw [A.toMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [A.toMultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have H : b (D * ∏ k, c' k) ≤ ∏ j, c j := by
    rw [h_sum_sieve, Finset.sum_mul]
    refine Valuation.map_sum_le _ fun g _ => ?_
    by_cases hgi : Function.Injective g
    · rw [mul_assoc, map_mul]
      calc _ ≤ 1 * ∏ j, c j :=
            mul_le_mul' (by
              rw [map_prod]
              exact Finset.prod_le_one fun i _ => hS1 i (g i)) (hg g hgi)
        _ = _ := one_mul _
    · rw [A.map_eq_zero_of_not_injective (fun i => e (g i))
        fun h => hgi (Function.Injective.of_comp (f := e) h)]
      simp
  have discriminant_pos : (0 : ℝ) < b D := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 hD))
  have b_positive : ∀ k, (0 : ℝ) < b (c' k) := fun k =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 (h_ratio_bound_7 k)))
  rw [map_mul, map_prod] at H
  have H' : (b D : ℝ) * ∏ k, (b (c' k) : ℝ) ≤ ∏ j, (c j : ℝ) := by exact_mod_cast H
  have hl := Real.log_le_log (mul_pos discriminant_pos (Finset.prod_pos fun k _ => b_positive k)) H'
  rw [Real.log_mul discriminant_pos.ne' (Finset.prod_pos fun k _ => b_positive k).ne',
    Real.log_prod fun k _ => (b_positive k).ne',
    Real.log_prod fun j _ => (NNReal.coe_pos.2 (hc j).1).ne'] at hl
  simp only [neg_log]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  linarith

end bounded_height_framework.reduced_basis_valuation
