import Proofs.algebraic_height_house_bound_3

noncomputable section
namespace bounded_height_framework.F
open NumberField Module

section
variable {F : Type} [Field F] [NumberField F]

private theorem ht_zero_is_zero : diophantine_approximation_height_bounds.ht (0 : F) = 0 := by
  simp [diophantine_approximation_height_bounds.ht]

private theorem ht_one_eq_zero_algebraic_height_and_house_bound : diophantine_approximation_height_bounds.ht (1 : F) = 0 := by
  simp [diophantine_approximation_height_bounds.ht]

private theorem ht_neg_one_eq_zero : diophantine_approximation_height_bounds.ht (-1 : F) = 0 := by
  simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private theorem ht_ge_five_excludes_special (X : F) (h : 5 ≤ diophantine_approximation_height_bounds.ht X) : X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [ht_zero_is_zero] at h; norm_num at h
  · rw [ht_one_eq_zero_algebraic_height_and_house_bound] at h; norm_num at h
  · rw [ht_neg_one_eq_zero] at h; norm_num at h

private theorem ring_hom_commutes_with_map (φ : F →+* ℂ) (X : F) : φ (teichmuller_product X) = complex_harmonic_transform (φ X) := by
  simp only [teichmuller_product, complex_harmonic_transform, map_div₀, map_mul, map_pow, map_add, map_one, map_ofNat]

private theorem ring_hom_commutes_with_iterate (φ : F →+* ℂ) (k : ℕ) (X : F) : φ (teichmuller_product^[k] X) = complex_harmonic_transform^[k] (φ X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ring_hom_commutes_with_map, ih]

private theorem card_infinite_places_bound_algebraic_height_and_house_bound : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h := Fintype.card_le_of_surjective (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun w => ⟨w.embedding, InfinitePlace.mk_embedding w⟩)
  rwa [Embeddings.card] at h

private theorem iterate_embedding_bounded (x : F) (hC : iterate_escape_bound) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    ‖complex_harmonic_transform^[k] (w.embedding x)‖ ≤ (2 : ℝ) * 16 ^ finrank ℚ F := by
  by_contra kernel_nonzero_3
  push_neg at kernel_nonzero_3
  choose g hg using fun i : Fin (finrank ℚ F + 1) => kernel_nonzero_3 (i : ℕ) (Nat.lt_succ_iff.mp i.isLt)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hij'
    have boolean_component_weight : (i : ℕ) ≠ (j : ℕ) := fun h => hij' (Fin.ext h)
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_gt_of_ne boolean_component_weight with h | h
    · have h1 := hC (finrank ℚ F) ((g i).embedding x) i j h (by omega) (hg i)
      have h2 := hg j
      rw [← hij] at h2
      linarith
    · have h1 := hC (finrank ℚ F) ((g j).embedding x) j i h (by omega) (hg j)
      have h2 := hg i
      rw [hij] at h2
      linarith
  have h1 := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at h1
  have h2 := card_infinite_places_bound_algebraic_height_and_house_bound (F := F)
  omega

end

private theorem sixteen_pow_le_exp (d : ℕ) : (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have ratio_bilinear_derivation_difference : (16 : ℝ) ≤ Real.exp 3 := by
    have h_exp_lower_bound : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [Real.exp_one_pow]; norm_num
    rw [← h3]
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  have h : Real.exp (3 * d + 1) = Real.exp 3 ^ d * Real.exp 1 := by
    rw [Real.exp_add, mul_comm (3 : ℝ), Real.exp_nat_mul]
  rw [h]
  calc (2 : ℝ) * 16 ^ d = 16 ^ d * 2 := by ring
    _ ≤ Real.exp 3 ^ d * Real.exp 1 := by gcongr

section
variable {F : Type} [Field F] [NumberField F]

private theorem iterate_height_growth (hH : mobius_height_bound) (hN : mobius_height_function_bound) (x : F) (hx : 5 ≤ diophantine_approximation_height_bounds.ht x) (k : ℕ) :
    5 ≤ diophantine_approximation_height_bounds.ht (teichmuller_product^[k] x) ∧ diophantine_approximation_height_bounds.ht x ≤ diophantine_approximation_height_bounds.ht (teichmuller_product^[k] x) ∧
    diophantine_approximation_height_bounds.ht (teichmuller_product^[k] x) + 5 ≤ 2 ^ k * (diophantine_approximation_height_bounds.ht x + 5) ∧
    diophantine_approximation_height_bounds.ht x - diophantine_approximation_height_bounds.normalized_varying_places_height x - 7 * k ≤ diophantine_approximation_height_bounds.ht (teichmuller_product^[k] x) - diophantine_approximation_height_bounds.normalized_varying_places_height (teichmuller_product^[k] x) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨hx, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h5, hle, bound_monotone_exponent, h_ih_result_3⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := ht_ge_five_excludes_special _ h5
    have h_apply_3 := hH F _ hm1
    have hN' := hN F _ h0 h1 hm1
    rw [Function.iterate_succ_apply']
    push_cast
    refine ⟨by linarith [h_apply_3.1], by linarith [h_apply_3.1], ?_, by linarith [h_apply_3.1, hN']⟩
    rw [pow_succ]
    linarith [h_apply_3.2]

end

theorem main_result_6 : main_chain_implication_algebraic_height_and_house_bound := by
  unfold main_chain_implication_algebraic_height_and_house_bound main_estimates_and_descent
  intro hH hN hC F _ _ x δ h_delta_nonneg hδ1 delta_bound_hypothesis hx
  obtain ⟨k, hk, hw⟩ := iterate_embedding_bounded x hC
  obtain ⟨h5, hle, bound_monotone_exponent, h_ih_result_3⟩ := iterate_height_growth hH hN x hx k
  obtain ⟨h0, h1, -⟩ := ht_ge_five_excludes_special _ h5
  refine ⟨teichmuller_product^[k] x, h0, h1, ?_, hle, ?_⟩
  · intro w
    rw [← InfinitePlace.norm_embedding_eq w (teichmuller_product^[k] x), ring_hom_commutes_with_iterate]
    exact (hw w).trans (sixteen_pow_le_exp _)
  · have hk' : (k : ℝ) ≤ finrank ℚ F := by exact_mod_cast hk
    have hx0 : 0 ≤ diophantine_approximation_height_bounds.ht x + 5 := by linarith
    have two_pow_k_bound : (2 : ℝ) ^ k ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hk
    have hX : diophantine_approximation_height_bounds.ht (teichmuller_product^[k] x) ≤ 2 ^ finrank ℚ F * (diophantine_approximation_height_bounds.ht x + 5) := by
      nlinarith [mul_le_mul_of_nonneg_right two_pow_k_bound hx0]
    have hc : δ / 2 ^ (finrank ℚ F + 2) * diophantine_approximation_height_bounds.ht (teichmuller_product^[k] x) ≤ δ * (diophantine_approximation_height_bounds.ht x + 5) / 4 := by
      calc δ / 2 ^ (finrank ℚ F + 2) * diophantine_approximation_height_bounds.ht (teichmuller_product^[k] x)
          ≤ δ / 2 ^ (finrank ℚ F + 2) * (2 ^ finrank ℚ F * (diophantine_approximation_height_bounds.ht x + 5)) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = δ * (diophantine_approximation_height_bounds.ht x + 5) / 4 := by
            rw [pow_add]; field_simp <;> ring
    have hp : 0 ≤ δ * diophantine_approximation_height_bounds.ht x := mul_nonneg h_delta_nonneg (by linarith)
    nlinarith

end bounded_height_framework.F
