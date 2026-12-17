import Proofs.matrix_gramian_commutator
set_option autoImplicit false

open Matrix
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic.limit_height_properties
theorem power_sum_product_bound {r : ℕ} {T : Matrix (Fin r) (Fin r) ℂ} (h : IsNilpotent T) : T ^ r = 0 := by
  have e := sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have q := Matrix.aeval_self_charpoly T
  rwa [e, map_pow, Polynomial.aeval_X, Fintype.card_fin] at q
theorem one_2 {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (v : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] E)
    (hb : Function.Bijective v) (hi : ∀ Y Z, ⟪v Y, v Z⟫_ℂ = trace (Yᴴ * Z)) :
    ∃ c > (0 : ℝ), ∀ T, IsNilpotent T → c * ‖v T‖ ^ 2 ≤ ‖v (Tᴴ * T - T * Tᴴ)‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let w := LinearEquiv.ofBijective v hb
  have card_fin_func_bound : Continuous w.symm := w.symm.toLinearMap.continuous_of_finiteDimensional
  have embed_real_vector : Continuous v := v.continuous_of_finiteDimensional
  obtain ⟨c, c0, hc⟩ := ((isCompact_sphere (0 : E) 1).inter_right (isClosed_eq (card_fin_func_bound.pow r) (continuous_const (y := 0)))).exists_forall_le'
    (f := fun x => ‖v ((w.symm x)ᴴ * w.symm x - w.symm x * (w.symm x)ᴴ)‖) (a := 0)
    (embed_real_vector.comp ((card_fin_func_bound.matrix_conjTranspose.mul card_fin_func_bound).sub (card_fin_func_bound.mul card_fin_func_bound.matrix_conjTranspose))).norm.continuousOn fun x hx => by
      obtain ⟨T, rfl⟩ := w.surjective x
      have n1 : ‖v T‖ = 1 := mem_sphere_zero_iff_norm.1 hx.1
      have real_combined_power_bound : w.symm (w T) ^ r = 0 := hx.2
      rw [w.symm_apply_apply] at real_combined_power_bound ⊢
      refine norm_pos_iff.2 fun z => ?_
      have cm : Commute Tᴴ T := sub_eq_zero.1 (hb.1 (z.trans (map_zero v).symm))
      have tr := (Matrix.isNilpotent_trace_of_isNilpotent (M := Tᴴ * T) ⟨r, by rw [cm.mul_pow, real_combined_power_bound, mul_zero]⟩).eq_zero
      rw [← hi, inner_self_eq_zero] at tr
      rw [tr, norm_zero] at n1
      exact zero_ne_one n1
  refine ⟨c, c0, fun T hT => ?_⟩
  rcases (norm_nonneg (v T)).eq_or_lt with z | z
  · rw [← z, zero_pow two_ne_zero, mul_zero]
    exact norm_nonneg _
  obtain ⟨s, hs⟩ : ∃ s : ℂ, ‖s‖ = ‖v T‖⁻¹ := ⟨(‖v T‖⁻¹ : ℝ), Complex.norm_of_nonneg (inv_pos.2 z).le⟩
  have q := hc (w (s • T)) ⟨mem_sphere_zero_iff_norm.2 (by
    show ‖v (s • T)‖ = 1
    rw [map_smul, norm_smul, hs, inv_mul_cancel₀ z.ne']), by
      show w.symm (w (s • T)) ^ r = 0
      rw [w.symm_apply_apply, smul_pow, power_sum_product_bound hT, smul_zero]⟩
  have e : (s • T)ᴴ * (s • T) - (s • T) * (s • T)ᴴ = (star s * s) • (Tᴴ * T - T * Tᴴ) := by
    rw [conjTranspose_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm s, smul_sub]
  beta_reduce at q
  rw [w.symm_apply_apply, e, map_smul, norm_smul, norm_mul, norm_star, hs, ← mul_inv, ← sq, le_inv_mul_iff₀ (pow_pos z 2), mul_comm] at q
  exact q
theorem index_type_constructor {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (v : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] E)
    (hb : Function.Bijective v) (hi : ∀ Y Z, ⟪v Y, v Z⟫_ℂ = trace (Yᴴ * Z)) :
    ∃ c > (0 : ℝ), ∀ (T : Matrix (Fin r) (Fin r) ℂ) (p : ℕ) (N : Fin p → Matrix (Fin r) (Fin r) ℂ), IsNilpotent T → Orthonormal ℂ (fun a => v (N a)) →
      v T ∈ Submodule.span ℂ (Set.range fun a => v (N a)) → c * ‖v T‖ ^ 2 ≤ ∑ a, ‖v (Tᴴ * N a - N a * Tᴴ)‖ ^ 2 := by
  obtain ⟨c, c0, hc⟩ := one_2 v hb hi
  refine ⟨c ^ 2, pow_pos c0 2, fun T p N hT on mem => ?_⟩
  rcases (norm_nonneg (v T)).eq_or_lt with z | z
  · rw [← z, zero_pow two_ne_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 mem
  have e : ∑ a, l a • N a = T := hb.1 (by rw [map_sum, ← hl]; simp only [map_smul])
  have b : ∑ a, ‖l a‖ ^ 2 ≤ ‖v T‖ ^ 2 := by
    refine le_trans (Finset.sum_congr rfl fun a _ => ?_).le (on.sum_inner_products_le (s := Finset.univ) (v T))
    rw [← hl, on.inner_right_fintype l a]
  have q := hc T hT
  generalize Tᴴ = S at q ⊢
  have u : ‖v (S * T - T * S)‖ ≤ ∑ a, ‖l a‖ * ‖v (S * N a - N a * S)‖ := by
    have e' : S * T - T * S = ∑ a, l a • (S * N a - N a * S) := by
      simp only [← e, Finset.mul_sum, Finset.sum_mul, smul_sub, Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc]
    rw [e', map_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_congr rfl fun a _ => by rw [map_smul, norm_smul]).le
  have k := ((pow_le_pow_left₀ (by positivity) (q.trans u) 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans
    (mul_le_mul_of_nonneg_right b (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) k) (pow_pos z 2)
  ring
end derivation_frame_existence.spectral_sl2_analytic.limit_height_properties
theorem derivation_frame_existence.spectral_sl2_analytic.matrix_embedding_implies_nilpotent_commutator_bound : derivation_frame_existence.spectral_sl2_analytic.matrix_embedding_properties_fock_space_operator_algebra_3 → derivation_frame_existence.spectral_sl2_analytic.nilpotent_commutator_lower_bound := fun h r => derivation_frame_existence.spectral_sl2_analytic.limit_height_properties.index_type_constructor derivation_frame_existence.spectral_sl2_analytic.to_int_finsupp (h r).1 fun Y Z => ((h r).2 Y Z).1
