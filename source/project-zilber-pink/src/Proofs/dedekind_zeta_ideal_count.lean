import Mathlib
import Proofs.hecke_character_lseries

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology

open scoped ComplexOrder

private theorem coeff_norm_bounded_by_ideal_count {K : Type*} [Field K] [NumberField K] (c : HeckeCharacter K) (n : ℕ) :
    ‖c.coeff n‖ ≤ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) := by
  have hfin : {I : Ideal (𝓞 K) | Ideal.absNorm I = n}.Finite := Ideal.finite_setOfPred_absNorm_eq n
  have h1 : c.coeff n = ∑ I ∈ hfin.toFinset, c.toFun I := by
    unfold HeckeCharacter.coeff
    exact finsum_mem_eq_finite_toFinset_sum c.toFun hfin
  have h2 : (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) = hfin.toFinset.card := by
    have := Set.ncard_eq_toFinset_card {I : Ideal (𝓞 K) | Ideal.absNorm I = n} hfin
    rw [← this, ← Nat.card_coe_set_eq]
    rfl
  rw [h1, h2]
  calc ‖∑ I ∈ hfin.toFinset, c.toFun I‖ ≤ ∑ I ∈ hfin.toFinset, ‖c.toFun I‖ := norm_sum_le _ _
    _ ≤ ∑ I ∈ hfin.toFinset, (1 : ℝ) := Finset.sum_le_sum fun I _ ↦ c.norm_le_one I
    _ = hfin.toFinset.card := by simp

private theorem lservice_summable_ideal_count (K : Type*) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  set f : ℕ → ℝ := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) with hf
  have htend : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, f k) / (n : ℝ)) atTop
      (𝓝 ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K * classNumber K) /
            (torsionOrder K * Real.sqrt |discr K|))) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [hf, Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    have h := (htend.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop)
    refine (h.congr' ?_ ?_)
    · filter_upwards [eventually_ne_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
    · exact Eventually.of_forall fun n ↦ by simp
  have := LSeriesSummable_of_sum_norm_bigO_and_nonneg (s := (s : ℂ)) hO
    (fun n ↦ Nat.cast_nonneg _) zero_le_one (by simpa using hs)
  simpa [hf] using this

theorem norm_c_omega_le_dedekindZeta_re {K : Type*} [Field K] [NumberField K] (c : HeckeCharacter K)
    (s : ℝ) (hs : 1 < s) : ‖c.LSeries_2 s‖ ≤ (dedekindZeta K s).re := by
  set a : ℕ → ℂ := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) with ha
  have hsum : LSeriesSummable a s := lservice_summable_ideal_count K s hs
  have hle : ∀ n, ‖LSeries.term c.coeff s n‖ ≤ ‖LSeries.term a s n‖ := fun n ↦
    LSeries.norm_term_le (s : ℂ) (by simpa [ha] using coeff_norm_bounded_by_ideal_count c n)
  have hnn : ∀ n, (0 : ℂ) ≤ LSeries.term a s n := fun n ↦
    LSeries.term_nonneg (by simp [ha]) s
  have hnorm : ∀ n, ‖LSeries.term a s n‖ = (LSeries.term a s n).re := fun n ↦ by
    have h := Complex.eq_coe_norm_of_nonneg (hnn n)
    conv_rhs => rw [h]
    simp
  have hsa : Summable fun n ↦ ‖LSeries.term a s n‖ := hsum.norm
  have eval2_homogeneous_scaling_compatible_embedding_lifting : Summable fun n ↦ ‖LSeries.term c.coeff s n‖ :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) hle hsa
  unfold HeckeCharacter.LSeries_2 LSeries
  calc ‖∑' n, LSeries.term c.coeff s n‖ ≤ ∑' n, ‖LSeries.term c.coeff s n‖ :=
        norm_tsum_le_tsum_norm eval2_homogeneous_scaling_compatible_embedding_lifting
    _ ≤ ∑' n, ‖LSeries.term a s n‖ := eval2_homogeneous_scaling_compatible_embedding_lifting.tsum_le_tsum hle hsa
    _ = ∑' n, (LSeries.term a s n).re := tsum_congr hnorm
    _ = (∑' n, LSeries.term a s n).re := (Complex.re_tsum hsum).symm
    _ = (dedekindZeta K s).re := rfl

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
