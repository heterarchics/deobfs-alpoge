import Proofs.minkowski_extension_data

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures
open scoped Classical

namespace support_finite_sum_bounded_result

open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

def ex (P : minkowski_data F) (l : FinitePlace F) : ℕ :=
  multiplicity l.maximalIdeal.asIdeal (Ideal.span {((P.p l : ℕ) : 𝓞 F)})

lemma abs_norm_gt_one_prime_exponent_and_different_ideal (l : FinitePlace F) : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal

lemma norm_exponent_identity (P : minkowski_data F) (l : FinitePlace F) :
    l (P.p l : F) * (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l = 1 := by
  have hx : ((P.p l : ℕ) : 𝓞 F) ≠ 0 := by exact_mod_cast (P.prime l).ne_zero
  have := FinitePlace.apply_mul_absNorm_pow_eq_one l hx
  simpa [ex] using this

lemma ex_positive (P : minkowski_data F) (l : FinitePlace F) : 1 ≤ ex P l := by
  by_contra h
  have h0 : ex P l = 0 := by omega
  have := norm_exponent_identity P l
  rw [h0, pow_zero, mul_one] at this
  have := P.lt l
  linarith

lemma valuation_ratio_of_places (P : minkowski_data F) (l : FinitePlace F) :
    P.restricted_degree l = ((ex P l - 1 : ℕ) : ℝ) * index_shift_fn l := by
  have hN : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := abs_norm_gt_one_prime_exponent_and_different_ideal l
  have valuation_bound_submodule_2 : (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by linarith
  have hp := norm_exponent_identity P l
  have hm := ex_positive P l
  have h_selector_def : l (P.p l : F) = ((Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l)⁻¹ :=
    eq_inv_of_mul_eq_one_left hp
  have exp_nilpotent_intertiner : Real.exp (-index_shift_fn l) = (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ)⁻¹ := by
    rw [index_shift_fn, Real.exp_neg, Real.exp_log valuation_bound_submodule_2]
  obtain ⟨k, hk⟩ : ∃ k, ex P l = k + 1 := ⟨ex P l - 1, by omega⟩
  unfold minkowski_data.restricted_degree
  rw [map_div₀, P.size l, exp_nilpotent_intertiner, h_selector_def, hk, Nat.add_sub_cancel, index_shift_fn, ← Real.log_pow]
  congr 1
  rw [pow_succ]
  field_simp

lemma maximal_ideal_pow_dvd_different (P : minkowski_data F) (l : FinitePlace F) :
    l.maximalIdeal.asIdeal ^ (ex P l - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  have : Fact (P.p l).Prime := ⟨P.prime l⟩
  refine pow_sub_one_dvd_differentIdeal (A := ℤ) (p := Ideal.span {((P.p l : ℕ) : ℤ)})
    _ _ ?_ ?_
  · simp [(P.prime l).ne_zero]
  · rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact pow_multiplicity_dvd _ _

end support_finite_sum_bounded_result

theorem support_finite_sum_bounded_result : alias_support_finite_sum_bounded := by
  intro F _ _ P
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hS : (Function.support P.restricted_degree).Finite := by
    have hfin := Ideal.finite_factors (R := 𝓞 F) (I := differentIdeal ℤ (𝓞 F)) hD
    refine (hfin.preimage FinitePlace.maximalIdeal_injective.injOn).subset ?_
    intro l hl
    simp only [Function.mem_support, Set.mem_preimage, Set.mem_ofPred_eq] at hl ⊢
    rw [support_finite_sum_bounded_result.valuation_ratio_of_places] at hl
    have h1 : support_finite_sum_bounded_result.ex P l - 1 ≠ 0 := by
      intro h; apply hl; simp [h]
    exact (dvd_pow_self _ h1).trans (support_finite_sum_bounded_result.maximal_ideal_pow_dvd_different P l)
  refine ⟨hS, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hS.coe_toFinset.symm.subset]
  set s := hS.toFinset
  have H_product_rule : (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (support_finite_sum_bounded_result.ex P l - 1)) ∣
      differentIdeal ℤ (𝓞 F) := by
    refine Finset.prod_dvd_of_coprime ?_ (fun l _ => support_finite_sum_bounded_result.maximal_ideal_pow_dvd_different P l)
    intro a _ b _ hab
    refine IsCoprime.pow ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne a.maximalIdeal.isMaximal b.maximalIdeal.isMaximal
      (fun h => hab (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)))
  have hn : Ideal.absNorm (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (support_finite_sum_bounded_result.ex P l - 1)) ∣
      (discr F).natAbs := by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd H_product_rule)
  rw [map_prod] at hn
  simp only [map_pow] at hn
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) hn
  have hpos : ∀ l : FinitePlace F, (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal :=
    fun l => by linarith [support_finite_sum_bounded_result.abs_norm_gt_one_prime_exponent_and_different_ideal l]
  have hsum : ∑ l ∈ s, P.restricted_degree l = Real.log (((∏ l ∈ s,
      Ideal.absNorm l.maximalIdeal.asIdeal ^ (support_finite_sum_bounded_result.ex P l - 1) : ℕ) : ℝ)) := by
    push_cast
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [support_finite_sum_bounded_result.valuation_ratio_of_places, Real.log_pow, index_shift_fn]
    · intro l _
      exact pow_ne_zero _ (hpos l).ne'
  rw [hsum, safe_pair_index]
  have hd : (((discr F).natAbs : ℕ) : ℝ) = |(discr F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hd]
  apply Real.log_le_log
  · push_cast
    exact Finset.prod_pos fun l _ => pow_pos (hpos l) _
  · exact_mod_cast hle

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
