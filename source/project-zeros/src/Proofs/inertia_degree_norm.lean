import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.height_one_spectrum_norm

namespace invariant_function_structure
namespace smooth_sum_bound_property

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma sum_divisibility_reindex_artin_l_function_frobenius (a f n : ℕ) (ha : 1 < a) (hf : 0 < f) (x : ℝ) :
    (∑ j ∈ Finset.Icc 1 n, if a ^ j = n ∧ f ∣ j then x else 0) =
      ∑ k ∈ Finset.Icc 1 n, if a ^ (f * k) = n then x else 0 := by
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => f * k) ?_ ?_ ?_ ?_
  · intro k hk kernel_nonzero_2
    have h1 : a ^ (f * k) = n := by
      by_contra h
      simp [h] at kernel_nonzero_2
    simp only [Finset.mem_Icc] at hk ⊢
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hf.ne' (by omega))
    · rw [← h1]
      exact (Nat.lt_pow_self ha).le
  · intro ceiling_quotient_formula _ _ degree_formula_local_embedding_approximation _ _ h
    exact Nat.eq_of_mul_eq_mul_left hf h
  · intro j hj kernel_nonzero_2
    have h1 : a ^ j = n ∧ f ∣ j := by
      by_contra h
      simp [h] at kernel_nonzero_2
    obtain ⟨k, rfl⟩ := h1.2
    simp only [Finset.mem_Icc] at hj
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hj
      · exact h
    refine ⟨k, ?_, ?_, rfl⟩
    · simp only [Finset.mem_Icc]
      constructor
      · exact hk
      · calc k ≤ f * k := Nat.le_mul_of_pos_left k hf
          _ ≤ n := hj.2
    · simpa [h1.1] using kernel_nonzero_2
  · intro k _ _
    simp [Nat.dvd_mul_right]

private lemma abs_norm_power_inertia_degree_artin_l_function_frobenius (w : HeightOneSpectrum (𝓞 L)) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 L) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(L/K), Ideal.absNorm_pow_inertiaDeg]

private lemma inertia_degree_positive_artin_l_function_frobenius (v : HeightOneSpectrum (𝓞 K)) :
    0 < v.asIdeal.inertiaDegIn (𝓞 L) :=
  Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(L/K))

private lemma height_one_ideal_abs_norm_gt_one_artin_l_function_frobenius {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

open scoped Classical in
theorem explicit_sum_formula_for_counting_function (n : ℕ) :
    spectrum_fiber_properties.ideal_power_sum_real L n = ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ j ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ j = n ∧ v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  have hL := spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := L) n
  have hK := spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) n
  unfold spectrum_fiber_properties.ideal_power_sum_real
  rw [finsum_eq_sum_of_support_subset _ (s := hL.toFinset) ?antisymmetric_bilinear_form,
    finsum_eq_sum_of_support_subset _ (s := hK.toFinset) ?extend_scalars_submodule_theta_series_lie_algebra]
  case antisymmetric_bilinear_form =>
    intro w hw
    rw [Function.mem_support] at hw
    obtain ⟨k, hk, kernel_nonzero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have h1 : Ideal.absNorm w.asIdeal ^ k = n := by
      by_contra h
      simp [h] at kernel_nonzero_2
    simp only [Finset.mem_Icc] at hk
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← h1]
    exact Nat.le_self_pow (by omega) _
  case extend_scalars_submodule_theta_series_lie_algebra =>
    intro v boolean_component_weight
    rw [Function.mem_support] at boolean_component_weight
    obtain ⟨j, hj, kernel_nonzero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero boolean_component_weight
    have h1 : Ideal.absNorm v.asIdeal ^ j = n := by
      by_contra h
      simp [h] at kernel_nonzero_2
    simp only [Finset.mem_Icc] at hj
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← h1]
    exact Nat.le_self_pow (by omega) _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => w.under (𝓞 K)) (t := hK.toFinset) ?maps]
  case maps =>
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw ⊢
    rw [abs_norm_power_inertia_degree_artin_l_function_frobenius (K := K) w] at hw
    exact le_trans (Nat.le_self_pow (inertia_degree_positive_artin_l_function_frobenius _).ne' _) hw
  refine Finset.sum_congr rfl fun v _ => ?_
  have last_component_7 : ∀ w ∈ hL.toFinset.filter (fun w => w.under (𝓞 K) = v),
      (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm w.asIdeal ^ k = n then
        Real.log (Ideal.absNorm w.asIdeal) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n
        then (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [abs_norm_power_inertia_degree_artin_l_function_frobenius (K := K) w, hw.2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul, Nat.cast_pow, Real.log_pow]
  rw [Finset.sum_congr rfl last_component_7, Finset.sum_const, nsmul_eq_mul]
  rw [sum_divisibility_reindex_artin_l_function_frobenius _ _ n (height_one_ideal_abs_norm_gt_one_artin_l_function_frobenius v) (inertia_degree_positive_artin_l_function_frobenius v)]
  have log_height_bound : ∀ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0) =
      ((v.asIdeal.primesOver (𝓞 L)).ncard : ℝ) *
        (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
          (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) := by
    intro k _
    split_ifs <;> push_cast <;> ring
  have hG : (∑ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0)) =
      ((v.asIdeal.primesOver (𝓞 L)).ncard : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
          (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl log_height_bound
  rw [hG]
  by_cases hc0 : (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) = 0
  · rw [hc0, mul_zero, mul_zero]
  congr 1
  obtain ⟨k, hk, kernel_nonzero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc0
  have h1 : Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n := by
    by_contra h
    simp [h] at kernel_nonzero_2
  simp only [Finset.mem_Icc] at hk
  have hle : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) = v →
      Ideal.absNorm w.asIdeal ≤ n := by
    intro w hw
    rw [abs_norm_power_inertia_degree_artin_l_function_frobenius (K := K) w, hw, ← h1]
    exact Nat.pow_le_pow_right (height_one_ideal_abs_norm_gt_one_artin_l_function_frobenius v).le (Nat.le_mul_of_pos_right _ (by omega))
  have h_set_eq_singleton : v.asIdeal.primesOver (𝓞 L) = (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal) ''
      ↑(hL.toFinset.filter (fun w => w.under (𝓞 K) = v)) := by
    ext Q
    constructor
    · rintro ⟨hQ, hlo⟩
      have kernel_nonzero_2 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
      let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ, kernel_nonzero_2⟩
      have hw : w.under (𝓞 K) = v :=
        HeightOneSpectrum.ext (hlo.over.symm : Q.under (𝓞 K) = v.asIdeal)
      exact ⟨w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hL.mem_toFinset.mpr (hle w hw), hw⟩),
        rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have exists_lift_with_decomposition : w.under (𝓞 K) = v := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal exists_lift_with_decomposition).symm⟩⟩
  rw [h_set_eq_singleton, Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h),
    Set.ncard_coe_finset]

end

end smooth_sum_bound_property
end invariant_function_structure
