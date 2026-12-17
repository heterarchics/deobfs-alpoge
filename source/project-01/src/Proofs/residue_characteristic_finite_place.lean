module
public import Proofs.specialization_congruence

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_assembly
open NumberField Module

namespace finite_place_residue_characteristic

variable {F : Type} [Field F] [NumberField F]

def residue_char_finite_place_residue_characteristic (w : FinitePlace F) : ℕ := ringChar (𝓞 F ⧸ w.maximalIdeal.asIdeal)

theorem mem_maximal_ideal_iff_char_dvd (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ residue_char_finite_place_residue_characteristic w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec _ n

theorem char_divides_abs_norm_finite_place_residue_characteristic (w : FinitePlace F) :
    residue_char_finite_place_residue_characteristic w ∣ Ideal.absNorm w.maximalIdeal.asIdeal :=
  (mem_maximal_ideal_iff_char_dvd w _).1 (Ideal.absNorm_mem _)

theorem finite_place_abs_norm_gt_one (w : FinitePlace F) : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem residue_char_is_prime_finite_place_residue_characteristic (w : FinitePlace F) : (residue_char_finite_place_residue_characteristic w).Prime := by
  have := w.maximalIdeal.isPrime
  refine (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.maximalIdeal.asIdeal) (residue_char_finite_place_residue_characteristic w)).resolve_right ?_
  intro h
  have := char_divides_abs_norm_finite_place_residue_characteristic w
  rw [h, zero_dvd_iff] at this
  exact absurd this (finite_place_abs_norm_gt_one w).ne_bot

theorem char_le_abs_norm_finite_place_residue_characteristic (w : FinitePlace F) : residue_char_finite_place_residue_characteristic w ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  Nat.le_of_dvd (by have := finite_place_abs_norm_gt_one w; omega) (char_divides_abs_norm_finite_place_residue_characteristic w)

theorem finite_place_norm_multiplicity_product_eq_one (w : FinitePlace F) {n : ℕ} (hn : n ≠ 0) :
    w (n : F) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {(n : 𝓞 F)}) = 1 := by
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (n : 𝓞 F)) (Nat.cast_ne_zero.mpr hn)
  simpa using h

theorem multiplicity_equals_ramification_index (w : FinitePlace F) :
    multiplicity w.maximalIdeal.asIdeal (Ideal.span {((residue_char_finite_place_residue_characteristic w : ℕ) : 𝓞 F)}) =
      w.maximalIdeal.asIdeal.ramificationIdx ℤ := by
  have := w.maximalIdeal.isPrime
  have hq : Prime (residue_char_finite_place_residue_characteristic w : ℤ) := Nat.prime_iff_prime_int.mp (residue_char_is_prime_finite_place_residue_characteristic w)
  have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(residue_char_finite_place_residue_characteristic w : ℤ)}) :=
    (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top hq).mpr
      (by simpa using (mem_maximal_ideal_iff_char_dvd w (residue_char_finite_place_residue_characteristic w)).2 dvd_rfl)
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (Ideal.span {(residue_char_finite_place_residue_characteristic w : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span {((residue_char_finite_place_residue_characteristic w : ℕ) : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have kernel_nonzero : (Ideal.span {(residue_char_finite_place_residue_characteristic w : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (residue_char_is_prime_finite_place_residue_characteristic w).ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ kernel_nonzero, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]

theorem finite_place_eval_equals_norm_inv_ramification (w : FinitePlace F) :
    w (residue_char_finite_place_residue_characteristic w : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      w.maximalIdeal.asIdeal.ramificationIdx ℤ)⁻¹ := by
  have h := finite_place_norm_multiplicity_product_eq_one w (residue_char_is_prime_finite_place_residue_characteristic w).ne_zero
  rw [multiplicity_equals_ramification_index] at h
  exact eq_inv_of_mul_eq_one_left h

end finite_place_residue_characteristic

open finite_place_residue_characteristic in
theorem finite_place_under : prime_selection_and_log_bound := by
  intro F _ _
  refine ⟨residue_char_finite_place_residue_characteristic, fun w => ⟨residue_char_is_prime_finite_place_residue_characteristic w, char_le_abs_norm_finite_place_residue_characteristic w, ?_, ?_, ?_⟩, ?_⟩
  ·
    have := w.maximalIdeal.isPrime
    rw [finite_place_eval_equals_norm_inv_ramification]
    have he : 1 ≤ w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
    have hN : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (finite_place_abs_norm_gt_one w).le
    have hq : (0 : ℝ) < (residue_char_finite_place_residue_characteristic w : ℝ) := by exact_mod_cast (residue_char_is_prime_finite_place_residue_characteristic w).pos
    apply inv_anti₀ hq
    calc (residue_char_finite_place_residue_characteristic w : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast char_le_abs_norm_finite_place_residue_characteristic w
      _ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hN he
  ·
    intro q' hq' kernel_nonzero
    have hnot : (q' : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
      rw [mem_maximal_ideal_iff_char_dvd]
      intro hd
      exact kernel_nonzero ((Nat.prime_dvd_prime_iff_eq (residue_char_is_prime_finite_place_residue_characteristic w) hq').mp hd).symm
    have h := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (q' : 𝓞 F)).mpr hnot
    rw [FinitePlace.norm_embedding_eq] at h
    simpa using h
  ·
    intro hd
    have := w.maximalIdeal.isPrime
    have hq : Prime (residue_char_finite_place_residue_characteristic w : ℤ) := Nat.prime_iff_prime_int.mp (residue_char_is_prime_finite_place_residue_characteristic w)
    have : Algebra.IsUnramifiedAt ℤ w.maximalIdeal.asIdeal :=
      (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hq).mp hd _ inferInstance
        (by simpa using (mem_maximal_ideal_iff_char_dvd w (residue_char_finite_place_residue_characteristic w)).2 dvd_rfl)
    rw [finite_place_eval_equals_norm_inv_ramification, Ideal.ramificationIdx_eq_one w.maximalIdeal.asIdeal ℤ, pow_one]
  ·
    intro m S hm
    classical
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hle : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
      have h := FinitePlace.norm_le_one (K := F) w.maximalIdeal (m : 𝓞 F)
      rw [map_natCast, FinitePlace.norm_embedding_eq] at h
      exact h
    have hpos : ∀ w : FinitePlace F, 0 < w (m : F) := fun w => FinitePlace.pos_iff.mpr hm0
    set U := S ∪ (FinitePlace.hasFiniteMulSupport hm0).toFinset with hU
    have hsub : Function.mulSupport (fun w : FinitePlace F => w (m : F)) ⊆ U := fun w hw =>
      Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw))
    have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F => w (m : F)) hsub
    rw [FinitePlace.prod_eq_inv_abs_norm hm0] at hp
    have hn : Algebra.norm ℚ (m : F) = (m : ℚ) ^ finrank ℚ F := by
      rw [← map_natCast (algebraMap ℚ F) m, Algebra.norm_algebraMap]
    rw [hn, abs_of_nonneg (by positivity)] at hp
    have hsum : ∑ w ∈ U, -Real.log (w (m : F)) = finrank ℚ F * Real.log m := by
      rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), ← hp]
      push_cast
      rw [Real.log_inv, Real.log_pow]
      ring
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun w _ _ => neg_nonneg.mpr (Real.log_nonpos (hpos w).le (hle w))

end bounded_height_framework_2.V.height_bound_assembly
