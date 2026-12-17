import Proofs.number_field_height_approx

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open NumberField Module height_bound_monomial_system
open scoped nonZeroDivisors

namespace different_ideal_discriminant

variable (F : Type) [Field F] [NumberField F]

abbrev different_ideal_as_fractional : FractionalIdeal (𝓞 F)⁰ F :=
  (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)

lemma different_ideal_ne_zero : different_ideal_as_fractional F ≠ 0 := by
  rw [different_ideal_as_fractional, ne_eq, FractionalIdeal.coeIdeal_eq_zero]
  exact differentIdeal_ne_bot

lemma abs_norm_different_eq_discriminant : ((FractionalIdeal.absNorm (different_ideal_as_fractional F) : ℚ) : ℝ) = |(discr F :
    ℝ)| := by
  rw [different_ideal_as_fractional, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
  simp [Nat.cast_natAbs]

lemma house_degree_nonneg : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  unfold normalized_log_discriminant_algebraic_number_theory_minkowski
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := discr_ne_zero F
  have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  exact this

lemma exp_minkowski_const_pow_rank_eq_disc : Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) ^ finrank ℚ F = |(discr F : ℝ)| := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  rw [← Real.exp_nat_mul, normalized_log_discriminant_algebraic_number_theory_minkowski, mul_div_cancel₀ _ hd.ne', Real.exp_log hD]

lemma prod_exp_minkowski_const_eq_disc : ∏ w : InfinitePlace F, Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) ^ w.mult = |(discr F : ℝ)| := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, exp_minkowski_const_pow_rank_eq_disc]

lemma trace_form_dual_membership {x : F} (hx : ∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) :
    x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  obtain ⟨m, hm⟩ := hx y
  exact ⟨m, by rw [Algebra.traceForm_apply, hm]; simp⟩

lemma different_mul_dual_subset_integral {u x : F} (hu : u ∈ different_ideal_as_fractional F)
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    u * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have h := FractionalIdeal.mul_mem_mul hu hx
  rwa [different_ideal_as_fractional, coeIdeal_differentIdeal ℤ ℚ F (𝓞 F),
    inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h

lemma house_bound_from_places {x : F} {r : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ r) : house x ≤ r := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  exact h (InfinitePlace.mk φ)

lemma log_six_linear_bound {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    Real.log 6 + 2 * L + 2 * R ≤ 3 * (1 + L + R) := by
  have reduction_coordinate_height_dichotomy : Real.log 6 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp 1
    calc (6 : ℝ) ≤ (1 + 1) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [mul_nonneg hL hR]

end different_ideal_discriminant

open different_ideal_discriminant in
theorem bounded_approximation_implies_trace_integrality : different_ideal_discriminant := by
  intro hB F _ _
  set N : InfinitePlace F → ℝ := fun _ => Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)
  obtain ⟨u, hu, hw⟩ := hB F (different_ideal_as_fractional F) N (different_ideal_ne_zero F) (fun _ => Real.exp_pos _)
    (by rw [abs_norm_different_eq_discriminant, prod_exp_minkowski_const_eq_disc])
  obtain ⟨δ, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr finrank_pos
  have hR := house_degree_nonneg F
  have hμ : 0 < approximation_constant F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    unfold approximation_constant; positivity
  refine ⟨δ, ?_, ?_, fun x hx => ?_⟩
  · rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have := (hw w).1
    simp only [N, map_zero] at this
    linarith
  · have hh : house ((δ : 𝓞 F) : F) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
      apply house_bound_from_places F fun w => (hw w).2.trans (le_of_eq ?_)
      simp only [N, approximation_constant]
      rw [show 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F = normalized_log_discriminant_algebraic_number_theory_minkowski F + normalized_log_discriminant_algebraic_number_theory_minkowski F by ring, Real.exp_add]
      ring
    have h1 : (1 : ℝ) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
      have := Real.one_le_exp (by linarith : 0 ≤ 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F)
      nlinarith
    calc log_house δ ≤ Real.log (6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
          Real.log_le_log (by positivity) (max_le h1 hh)
      _ = Real.log 6 + 2 * Real.log (finrank ℚ F) + 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_exp]
          push_cast; ring
      _ ≤ 3 * height_offset F := log_six_linear_bound (Real.log_nonneg hd) hR
  · exact (FractionalIdeal.mem_one_iff _).mp (different_mul_dual_subset_integral F hu (trace_form_dual_membership F hx))
