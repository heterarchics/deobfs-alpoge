module
public import Proofs.valuation_properties

@[expose] public section

namespace number_field_height_valuation_bounds

open NumberField IsDedekindDomain Real Height

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_of_one_is_zero_number_field_height_valuation_bounds (v : HeightOneSpectrum (𝓞 F)) : valuation_log_at v (1 : F) = 0 := by
  simp [valuation_log_at]

private lemma valuation_of_inverse_negates_number_field_height_valuation_bounds {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    valuation_log_at v x⁻¹ = -valuation_log_at v x := by
  have h := order_mul_additive_valuation_height_bounds_5 v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, valuation_of_one_is_zero_number_field_height_valuation_bounds] at h
  omega

private lemma max_k_zero_times_log_eq_log_plus {N : ℝ} (hN : 1 < N) (k : ℤ) :
    ((max k 0 : ℤ) : ℝ) * log N = log⁺ (N ^ k) := by
  have hl : 0 < log N := log_pos hN
  rw [show log⁺ (N ^ k) = max 0 (log (N ^ k)) from rfl, log_zpow]
  push_cast
  rw [max_mul_of_nonneg _ _ hl.le, zero_mul, max_comm]

private lemma finite_sum_log_plus_bounded_by_finite_support {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, log⁺ (FinitePlace.mk v x) ≤ ∑ᶠ w : FinitePlace F, log⁺ (w x) := by
  classical
  have hfin : (Function.support fun w : FinitePlace F ↦ log⁺ (w x)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, posLog_one])
  rw [← Finset.sum_image (f := fun w : FinitePlace F ↦ log⁺ (w x))
      (fun a _ b _ h ↦ FinitePlace.mk_eq_iff.mp h),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset ∪ s.image FinitePlace.mk)
      (fun w hw ↦ by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact Or.inl hw)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    fun _ _ _ ↦ posLog_nonneg

theorem negative_valuation_sum_bounded_by_log_height {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, ((max (-valuation_log_at v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  have log_height_bound : ∀ v ∈ s, ((max (-valuation_log_at v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      log⁺ (FinitePlace.mk v x) := by
    intro v _
    rw [finite_place_formula_number_field_height_valuation_bounds v hx, max_k_zero_times_log_eq_log_plus]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [Finset.sum_congr rfl log_height_bound, NumberField.logHeight₁_eq]
  refine (finite_sum_log_plus_bounded_by_finite_support hx s).trans (le_add_of_nonneg_left ?_)
  exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg

theorem positive_valuation_sum_bounded_by_log_height {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, ((max (valuation_log_at v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  have h := negative_valuation_sum_bounded_by_log_height (inv_ne_zero hx) s
  simp only [valuation_of_inverse_negates_number_field_height_valuation_bounds hx, neg_neg, logHeight₁_inv] at h
  exact h

end number_field_height_valuation_bounds
