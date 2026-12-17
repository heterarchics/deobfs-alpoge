module
public import Proofs.number_field_height_extension
public import Proofs.height_bound_homogeneous_systems

@[expose] public section

namespace bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

open Height Module MvPolynomial


theorem aeval_homogeneous_scaling_ring_localization_derivation {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (c : A) (v : σ → A) :
    aeval (fun k ↦ c * v k) p = c ^ n * aeval v p := by
  classical
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hp.degree_eq_sum_deg_support hd]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem aeval_commutes_with_ring_hom_ring_localization_derivation {σ A B : Type*} [Field A] [Field B] [CharZero A] [CharZero B] (f : A →+* B)
    (v : σ → A) (p : MvPolynomial σ ℚ) : f (aeval v p) = aeval (fun k ↦ f (v k)) p :=
  comp_aeval_apply v f.toRatAlgHom p

theorem height_bound_from_polynomial_relations {ι κ : Type*} [Finite ι] [Finite κ] (T : ℕ) (m : ι → ℕ)
    (Q : ι → ℕ → MvPolynomial κ ℚ) (hQ : ∀ i j, (Q i j).IsHomogeneous (j * T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Type) [Field L] [NumberField L] (φ : L →+* ℂ) (x : ι → L) (w : κ → L) (s t : ℂ),
      s ≠ 0 → t ≠ 0 → w ≠ 0 →
      (∀ i, (s * φ (x i)) ^ m i + ∑ j ∈ Finset.range (m i),
        aeval (fun k => t * φ (w k)) (Q i (m i - j)) * (s * φ (x i)) ^ j = 0) →
        logHeight x ≤ T * logHeight w + C * finrank ℚ L := by
  obtain ⟨C, valuation_compat_3, hC⟩ := logHeight_bound_homogeneous_system T m Q hQ
  refine ⟨C, valuation_compat_3, fun L _ _ φ x w s t hs ht hw hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [logHeight_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _))
      (mul_nonneg valuation_compat_3 (Nat.cast_nonneg _))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ℂ, s = ρ * t ^ T := ⟨s / t ^ T, (div_mul_cancel₀ _ (pow_ne_zero _ ht)).symm⟩
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul hs
  have v_le_bound_expr : ∀ i, (ρ * φ (x i)) ^ m i + ∑ j ∈ Finset.range (m i),
      φ (aeval w (Q i (m i - j))) * (ρ * φ (x i)) ^ j = 0 := by
    intro i
    have h : t ^ (T * m i) * ((ρ * φ (x i)) ^ m i + ∑ j ∈ Finset.range (m i),
        φ (aeval w (Q i (m i - j))) * (ρ * φ (x i)) ^ j) = 0 := by
      rw [← hx i, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [aeval_homogeneous_scaling_ring_localization_derivation (hQ i _), aeval_commutes_with_ring_hom_ring_localization_derivation]
        have hj' : T * m i = (m i - j) * T + T * j := by
          have := (Finset.mem_range.mp hj).le
          zify [this]
          ring
        rw [hj', pow_add]
        ring
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)
  let _ : Algebra L ℂ := φ.toAlgebra
  have hφ : ∀ a, algebraMap L ℂ a = φ a := fun _ ↦ rfl
  have hint : IsIntegral L (ρ * φ (x i₀)) := by
    refine ⟨Polynomial.X ^ m i₀ + ∑ j ∈ Finset.range (m i₀),
      Polynomial.C (aeval w (Q i₀ (m i₀ - j))) * Polynomial.X ^ j, ?_, ?_⟩
    · refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j hj ↦ ?_
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
    · rw [← Polynomial.aeval_def]
      simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hφ]
      exact v_le_bound_expr i₀
  have is_integral_rho : IsIntegral L ρ := by
    have := hint.mul (isIntegral_algebraMap (R := L) (x := (x i₀)⁻¹))
    rwa [hφ, map_inv₀, mul_assoc, mul_inv_cancel₀ ((map_ne_zero φ).mpr hi₀), mul_one] at this
  let L' := IntermediateField.adjoin L {ρ}
  have : FiniteDimensional L L' := IntermediateField.adjoin.finiteDimensional is_integral_rho
  have : NumberField L' := NumberField.of_module_finite L L'
  let r : L' := ⟨ρ, IntermediateField.mem_adjoin_simple_self L ρ⟩
  have hr : r ≠ 0 := fun h ↦ hρ (congrArg Subtype.val h)
  have hw' : algebraMap L L' ∘ w ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    exact Function.ne_iff.mpr ⟨k, by simpa using hk⟩
  have heq : ∀ i, (r • (algebraMap L L' ∘ x)) i ^ m i + ∑ j ∈ Finset.range (m i),
      aeval (algebraMap L L' ∘ w) (Q i (m i - j)) * (r • (algebraMap L L' ∘ x)) i ^ j = 0 := by
    intro i
    apply (algebraMap L' ℂ).injective
    have hc : ∀ a : L, algebraMap L' ℂ (algebraMap L L' a) = φ a := fun _ ↦ rfl
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, aeval_commutes_with_ring_hom_ring_localization_derivation (algebraMap L' ℂ), hc, ← aeval_commutes_with_ring_hom_ring_localization_derivation φ]
    exact v_le_bound_expr i
  have h := hC L' (r • (algebraMap L L' ∘ x)) (algebraMap L L' ∘ w) hw' heq
  rw [logHeight_smul_eq_logHeight _ hr, logHeight_extension_linear, logHeight_extension_linear,
    ← Module.finrank_mul_finrank ℚ L L'] at h
  have hd : (0 : ℝ) < finrank L L' := Nat.cast_pos.mpr Module.finrank_pos
  push_cast at h
  nlinarith [logHeight_nonneg x, logHeight_nonneg w]

end bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3
