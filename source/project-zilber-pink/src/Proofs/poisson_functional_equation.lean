import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.log_space_fundamental_domain
import Proofs.real_place_product_def
import Proofs.poisson_lattice_summation
import Proofs.weighted_analytic_order_sum
import Proofs.log_space_weight_map
import Proofs.fractional_ideal_unit_quotient

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma product_exp_identity (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) (t : ℝ)
    (ht : 0 < t) :
    (∏ v ∈ A, Real.exp (log_space_weight y v.1 / 2)) *
        ((∏ v : InfinitePlace K, (1 / t * log_space_weight_exp y v) ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (1 / t * log_space_weight_exp y v.1)⁻¹) =
      t ^ half_rank_plus_card K A * ∏ v ∈ A, Real.exp (log_space_weight (-y) v.1 / 2) := by
  have hY : ∀ v, 1 / t * log_space_weight_exp y v = Real.exp (log_space_weight y v - Real.log t) := by
    intro v
    rw [Real.exp_sub, Real.exp_log ht, log_space_weight_exp]
    field_simp
  simp_rw [hY, ← Real.exp_mul, ← Real.exp_neg, log_map_neg, ← Real.exp_sum, ← Real.exp_add,
    Real.rpow_def_of_pos ht]
  rw [← Real.exp_add]
  congr 1
  have h1 : ∑ v : InfinitePlace K, (log_space_weight y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    calc ∑ v : InfinitePlace K, (log_space_weight y v - Real.log t) * (-(v.mult : ℝ) / 2)
        = ∑ v : InfinitePlace K, (-(1 / 2) * ((v.mult : ℝ) * log_space_weight y v) +
            (Real.log t / 2) * (v.mult : ℝ)) := Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = -(1 / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) * log_space_weight y v +
            (Real.log t / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
          rw [weighted_sum_of_coefficients_zero, ← Nat.cast_sum, sum_mult_eq]
          ring
  have h2 : ∑ v ∈ A, -(log_space_weight y v.1 - Real.log t) =
      (A.card : ℝ) * Real.log t - ∑ v ∈ A, log_space_weight y v.1 := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : ∑ v ∈ A, -log_space_weight y v.1 / 2 = -(∑ v ∈ A, log_space_weight y v.1) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h1, h2, h3, ← Finset.sum_div, half_rank_plus_card]
  ring

private lemma poisson_summation_with_twist (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (m_le_lambda : M ≤ Λ) (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B) (t : ℝ) (ht : 0 < t)
    (y : logSpace K) :
    real_place_exp_product A y * scaled_length (Λ : Set K) w A (fun v ↦ 1 / t * log_space_weight_exp y v) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ half_rank_plus_card K A : ℝ) : ℂ)) *
        (real_place_exp_product A (-y) * scaled_length (dual_set_trace_integer (M : Set K))
          (poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * log_space_weight_exp (-y) v)) := by
  have hpos : ∀ v, 0 < 1 / t * log_space_weight_exp y v := fun v ↦ by unfold log_space_weight_exp; positivity
  have hinv : (fun v ↦ (1 / t * log_space_weight_exp y v)⁻¹) = fun v ↦ t * log_space_weight_exp (-y) v := by
    funext v
    simp only [log_space_weight_exp, log_map_neg, Real.exp_neg]
    field_simp
  rw [poisson_summation_ideal_lattice Λ M hΛ hM m_le_lambda A w B hper hw _ hpos, hinv]
  have hs := congrArg (fun r : ℝ ↦ (r : ℂ)) (product_exp_identity A y t ht)
  simp only [Complex.ofReal_mul] at hs
  unfold real_place_exp_product
  simp only [Complex.ofReal_mul]
  linear_combination ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * scaled_length (dual_set_trace_integer (M : Set K))
          (poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * log_space_weight_exp (-y) v)) * hs

theorem functional_equation_under_unit_action (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (m_le_lambda : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ht : 0 < t) :
    weighted_integral_over_fundamental_domain (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ half_rank_plus_card K A : ℝ) : ℂ)) *
        weighted_integral_over_fundamental_domain (dual_set_trace_integer (M : Set K)) (poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A t := by
  obtain ⟨M', -, m_prime_diagonal⟩ := fractional_ideal_nonzero_scaling_exists M hM
  set ŵ := poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
    with h_submodule
  have coeff_zero_nonzero : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ M', ŵ ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = ŵ a :=
    fun ε a ha ↦ lattice_sum_unit_scaling_identity Λ M hM m_le_lambda A w hper hunit ε a (by rw [← m_prime_diagonal]; exact ha)
  set h : logSpace K → ℂ := fun y ↦
    real_place_exp_product A y * scaled_length (dual_set_trace_integer (M : Set K)) ŵ A (fun v ↦ t * log_space_weight_exp y v) with hh
  have h_periodic_2 : ∀ (y : logSpace K) (ε : (𝓞 K)ˣ), h (y + logEmbedding K (Additive.ofMul ε)) = h y := by
    intro y ε
    simp only [hh]
    rw [← m_prime_diagonal]
    exact unit_invariance_of M' ŵ A coeff_zero_nonzero t y ε
  classical
  have hF : IsAddFundamentalDomain (unitLattice K).toAddSubgroup (fundamental_domain_log_space K)
      (volume : Measure (logSpace K)) := by
    unfold fundamental_domain_log_space
    have := ZSpan.isAddFundamentalDomain' ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))
      (volume : Measure (logSpace K))
    rwa [(basisUnitLattice K).ofZLatticeBasis_span ℝ] at this
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hmem : ∀ g ∈ unitLattice K, ∃ ε : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul ε) = g := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.mp hg
    exact ⟨Additive.toMul x, rfl⟩
  have hF' : IsAddFundamentalDomain (unitLattice K).toAddSubgroup
      (Neg.neg ⁻¹' fundamental_domain_log_space K) (volume : Measure (logSpace K)) :=
    hF.preimage_of_equiv (Measure.measurePreserving_neg _).quasiMeasurePreserving
      (e := Neg.neg) neg_bijective (fun g x ↦ by
        show -(((-g : (unitLattice K).toAddSubgroup) : logSpace K) + x) = (g : logSpace K) + -x
        simp only [AddSubgroup.coe_neg]
        abel)
  have key : weighted_integral_over_fundamental_domain (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ half_rank_plus_card K A : ℝ) : ℂ)) *
        ∫ y in fundamental_domain_log_space K, h (-y) := by
    unfold weighted_integral_over_fundamental_domain
    rw [← integral_const_mul]
    congr 1
    funext y
    exact poisson_summation_with_twist Λ M hΛ hM m_le_lambda A w B hper hw t ht y
  have hneg : ∫ y in fundamental_domain_log_space K, h (-y) = ∫ y in Neg.neg ⁻¹' fundamental_domain_log_space K, h y := by
    have := (Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (logSpace K)).measurableEmbedding (fun y ↦ h (-y)) (fundamental_domain_log_space K)
    simp only [neg_neg] at this
    exact this.symm
  have hfd : ∫ y in Neg.neg ⁻¹' fundamental_domain_log_space K, h y = ∫ y in fundamental_domain_log_space K, h y := by
    refine hF'.setIntegral_eq hF (fun g x ↦ ?_)
    obtain ⟨ε, hε⟩ := hmem g g.2
    show h ((g : logSpace K) + x) = h x
    rw [← hε, add_comm]
    exact h_periodic_2 x ε
  rw [key, hneg, hfd]
  rfl

end mellin_transform_zeta

end invariant_function_structure
