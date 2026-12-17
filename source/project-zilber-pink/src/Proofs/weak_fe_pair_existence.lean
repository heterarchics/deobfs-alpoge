import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.log_space_fundamental_domain
import Proofs.real_place_product_def
import Proofs.poisson_functional_equation
import Proofs.fundamental_domain_mellin
import Proofs.fractional_ideal_unit_quotient

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem weak_fe_pair_existence (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (m_le_lambda : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = w a) :
    ∃ P : WeakFEPair ℂ, P.f = weighted_integral_over_fundamental_domain (Λ : Set K) w A ∧
      P.g = weighted_integral_over_fundamental_domain (dual_set_trace_integer (M : Set K)) (poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A ∧
      P.k = half_rank_plus_card K A ∧ P.ε = ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ∧
      P.f₀ = trivial_case_value K w A ∧ P.g₀ = trivial_case_value K (poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A := by
  classical
  obtain ⟨M', h_m_prime_ne_zero, hM'⟩ := fractional_ideal_nonzero_scaling_exists M hM
  have h_poisson_bound : ∀ b, ‖poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup
      (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := lattice_sum_bounded_by_B Λ M w B hw
  have zeta_continuity_2 := epstein_zeta_continuity Λ hΛ w B hw A
  have continuous_on_integral : ContinuousOn (weighted_integral_over_fundamental_domain (dual_set_trace_integer (M : Set K))
      (poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A)
      (Set.Ioi 0) := by
    rw [← hM']; exact epstein_zeta_continuity M' h_m_prime_ne_zero _ B h_poisson_bound A
  have h_frobenius_defect_eq : ∀ (S : FractionalIdeal (𝓞 K)⁰ K), S ≠ 0 → ∀ (u : K → ℂ), (∀ a, ‖u a‖ ≤ B) →
      ∀ r : ℝ, (fun t ↦ weighted_integral_over_fundamental_domain (S : Set K) u A t - trivial_case_value K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ t ^ r) := by
    intro S hS u hu r
    obtain ⟨C, c, hc, hb⟩ := epstein_zeta_exponential_decay S hS u B hu A
    have h1 : (fun t : ℝ ↦ weighted_integral_over_fundamental_domain (S : Set K) u A t - trivial_case_value K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ Real.exp (-c * t)) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hb t ht
    exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
  have hk : 0 < half_rank_plus_card K A := by
    have h1 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have h2 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    unfold half_rank_plus_card
    linarith
  have hε : ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ≠ 0 := by
    refine div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero)) (mul_ne_zero ?_ ?_)
    · have : FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        fun h ↦ hΛ (FractionalIdeal.absNorm_eq_zero_iff.mp h)
      exact_mod_cast this
    · refine Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr ?_))
      exact_mod_cast discr_ne_zero K
  refine ⟨{ f := weighted_integral_over_fundamental_domain (Λ : Set K) w A
            g := weighted_integral_over_fundamental_domain (dual_set_trace_integer (M : Set K)) (poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            k := half_rank_plus_card K A
            ε := ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
              ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)))
            f₀ := trivial_case_value K w A
            g₀ := trivial_case_value K (poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            hf_int := zeta_continuity_2.locallyIntegrableOn measurableSet_Ioi
            hg_int := continuous_on_integral.locallyIntegrableOn measurableSet_Ioi
            hk := hk
            hε := hε
            h_feq := fun x hx ↦ by
              rw [smul_eq_mul]
              exact functional_equation_under_unit_action Λ M hΛ hM m_le_lambda A w B hper hw hunit x hx
            hf_top := h_frobenius_defect_eq Λ hΛ w hw
            hg_top := fun r ↦ by
              have := h_frobenius_defect_eq M' h_m_prime_ne_zero _ h_poisson_bound r
              rwa [hM'] at this }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end mellin_transform_zeta

end invariant_function_structure
