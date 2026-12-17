module

public import Proofs.positive_type_character
public import Proofs.prod_pow_identities
public import Proofs.galois_dedekind_zeta
public import Proofs.mellin_fract_indicator

@[expose] public section

namespace spectral_character_approximation.l_function_analytic

open NumberField

private theorem ideal_abs_norm_of_span (a : 𝓞 ℚ) :
    Ideal.absNorm (Ideal.span {a}) = (Rat.ringOfIntegersEquiv a).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  have ha : ((Rat.ringOfIntegersEquiv a : ℤ) : 𝓞 ℚ) = a := by
    have h := map_intCast Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv a)
    rw [Int.cast_id, RingEquiv.symm_apply_apply] at h
    exact h.symm
  calc Algebra.norm ℤ a
      = Algebra.norm ℤ (algebraMap ℤ (𝓞 ℚ) (Rat.ringOfIntegersEquiv a)) := by simp [ha]
    _ = Rat.ringOfIntegersEquiv a ^ Module.finrank ℤ (𝓞 ℚ) := Algebra.norm_algebraMap _
    _ = Rat.ringOfIntegersEquiv a := by
        rw [NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem unique_ideal_of_norm {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  haveI : IsPrincipalIdealRing (𝓞 ℚ) := classNumber_eq_one_iff.mp Rat.classNumber_eq
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun I J => Subtype.ext ?_⟩, ⟨⟨Ideal.span {(n : 𝓞 ℚ)}, ?_⟩⟩⟩
  · obtain ⟨I, hI⟩ := I
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := J
    simp only
    rw [← Submodule.IsPrincipal.span_singleton_generator I,
      ← Submodule.IsPrincipal.span_singleton_generator J] at *
    rw [ideal_abs_norm_of_span] at hI left_kernel_of_one_minus_eps
    rcases Int.natAbs_eq_natAbs_iff.mp (hI.trans left_kernel_of_one_minus_eps.symm) with h | h
    · rw [Rat.ringOfIntegersEquiv.injective h]
    · have h' : Submodule.IsPrincipal.generator I = -Submodule.IsPrincipal.generator J :=
        Rat.ringOfIntegersEquiv.injective (by rw [h, map_neg])
      rw [h']
      exact Ideal.span_singleton_neg _
  · rw [ideal_abs_norm_of_span, map_natCast, Int.natAbs_natCast]

private theorem dedekind_zeta_eq_riemann {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, dedekindZeta]
  refine LSeries_congr (fun {n} hn => ?_) s
  simp only [unique_ideal_of_norm hn, Nat.cast_one, Pi.one_apply]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem differentiable_function_nonvanishing_at_half (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (factorization_eq_2 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_triviality_indicator (1 : (⊤ : Subgroup Gal(M/ℚ)) →* ℂˣ) *
      Complex.exp (L_function_series (induced_character (⊤ : Subgroup Gal(M/ℚ)) 1) s)) :
    F (1 / 2) ≠ 0 := by
  have hG : ∀ s : ℂ, 1 < s.re → F s = (s - 1) * riemannZeta s := by
    intro s hs
    have h1 : character_triviality_indicator (1 : (⊤ : Subgroup Gal(M/ℚ)) →* ℂˣ) = 1 := by simp [character_triviality_indicator]
    have h2 : induced_character (⊤ : Subgroup Gal(M/ℚ)) 1 = fun _ => (1 : ℂ) := funext top_trivial_one
    rw [factorization_eq_2 s hs, h1, pow_one, h2, spectral_character_approximation.galois_l_function.exp_of_galois_sum_equals_dedekind_zeta (K := ℚ) (L := M) hs,
      dedekind_zeta_eq_riemann hs]
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp) 1).isPreconnected
  have hFa : AnalyticOnNhd ℂ F ({1}ᶜ : Set ℂ) :=
    hF.differentiableOn.analyticOnNhd isOpen_compl_singleton
  have w_analytic_at : AnalyticOnNhd ℂ (fun s => (s - 1) * riemannZeta s) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd (fun s hs => ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hs))).differentiableWithinAt)
      isOpen_compl_singleton
  have h2U : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  have homogeneous_form_eval_diophantine_approximation_main_2 : F =ᶠ[nhds (2 : ℂ)] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact hG s hs
  have heq := hFa.eqOn_of_preconnected_of_eventuallyEq w_analytic_at hU h2U homogeneous_form_eval_diophantine_approximation_main_2
  have half_r_s_eq : (1 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  rw [heq half_r_s_eq]
  have hz : riemannZeta ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    additive_combinatorics_sieve.riemann_zeta_nonvanishing_strip (by norm_num) (by norm_num)
  refine mul_ne_zero (by norm_num) ?_
  simpa using hz

end spectral_character_approximation.l_function_analytic
