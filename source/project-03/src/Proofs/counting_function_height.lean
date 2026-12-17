import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace counting_function_height_spectrum
open NumberField IsDedekindDomain

theorem counting_function_eq_sum_log_abs_norm_finite_places {F : Type} [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (FinitePlace F)) :
    sum_log_abs_norm_places (S : Set (FinitePlace F)) =
      ∑ l ∈ S.image FinitePlace.maximalIdeal, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [sum_log_abs_norm_places, finsum_mem_coe_finset, Finset.sum_image]
  intro a _ b _ h
  exact FinitePlace.maximalIdeal_injective h

theorem counting_function_eq_sum_log_abs_norm_height_one_spectrum {F : Type} [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))] [DecidableEq (FinitePlace F)]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sum_log_abs_norm_places ((S.image FinitePlace.mk : Finset (FinitePlace F)) : Set (FinitePlace F)) =
      ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [counting_function_eq_sum_log_abs_norm_finite_places, Finset.image_image]
  have h : (FinitePlace.maximalIdeal ∘ FinitePlace.mk : HeightOneSpectrum (𝓞 F) → _) = id :=
    funext FinitePlace.maximalIdeal_mk
  rw [h, Finset.image_id]

theorem invariant_uniqueness (hF : herbrand_rank_characterization_field_extension_valuation_2) {k K : Type} [Field k] [PerfectField k] [Field K]
    [Algebra k K] {g g' : ℕ} (h : transcendental_growth_condition k K g) (h' : transcendental_growth_condition k K g') : g = g' :=
  (((hF k K).1 g).1 h).2.symm.trans (((hF k K).1 g').1 h').2

end counting_function_height_spectrum

theorem instance_field_extension_valuation_4 : eight_prop_implication_chain_field_extension_valuation := by
  classical
  intro hFG h_symplectic_invariance hW computable_expression hCE h_sigma_eval_sub hPR g r ε B
  constructor
  · intro hI F E K _ _ _ _ _ _ _ j S hr hK ht h_main_bound_3 m hm
    obtain ⟨C, ⟨e⟩⟩ := hCE F K (((hFG F K).1 g).1 hK).1
    have strong_kernel_prop : C.genus_2 = g :=
      counting_function_height_spectrum.invariant_uniqueness hFG (hW F C).2.2.1 ((h_symplectic_invariance F C.field K e g).1 hK)
    obtain ⟨t, ht⟩ := ht
    obtain ⟨x, hx⟩ :=
      (computable_expression F C).2.1 (j.comp (e : C.field →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
    have cone_satisfaction_2 : C.good_outside_finset (S.image NumberField.FinitePlace.maximalIdeal) := by
      intro l hl
      have hw : NumberField.FinitePlace.mk l ∉ S := fun h =>
        hl (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.maximalIdeal_mk l⟩)
      have hr' := (h_symplectic_invariance F C.field K e g).2.1 _ (h_main_bound_3 _ hw)
      rw [← strong_kernel_prop] at hr'
      exact (h_sigma_eval_sub F C (NumberField.FinitePlace.mk l) _ (hPR F l)).2 hr'
    have h := hI F E C x (j.comp (e : C.field →ₐ[F] K)) _ hr strong_kernel_prop hx cone_satisfaction_2 m hm
    rwa [(h_symplectic_invariance F C.field K e g).2.2 j, ← counting_function_height_spectrum.counting_function_eq_sum_log_abs_norm_finite_places] at h
  · intro hP F E _ _ _ _ _ C x j S hr hg hx cone_satisfaction_2 m hm
    have hW' := (hW F C).2.2.1
    rw [hg] at hW'
    have h := hP F E C.field j (S.image NumberField.FinitePlace.mk) hr hW' hx.1 ?_ m hm
    · rwa [counting_function_height_spectrum.counting_function_eq_sum_log_abs_norm_height_one_spectrum] at h
    · intro w hw
      have hl : w.maximalIdeal ∉ S := fun h =>
        hw (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.mk_maximalIdeal w⟩)
      have hr' := (h_sigma_eval_sub F C (NumberField.FinitePlace.mk w.maximalIdeal) _ (hPR F _)).1 (cone_satisfaction_2 _ hl)
      rwa [NumberField.FinitePlace.mk_maximalIdeal, hg] at hr'

end bounded_height_framework.smooth_proper_integral_curve
