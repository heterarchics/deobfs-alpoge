module

public import Proofs.quadratic_field_height_bounds_5

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open NumberField Module Real MvPolynomial diophantine_approximation_height_bounds valuation_height_bounds_4.mordell_heights_and_laurent_derivatives

private def bounded_nonvanishing_property (N k d t : ℕ) (I : Ideal (MvPolynomial (Fin N) ℚ)) (n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, distinct_nonzero_tuple e →
    ideal_vanishes_at_height_bounds_special_sets I e → ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → eval x G ≠ 0 →
        ∑ i, normalized_log_height_height_bounds_special_sets (inverse_differences e (x i)) ≤ extended_height_sum e x +
          1 / ((t : ℝ) + 1) * normalized_log_height_height_bounds_special_sets (prepend_one_append e x) + (log |(discr L : ℝ)| / d + C)

private lemma bounded_nonvanishing_property.mono {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)} {n C n' C' : ℕ}
    (h : bounded_nonvanishing_property N k d t I n C) (hn : n ≤ n') (hC : C ≤ C') : bounded_nonvanishing_property N k d t I n' C' := by
  intro L _ _ hd e he hz
  obtain ⟨G, h_min_spec, h_gap_strict, hG⟩ := h L hd e he hz
  refine ⟨G, h_min_spec, h_gap_strict.trans hn, fun x hx scaled_denominator_result => (hG x hx scaled_denominator_result).trans ?_⟩
  gcongr

private lemma bounded_nonvanishing_base_case {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    (h : ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L), distinct_nonzero_tuple e → ¬ ideal_vanishes_at_height_bounds_special_sets I e) :
    bounded_nonvanishing_property N k d t I 0 0 :=
  fun L _ _ _ e he hz => (h L e he hz).elim

private lemma ideal_containment_preserved_by_vanishing {N : ℕ} {L : Type} [Field L] [CharZero L]
    {I : Ideal (MvPolynomial (Fin N) ℚ)} {f : MvPolynomial (Fin N) ℚ} {e : Fin N → L}
    (hI : ideal_vanishes_at_height_bounds_special_sets I e) (hf : aeval e f = 0) : ideal_vanishes_at_height_bounds_special_sets (I ⊔ Ideal.span {f}) e := by
  have hle : I ⊔ Ideal.span {f} ≤ RingHom.ker (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L) :=
    sup_le (fun p hp => RingHom.mem_ker.2 (hI p hp))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hf))
  exact fun p hp => RingHom.mem_ker.1 (hle hp)

private lemma ideal_strictly_increases {N : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    {f : MvPolynomial (Fin N) ℚ} (hf : f ∉ I) : I < I ⊔ Ideal.span {f} :=
  lt_of_le_of_ne le_sup_left fun h =>
    hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))

private lemma bounded_nonvanishing_inductive_step (hPL : auxiliary_polynomial_height_bound_height_bounds_special_sets linear_bound_t_over_d_plus_c) {N k d t : ℕ}
    {I : Ideal (MvPolynomial (Fin N) ℚ)} (hI : prime_ideal_conditions I)
    (ih : ∀ J, I < J → ∃ n C : ℕ, bounded_nonvanishing_property N k d t J n C) :
    ∃ n C : ℕ, bounded_nonvanishing_property N k d t I n C := by
  obtain ⟨G, C₀, ⟨μ, hμ⟩, hG⟩ := hPL N k d I hI (1 / ((t : ℝ) + 1)) (by positivity)
  obtain ⟨n, C, left_kernel_of_one_minus_eps⟩ := ih _ (ideal_strictly_increases hμ)
  refine ⟨max n G.totalDegree, max C ⌈C₀⌉₊, fun L _ _ hd e he hz => ?_⟩
  by_cases hc : aeval e (G.coeff μ) = 0
  · exact (left_kernel_of_one_minus_eps.mono (le_max_left _ _) (le_max_left _ _)) L hd e he (ideal_containment_preserved_by_vanishing hz hc)
  set φ := (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L).toRingHom
  refine ⟨map φ G, fun h => hc ?_, (Finset.sup_mono (support_map_subset _ _)).trans
    (le_max_right _ _), fun x hx scaled_denominator_result => ?_⟩
  · simpa [coeff_map, φ] using congrArg (fun p => p.coeff μ) h
  have hle := hG L hd e x hz he hx (by rwa [ring_hom_from_pq, ← eval_map])
  have hC : C₀ ≤ (max C ⌈C₀⌉₊ : ℕ) :=
    (Nat.le_ceil C₀).trans (by exact_mod_cast le_max_right C ⌈C₀⌉₊)
  simp only [linear_bound_t_over_d_plus_c] at hle
  linarith

private lemma bounded_nonvanishing_exists (hPL : auxiliary_polynomial_height_bound_height_bounds_special_sets linear_bound_t_over_d_plus_c) (N k d t : ℕ)
    (I : Ideal (MvPolynomial (Fin N) ℚ)) : ∃ n C : ℕ, bounded_nonvanishing_property N k d t I n C := by
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  by_cases hI : prime_ideal_conditions I
  · exact bounded_nonvanishing_inductive_step hPL hI ih
  by_cases hfg : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I
  · obtain ⟨f, g, hfg, hf, hg⟩ := hfg
    obtain ⟨n, C, hF⟩ := ih _ (ideal_strictly_increases hf)
    obtain ⟨n', C', hG⟩ := ih _ (ideal_strictly_increases hg)
    refine ⟨max n n', max C C', fun L _ _ hd e he hz => ?_⟩
    have h0 : aeval e f * aeval e g = 0 := by simpa using hz _ hfg
    rcases mul_eq_zero.1 h0 with h | h
    · exact hF.mono (le_max_left _ _) (le_max_left _ _) L hd e he (ideal_containment_preserved_by_vanishing hz h)
    · exact hG.mono (le_max_right _ _) (le_max_right _ _) L hd e he (ideal_containment_preserved_by_vanishing hz h)
  refine ⟨0, 0, bounded_nonvanishing_base_case fun L _ _ e he hz => hI ⟨?_, fun a ha => ?_,
    fun a b hab h => ?_⟩⟩
  · refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {f g} h => ?_⟩
    · simpa using hz 1 (htop ▸ Submodule.mem_top)
    · by_contra! kernel_nonzero
      exact hfg ⟨f, g, h, kernel_nonzero⟩
  · exact he.2 a (by simpa using hz _ ha)
  · exact he.1.ne hab (sub_eq_zero.1 (by simpa using hz _ h))

theorem eval_bound_existence_quadratic_field_height_bounds_2 : eval_bound_existence_quadratic_field_height_bounds_3 := by
  intro hPL N k d t
  obtain ⟨n, C, h⟩ := bounded_nonvanishing_exists hPL N k d t ⊥
  exact ⟨n, C, fun L _ _ hd e he => h L hd e he fun p hp => by simp [Ideal.mem_bot.1 hp]⟩

end valuation_height_bounds_4.quadratic_field_height_bounds
