import Proofs.bounded_approximation_2

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 Module NumberField Height IsDedekindDomain Polynomial

theorem finite_places_not_vanishing_finite {F : Type} [Field F] [NumberField F] {f : F[X]} (hf : f.Monic) (sep : f.Separable) :
    {w : FinitePlace F | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w}.Finite := by
  have affine_ratio_map : f.discr ≠ 0 := by
    rcases (Polynomial.zero_le_degree_iff.2 hf.ne_zero).eq_or_lt with h | h
    · rw [Polynomial.eq_C_of_degree_eq_zero h.symm, discr_C]
      exact one_ne_zero
    · intro e
      have h₁ := resultant_deriv h
      rw [e, mul_zero, ← natDegree_derivative f] at h₁
      exact resultant_ne_zero f _ sep h₁
  refine ((FinitePlace.hasFiniteMulSupport affine_ratio_map).union (f.support.finite_toSet.biUnion
    (t := fun i => {w : FinitePlace F | w (f.coeff i) ≠ 1}) fun i hi =>
      FinitePlace.hasFiniteMulSupport (mem_support_iff.1 hi))).subset fun w hw => ?_
  by_contra no
  simp only [Set.mem_union, Function.mem_mulSupport, Set.mem_iUnion, not_or, not_not, not_exists, Set.mem_ofPred_eq] at no
  refine hw ⟨1, 0, 1, f, one_ne_zero, by simp, hf, fun i => ?_, no.1⟩
  by_cases hi : i ∈ f.support
  · exact (no.2 i hi).le
  · simp [notMem_support_iff.1 hi]

theorem finite_bad_locus_implies_main_bound (auxiliary_transfer_and_pair_spectrum : pair_existence_and_spectrum) (lines : separable_polynomial_pair_statement) (red : valuation_ring_pair_statement)
    (ring : ∀ (F : Type) [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (c : F),
      c ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l c ≤ 1) : finite_bad_locus_property_field_extension_valuation_3 := by
  intro F _ _ P
  obtain zero | pos := P.C.genus_2.eq_zero_or_pos
  · obtain ⟨u, f, hu⟩ := ((lines F).1 P).1.1 zero
    refine ((finite_places_not_vanishing_finite hu.2.2.1 (((lines F).1 P).2 u f hu).1).image FinitePlace.maximalIdeal).subset
      fun l hl => ⟨FinitePlace.mk l, fun good => hl ?_, FinitePlace.maximalIdeal_mk l⟩
    exact ((red F P (FinitePlace.mk l) _ (ring F l)).2 u f hu).2 good
  · obtain ⟨S, hS⟩ := (auxiliary_transfer_and_pair_spectrum F).2 P pos
    exact S.finite_toSet.subset fun l hl => by_contra fun no => hl (hS l no)

theorem pair_bound_formula {F : Type} [Field F] [NumberField F] {P : Pair F} (fin : P.bad_locus.Finite) (a B : ℝ) :
    P.good_outside_finset fin.toFinset ∧ bound fin.toFinset a a B = finrank ℚ F * (a * P.arithmetic_invariant) + B := by
  refine ⟨fun l hl => by_contra fun no => hl (fin.mem_toFinset.2 no), ?_⟩
  have : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [bound, Pair.arithmetic_invariant, finsum_mem_eq_finite_toFinset_sum _ fin]
  field_simp

theorem bounded_approximation_from_height_bound (fin : finite_bad_locus_property_field_extension_valuation_3) (H : ∀ g n, 2 < 2 * g + n → height_bound_conjecture_field_extension_valuation g n) : bounded_approximation_conjecture := by
  rintro γ n d hn - hyp ε hε h ⟨Φ, ν, ν', s, r, k, c, composition_is_well_behaved, finite_set_of_pullbacks, hk, algebra_presentation_from_quadratic, all⟩
  obtain ⟨B, hB⟩ := H γ (n - 1) (by omega) Φ ν ν' s r k composition_is_well_behaved finite_set_of_pullbacks hk algebra_presentation_from_quadratic d ε hε
  refine ⟨|B| + c, fun F _ _ deg P gen card => ?_⟩
  obtain ⟨w, ⟨E, _, _, _, σ, t, i, a, b, h₁, h₂, h₃, h₄, rfl⟩, of_target⟩ := all F P gen card
  obtain ⟨good, eq⟩ := pair_bound_formula (fin F P) (1 + ε) B
  have le := hB F E P σ _ deg gen good t i a b h₁ h₂ h₃ h₄
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have pos : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have sub_fin_succ : (finrank ℚ F : ℝ) * finrank F E = finrank ℚ E := by exact_mod_cast finrank_mul_finrank ℚ F E
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : (logHeight a - logHeight b) / (k * finrank ℚ E) ≤ (1 + ε) * P.arithmetic_invariant + |B| := by
    rw [div_le_iff₀ (by positivity), ← sub_fin_succ]
    refine le.trans ?_
    rw [eq]
    have : B ≤ finrank ℚ F * |B| := (le_abs_self B).trans (le_mul_of_one_le_left (abs_nonneg B) one)
    calc _ ≤ k * finrank F E * (finrank ℚ F * ((1 + ε) * P.arithmetic_invariant) + finrank ℚ F * |B|) := by gcongr
      _ = _ := by ring
  linarith [(abs_le.1 of_target).2]

end bounded_height_framework.smooth_proper_integral_curve
