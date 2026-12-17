import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.derivation_extension_norms
import Proofs.log_height_invariance
import Proofs.adic_valuation_spectrum

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.G.torsion_bound_main_results

open elliptic_torsion_conjecture elliptic_torsion_conjecture.G NumberField IsDedekindDomain IntermediateField

theorem height_one_spectrum_abs_norm_ge_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le

theorem mahler_measure_nonnegativity : G.mahler_measure_nonneg_formula := by
  intro F _ _ t h0 h1
  classical
  have h_coeff_eq_10 : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have log_sup_valuation_support_finite : ∀ x : F, x ≠ 0 → {w : HeightOneSpectrum (𝓞 F) | w.valuation F x ≠ 1}.Finite := by
    intro x hx
    have h2 : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
    refine (h2.image FinitePlace.maximalIdeal).subset ?_
    intro w hw
    refine ⟨FinitePlace.mk w, ?_, FinitePlace.maximalIdeal_mk w⟩
    simp only [Function.mem_mulSupport, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    intro h
    exact hw ((core_eq_one_iff_valuation_eq_one w x).1 h)
  have hfin : {w : HeightOneSpectrum (𝓞 F) | w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1}.Finite :=
    (log_sup_valuation_support_finite t h0).union (log_sup_valuation_support_finite _ h_coeff_eq_10)
  have hS : ∀ w, w ∈ hfin.toFinset ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1) := fun w => by simp
  have delta_bound_hypothesis : norm_product_height F t = ∏ w ∈ hfin.toFinset, (Ideal.absNorm w.asIdeal : ℝ) := by
    unfold norm_product_height
    rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset)]
    · apply Finset.prod_congr rfl
      intro w hw
      rw [if_pos ((hS w).1 hw)]
    · intro w hw
      by_contra hn
      apply (Function.mem_mulSupport.1 hw)
      rw [if_neg (fun h => hn (Finset.mem_coe.2 ((hS w).2 h)))]
  have nonvanishing_log_representation : Real.log (norm_product_height F t) = ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [delta_bound_hypothesis, Real.log_prod]
    intro w _
    have := height_one_spectrum_abs_norm_ge_one w
    linarith
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  refine ⟨?_, hfin.toFinset, hS, ?_⟩
  · unfold normalized_log_height_elliptic_torsion_conjecture
    rw [nonvanishing_log_representation]
    exact div_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg (height_one_spectrum_abs_norm_ge_one w)) hd.le
  · unfold normalized_log_height_elliptic_torsion_conjecture
    rw [nonvanishing_log_representation]

theorem sum_log_norm_bound_height_one_spectrum_valuation_properties : G.sum_log_norm_bound_height_bounds_and_derivations := by
  intro F _ _ m hm S hS
  classical
  have hdvd : ∏ w ∈ S, w.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    have := Finset.prod_primes_dvd (s := S.image (fun w => w.asIdeal)) (Ideal.span {(m : 𝓞 F)})
      (by
        intro a ha
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha
        exact w.prime)
      (by
        intro a ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
        exact Ideal.dvd_span_singleton.2 (hS w hw))
    rwa [Finset.prod_image (fun a _ b _ h => HeightOneSpectrum.ext h)] at this
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h2
  have h3 : ∏ w ∈ S, Ideal.absNorm w.asIdeal ≤ m ^ Module.finrank ℚ F := Nat.le_of_dvd (by positivity) h2
  have h4 : ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ≤ (m : ℝ) ^ Module.finrank ℚ F := by exact_mod_cast h3
  have h5 : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) :=
    Finset.prod_pos fun w _ => lt_of_lt_of_le one_pos (height_one_spectrum_abs_norm_ge_one w)
  calc ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) = Real.log (∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ)) := by
        rw [Real.log_prod]
        intro w _
        have := height_one_spectrum_abs_norm_ge_one w
        linarith
    _ ≤ Real.log ((m : ℝ) ^ Module.finrank ℚ F) := Real.log_le_log h5 h4
    _ = (Module.finrank ℚ F : ℝ) * Real.log m := by rw [Real.log_pow]


theorem height_one_spectrum_transfer_holds : G.height_one_spectrum_transfer_height_bounds_and_derivations := by
  intro E F _ _ _ _ φ w kronecker_delta_index c hc hφ y q T ⟨hy, hq, ht, hT⟩
  have hc0 : c ≠ 0 := hc.ne'
  have valuation_of_eval_bounded_by_one : ∀ x : E, Core.adic_abv_on_spectrum w (φ x) ≤ 1 → Core.adic_abv_on_spectrum kronecker_delta_index x ≤ 1 := by
    intro x hx
    rw [hφ] at hx
    exact (pow_le_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hc0).1 hx
  refine ⟨fun i => (core_le_one_iff_valuation_le_one_height_one_spectrum_valuation_properties _ _).1 (valuation_of_eval_bounded_by_one _ ((core_le_one_iff_valuation_le_one_height_one_spectrum_valuation_properties _ _).2 (hy i))),
    fun i => (core_le_one_iff_valuation_le_one_height_one_spectrum_valuation_properties _ _).1 (valuation_of_eval_bounded_by_one _ ((core_le_one_iff_valuation_le_one_height_one_spectrum_valuation_properties _ _).2 (hq i))), ?_, ?_⟩
  · have : Core.adic_abv_on_spectrum w (φ (q 0 - y 0)) < 1 := by simpa using ht
    rw [hφ] at this
    exact (pow_lt_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hc0).1 this
  · intro i hi
    have h := hT i hi
    have e1 : ∀ P : MvPolynomial (Fin 5) ℤ, MvPolynomial.aeval (fun i => φ (y i)) P =
        φ (MvPolynomial.aeval y P) := by
      intro P
      have := MvPolynomial.map_aeval (R := ℤ) y φ P
      rw [this, MvPolynomial.aeval_def]
      congr 1
      exact Subsingleton.elim _ _
    have e2 : ((T.factorial : F) * (φ (q i) - ∑ j ∈ Finset.range T,
          MvPolynomial.aeval (fun i => φ (y i)) ((D ℤ)^[j] (MvPolynomial.X i)) * (φ (q 0) - φ (y 0)) ^ j / (j.factorial : F))) =
        φ ((T.factorial : E) * (q i - ∑ j ∈ Finset.range T,
          MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) * (q 0 - y 0) ^ j / (j.factorial : E))) := by
      simp only [e1, map_mul, map_sub, map_sum, map_div₀, map_pow, map_natCast]
    rw [e2, ← map_sub, hφ, hφ, ← pow_mul, mul_comm c T, pow_mul] at h
    exact (pow_le_pow_iff_left₀ (AbsoluteValue.nonneg _ _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc0).1 h

theorem predicate_preservation_under_ring_hom_holds : G.predicate_preservation_under_ring_hom := by
  intro E F _ _ _ _ φ y M
  have e1 : ∀ P : MvPolynomial (Fin 5) ℤ, MvPolynomial.aeval (fun i => φ (y i)) P =
      φ (MvPolynomial.aeval y P) := by
    intro P
    have := MvPolynomial.map_aeval (R := ℤ) y φ P
    rw [this, MvPolynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  have e2 : ∀ P : MvPolynomial (Fin 5) ℚ, MvPolynomial.aeval (fun i => φ (y i)) P =
      φ (MvPolynomial.aeval y P) := by
    intro P
    have := MvPolynomial.map_aeval (R := ℚ) y φ P
    rw [this, MvPolynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  constructor
  · unfold good_function_structure_probabilistic_independence_bounds
    rw [e1, e1, map_eq_zero, map_ne_zero]
  · unfold Core.auxiliary_polynomial_vanishing_core_height_inequality
    simp only [e2, map_eq_zero]



end elliptic_torsion_conjecture.G.torsion_bound_main_results

namespace elliptic_torsion_conjecture.G

theorem mahler_measure_nonneg_formula_holds : mahler_measure_nonneg_formula := torsion_bound_main_results.mahler_measure_nonnegativity

theorem sum_log_norm_bound_holds : sum_log_norm_bound_height_bounds_and_derivations := torsion_bound_main_results.sum_log_norm_bound_height_one_spectrum_valuation_properties

theorem height_one_spectrum_transfer_holds_alt : height_one_spectrum_transfer_height_bounds_and_derivations := torsion_bound_main_results.height_one_spectrum_transfer_holds

theorem predicate_preservation_under_ring_hom_holds_alt : predicate_preservation_under_ring_hom := torsion_bound_main_results.predicate_preservation_under_ring_hom_holds

end elliptic_torsion_conjecture.G
