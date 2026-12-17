import Proofs.valuation_bound_properties
import Proofs.integral_minpoly_trace

open bounded_height_framework.main_multivariable_approximation MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.valuation_bound_integrality

variable {k K F : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  [Algebra (MvPolynomial (Fin n) k) K]

theorem alg_map_injective_valuation_bound_integrality (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) :
    Function.Injective (algebraMap (MvPolynomial (Fin n) k) K) := by
  intro p q h
  rw [hφ, hφ] at h
  exact (algebraicIndependent_iff_injective_aeval.1 hξ) h

theorem mv_poly_torsion_free (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) :
    Module.IsTorsionFree (MvPolynomial (Fin n) k) K :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (alg_map_injective_valuation_bound_integrality hξ hφ)

theorem poly_aeval_coincides (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) (w : K)
    (Q : Polynomial (MvPolynomial (Fin n) k)) : eval_poly_at_point_lift_preservation_main_theorems ξ w Q = Polynomial.aeval w Q := by
  have e : (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom =
      algebraMap (MvPolynomial (Fin n) k) K := RingHom.ext fun p => (hφ p).symm
  rw [eval_poly_at_point_lift_preservation_main_theorems, e, Polynomial.aeval_def]

theorem total_degree_of_power_valuation_bound_integrality {l : MvPolynomial (Fin n) k} (hl : l ≠ 0) (N : ℕ) :
    (l ^ N).totalDegree = N * l.totalDegree := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hl) hl, ih]
    ring

theorem integral_element_degree_bound_valuation_bound_integrality (h_irred_poly : irreducible_polynomial_characterization) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (h : valuation_bound_def k ξ J w) : IsIntegral (MvPolynomial (Fin n) k) w ∧
      ∀ r, ((minpoly (MvPolynomial (Fin n) k) w).coeff r).totalDegree ≤
        J * ((minpoly (MvPolynomial (Fin n) k) w).natDegree - r) := by
  have := mv_poly_torsion_free hξ hφ
  obtain ⟨Q, h_witness_exists, hQi, h_q_exists_5, hQb⟩ := (h_irred_poly k K n J ξ w hξ).1 h
  rw [poly_aeval_coincides hφ] at h_q_exists_5
  have hw : IsIntegral (MvPolynomial (Fin n) k) w := ⟨Q, h_witness_exists, h_q_exists_5⟩
  obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hw h_q_exists_5
  have hcu : IsUnit c := (hQi.isUnit_or_isUnit hc).resolve_left (minpoly.not_isUnit _ _)
  have hQ : minpoly (MvPolynomial (Fin n) k) w = Q :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hw) h_witness_exists
      ⟨hcu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  rw [hQ]
  exact ⟨hw, hQb⟩

theorem degree_bound_implies_integrality_condition (h_irred_poly : irreducible_polynomial_characterization) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (hw : IsIntegral (MvPolynomial (Fin n) k) w)
    (h : ∀ r, ((minpoly (MvPolynomial (Fin n) k) w).coeff r).totalDegree ≤
      J * ((minpoly (MvPolynomial (Fin n) k) w).natDegree - r)) : valuation_bound_def k ξ J w := by
  have := mv_poly_torsion_free hξ hφ
  refine (h_irred_poly k K n J ξ w hξ).2 ⟨minpoly _ w, minpoly.monic hw,
    (minpoly.prime_of_isIntegrallyClosed hw).irreducible, ?_, h⟩
  rw [poly_aeval_coincides hφ]
  exact minpoly.aeval _ w

theorem integrality_condition_exists_degree_bound (h_irred_poly : irreducible_polynomial_characterization) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {w : K}
    (hw : IsIntegral (MvPolynomial (Fin n) k) w) : ∃ J, valuation_bound_def k ξ J w := by
  set q := minpoly (MvPolynomial (Fin n) k) w with hq
  refine ⟨(Finset.range (q.natDegree + 1)).sup fun r => (q.coeff r).totalDegree,
    degree_bound_implies_integrality_condition h_irred_poly hξ hφ hw fun r => ?_⟩
  rw [← hq]
  rcases lt_or_ge r q.natDegree with hr | hr
  · calc (q.coeff r).totalDegree
        ≤ (Finset.range (q.natDegree + 1)).sup fun r => (q.coeff r).totalDegree :=
          Finset.le_sup (f := fun r => (q.coeff r).totalDegree) (Finset.mem_range.2 (by omega))
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  · rcases hr.eq_or_lt with hr | hr
    · rw [← hr, Polynomial.coeff_natDegree, (minpoly.monic hw).leadingCoeff]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr]
      simp

variable [Field F] [Algebra (MvPolynomial (Fin n) k) F] [IsFractionRing (MvPolynomial (Fin n) k) F]
  [Algebra F K] [IsScalarTower (MvPolynomial (Fin n) k) F K] [FiniteDimensional F K]

theorem trace_as_polynomial_image (h_irred_poly : irreducible_polynomial_characterization) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (h : valuation_bound_def k ξ J w) : ∃ p : MvPolynomial (Fin n) k, p.totalDegree ≤ J ∧
      Algebra.trace F K w = algebraMap (MvPolynomial (Fin n) k) F p := by
  obtain ⟨hw, hb⟩ := integral_element_degree_bound_valuation_bound_integrality h_irred_poly hξ hφ h
  obtain ⟨N, hN⟩ := trace_is_integral_image (F := F) hw
  refine ⟨(N : MvPolynomial (Fin n) k) * -(minpoly (MvPolynomial (Fin n) k) w).nextCoeff, ?_, hN⟩
  have hnc : (minpoly (MvPolynomial (Fin n) k) w).nextCoeff.totalDegree ≤ J := by
    rw [Polynomial.nextCoeff]
    split_ifs with h0
    · simp
    · have h1 := hb ((minpoly (MvPolynomial (Fin n) k) w).natDegree - 1)
      rwa [show (minpoly (MvPolynomial (Fin n) k) w).natDegree -
        ((minpoly (MvPolynomial (Fin n) k) w).natDegree - 1) = 1 by omega, mul_one] at h1
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_natCast (C : k →+* MvPolynomial (Fin n) k) N, totalDegree_C, totalDegree_neg, zero_add]
  exact hnc

include F in
theorem linear_prime_cancellation (h_irred_poly : irreducible_polynomial_characterization) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {l g : MvPolynomial (Fin n) k}
    (hl : Prime l) (l_ne_one : l.totalDegree = 1) (hlg : ¬ l ∣ g) {J i : ℕ} {u : K}
    (hw : valuation_bound_def k ξ (J + i) (algebraMap (MvPolynomial (Fin n) k) K l ^ i * u))
    (hg : IsIntegral (MvPolynomial (Fin n) k) (algebraMap (MvPolynomial (Fin n) k) K g * u)) :
    valuation_bound_def k ξ J u := by
  obtain ⟨hwi, hwb⟩ := integral_element_degree_bound_valuation_bound_integrality h_irred_poly hξ hφ hw
  obtain ⟨hu, total_coeff_degree, h_deg⟩ := integral_coprime_degree_coeff (F := F) hl hlg hwi hg
  refine degree_bound_implies_integrality_condition h_irred_poly hξ hφ hu fun r => ?_
  by_cases hc : (minpoly (MvPolynomial (Fin n) k) u).coeff r = 0
  · rw [hc]
    simp
  have h1 := hwb r
  rw [← h_deg r, ← total_coeff_degree, totalDegree_mul_of_isDomain hc (pow_ne_zero _ hl.ne_zero),
    total_degree_of_power_valuation_bound_integrality hl.ne_zero, l_ne_one, mul_one, add_mul] at h1
  linarith

end bounded_height_framework.main_multivariable_approximation.valuation_bound_integrality
