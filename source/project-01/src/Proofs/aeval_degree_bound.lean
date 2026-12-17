import Proofs.polynomial_degree_condition
import Proofs.algebraic_valuation_bound

open MvPolynomial

namespace bounded_height_framework_2.main_multivariable_approximation.degree_bound_aeval

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem total_degree_bound_under_aeval {σ τ : Type} (φ : σ → MvPolynomial τ k) (j : ℕ)
    (hφ : ∀ i, (φ i).totalDegree ≤ j)
    (p : MvPolynomial σ k) : (aeval φ p).totalDegree ≤ j * p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (φ i ^ s i).totalDegree ≤ ∑ i ∈ s.support, j * s i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by rw [mul_comm j]; exact Nat.mul_le_mul_left _ (hφ i))
    _ = j * (s.sum fun _ e => e) := by rw [Finsupp.sum, Finset.mul_sum]
    _ ≤ j * p.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hs)

theorem exists_monic_irreducible_vanishing_polynomial {n j : ℕ} (ξ : Fin n → K) (w : K) (hξ : AlgebraicIndependent k ξ)
    (h : valuation_dominance_condition_main_multivariable_approximation k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) w) :
    ∃ Q : Polynomial (MvPolynomial (Fin n) k),
      Q.Monic ∧ Irreducible Q ∧ eval_mv_poly_at_transcendence_basis ξ w Q = 0 ∧ bounded_height_number_field_conditions j Q := by
  obtain ⟨d, H, hd, hH, heq⟩ := h.main_height_bound_with_nonvanishing
  set φ : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 fun i => X i ^ j with phi_def
  have hφ : ∀ i, (φ i).totalDegree ≤ j := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [φ]
    · simp [φ, totalDegree_X_pow]
  set c : ℕ → MvPolynomial (Fin n) k := fun r => aeval φ (H r) with h_c_def_4
  set A : Polynomial (MvPolynomial (Fin n) k) :=
    Polynomial.X ^ d + ∑ r ∈ Finset.range d, Polynomial.C (c r) * Polynomial.X ^ r with ha_def_2
  have hlt : (∑ r ∈ Finset.range d, Polynomial.C (c r) * Polynomial.X ^ r).degree <
      (d : WithBot ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => Polynomial.C (c r) * Polynomial.X ^ r)]
    exact Polynomial.degree_sum_fin_lt _
  have hA : A.Monic := Polynomial.monic_X_pow_add hlt
  have normalized_cross_term : A.natDegree = d := by
    rw [ha_def_2, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  have h_bounded_height_7 : bounded_height_number_field_conditions j A := by
    intro r
    rw [normalized_cross_term]
    simp only [A, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h1 h2 h2
    · omega
    · simp
    · rw [zero_add]
      exact (total_degree_bound_under_aeval φ j hφ _).trans (Nat.mul_le_mul_left _ (hH r).totalDegree_le)
    · simp
  let _ : Algebra (MvPolynomial (Fin n) k) K := (aeval ξ).toRingHom.toAlgebra
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p := fun _ => rfl
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) k) K) := hξ
  have hg : (fun i => aeval ξ (φ i)) = fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [φ]
  have hcomp : ∀ p : MvPolynomial (Fin (n + 1)) k,
      aeval ξ (aeval φ p) = aeval (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) p := by
    intro p
    rw [← hg]
    change ((aeval ξ).comp (aeval φ)) p = _
    rw [comp_aeval]
  have h_submodule_le : Polynomial.aeval w A = 0 := by
    simp only [A, map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions,
      c, hcomp]
    exact heq
  have hint : IsIntegral (MvPolynomial (Fin n) k) w := ⟨A, hA, by rwa [← Polynomial.aeval_def]⟩
  have : Module.IsTorsionFree (MvPolynomial (Fin n) k) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  obtain ⟨B, hAB⟩ := minpoly.isIntegrallyClosed_dvd hint h_submodule_le
  have hQ := minpoly.monic hint
  have hB : B.Monic := hQ.of_mul_monic_left (hAB ▸ hA)
  refine ⟨minpoly _ w, hQ, minpoly.irreducible hint, minpoly.aeval _ w, ?_⟩
  exact degree_condition_j_factor_left hQ hB (hAB ▸ h_bounded_height_7)

end bounded_height_framework_2.main_multivariable_approximation.degree_bound_aeval
