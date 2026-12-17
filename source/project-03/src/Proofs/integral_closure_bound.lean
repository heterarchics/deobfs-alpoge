module

public import Proofs.cone_transcendental_relations

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.integral_closure_bound

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype bounded_height_framework.bounded_integral_presentation

def integral_closure_bound_exists : Prop := ∀ G, good_function_structure_probabilistic_independence_bounds G → bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.combined_conclusion_height_bound_roth_theorem G → ∀ (E : alg_indep_data_algebraic_independence_bounding) (s : ℕ)
  (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (κ : Type) [Fintype κ] (x : κ → E.K),
  card E.τ ≤ s → card κ ≤ s → F.Monic → bounded_univariate_poly_of_mv s F →
  (∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) →
  (∀ l, x l ∈ gen (fun o : Option E.τ => o.elim Y E.y) ∧
    IsIntegral (adjoin_range_bounded_integral_presentation fun o : Option E.τ => o.elim Y E.y) (x l) ∧ bounded_dependence_with_constant s E.y (x l)) →
  ∃ (N : ℕ) (P W : κ → Polynomial (MvPolynomial E.τ ℤ)), 0 < N ∧ N ≤ G^[40] s ∧
    F.resultant F.derivative F.natDegree (F.natDegree - 1) ≠ 0 ∧
    ∀ l, bounded_univariate_poly_of_mv (G^[40] s) (P l) ∧ bounded_univariate_poly_of_mv (G^[40] s) (W l) ∧ (W l).Monic ∧
      (P l).eval₂ (aeval E.y).toRingHom Y =
        (N : E.K) * aeval E.y (F.resultant F.derivative F.natDegree (F.natDegree - 1)) * x l ∧
      (W l).eval₂ (aeval E.y).toRingHom ((N : E.K) * x l) = 0

def integrally_closed_criterion_integral_closure_bound : Prop := ∀ (K : Type) [Field K] [CharZero K] (ι μ : Type) (w : ι → K) (v : μ → K),
  (∀ l, w l ∈ adjoin_range_bounded_integral_presentation v) → (∀ k, v k ∈ gen w ∧ IsIntegral (adjoin_range_bounded_integral_presentation w) (v k)) →
  (∀ x ∈ gen w, IsIntegral (adjoin_range_bounded_integral_presentation w) x → x ∈ adjoin_range_bounded_integral_presentation v) → IsIntegrallyClosed (adjoin_range_bounded_integral_presentation v)

def resultant_homogeneity_and_bound_property : Prop := ∀ (σ : Type) (s wt : ℕ) (F : Polynomial (MvPolynomial σ ℤ)), F.Monic →
  bounded_univariate_poly_of_mv s F → (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) →
  (F.resultant F.derivative F.natDegree (F.natDegree - 1)).IsHomogeneous (F.natDegree * (F.natDegree - 1) * wt) ∧
    main_estimates_and_descent (8 * s ^ 2) (F.resultant F.derivative F.natDegree (F.natDegree - 1))

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.integral_closure_bound
