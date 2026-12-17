module

public import Proofs.local_deficiency_weighted
import Proofs.gl2_polynomial_action
import Proofs.resultant_ring_hom_commute

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
def gl2_polynomial_transform (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (D + 1), C (q.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (D - i)
omit [DecidableEq k] in
private theorem gl2_transform_equals_alternative_def (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : gl2_polynomial_transform γ D q = gl2_transform_polynomials.sub_2 γ D q :=
  (gl2_transform_polynomials.eval_homogenized_poly_expanded D q _ _).symm
theorem gl2_transform_preserves_coprimality_and_invariants (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (gl2_polynomial_transform γ (max_nat_degree f g) f) (gl2_polynomial_transform γ (max_nat_degree f g) g) ∧
      approx_error a N b l (gl2_polynomial_transform γ (max_nat_degree f g) f) (gl2_polynomial_transform γ (max_nat_degree f g) g) = approx_error a N (fun v => γ • b v) l f g ∧
      ∀ s, reduce_modulo_place (gl2_polynomial_transform γ (max_nat_degree f g) f) (gl2_polynomial_transform γ (max_nat_degree f g) g) s = reduce_modulo_place f g (γ • s) := by
  simp only [gl2_transform_equals_alternative_def]
  refine ⟨gl2_transform_polynomials.coprime_preserved_under_transform_gl2_transform_polynomials_2 γ h, ?_, gl2_transform_polynomials.transformed_discriminant_eq_scaled γ h⟩
  simp only [approx_error, gl2_transform_polynomials.transformed_resultant_eq_scaled γ _ _ _ h, gl2_transform_polynomials.coprime_degree_invariant γ h]
theorem gl2_linear_combination_preserves_coprimality (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      approx_error a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) =
        approx_error a N b l f g ∧
      ∀ s, reduce_modulo_place (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • reduce_modulo_place f g s := by
  refine ⟨gl2_transform_polynomials.coprime_preserved_under_transform_gl2_transform_polynomials_3 γ h, ?_, gl2_transform_polynomials.discriminant_transform_eq_gamma_action γ h⟩
  simp only [approx_error, gl2_transform_polynomials.resultant_invariant_under_transform_gl2_transform_polynomials_2 γ _ _ _ h, gl2_transform_polynomials.degree_bound_invariant_under_transform γ h]
omit [DecidableEq k] in
theorem ring_homomorphism_preserves_invariants {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    (f g : k[X]) : approx_error a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) = approx_error a N b l f g ∧
      ∀ s, reduce_modulo_place (f.map φ) (g.map φ) (s.map φ) = (reduce_modulo_place f g s).map φ := by
  refine ⟨?_, gl2_transform_polynomials.slope_map_commutes φ f g⟩
  simp only [approx_error, gl2_transform_polynomials.generalized_resultant_map, gl2_transform_polynomials.resultant_map_commutes_gl2_transform_polynomials]
end entropy_decomposition_determinant.probabilistic_independence_bounds
