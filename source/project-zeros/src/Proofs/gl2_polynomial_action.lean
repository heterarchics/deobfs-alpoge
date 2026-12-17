module

public import Proofs.weighted_local_contributions
import Proofs.gl2_polynomial_transform
import Proofs.ring_map_invariant_commute

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
def gl_action_on_polynomial (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (D + 1),
    C (q.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (D - i)
omit [DecidableEq k] in
private theorem gl_action_eq_alt_def (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) :
    gl_action_on_polynomial γ D q = gl2_transform_polynomials.comp_2 γ D q := by
  simp only [gl_action_on_polynomial, gl2_transform_polynomials.comp_2, gl2_transform_polynomials.phi_expand_low_degree, algebraMap_eq]
theorem gl_action_preserves_coprimality_and_invariants (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (gl_action_on_polynomial γ (max_nat_degree f g) f) (gl_action_on_polynomial γ (max_nat_degree f g) g) ∧
      approx_error a N b l (gl_action_on_polynomial γ (max_nat_degree f g) f) (gl_action_on_polynomial γ (max_nat_degree f g) g) =
        approx_error a N (fun v => γ • b v) l f g ∧
      ∀ s, reduce_modulo_place (gl_action_on_polynomial γ (max_nat_degree f g) f) (gl_action_on_polynomial γ (max_nat_degree f g) g) s =
        reduce_modulo_place f g (γ • s) := by
  simp only [gl_action_eq_alt_def]
  exact ⟨gl2_transform_polynomials.transformed_pair_is_coprime γ h,
    by simp only [approx_error, gl2_transform_polynomials.resultant_invariant_under_transform_gl2_transform_polynomials_3 γ h, gl2_transform_polynomials.transformed_identity_gl2_transform_polynomials_2 γ _ _ _ h],
    gl2_transform_polynomials.transformed_identity_gl2_transform_polynomials_3 γ h⟩
theorem gl_linear_combination_coprimality (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      approx_error a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f)
          (C (γ 0 0) * g + C (γ 0 1) * f) =
        approx_error a N b l f g ∧
      ∀ s, reduce_modulo_place (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s =
        γ • reduce_modulo_place f g s := by
  exact ⟨gl2_transform_polynomials.matrix_transformed_pair_coprime γ h,
    by simp only [approx_error, gl2_transform_polynomials.resultant_invariant_under_matrix_transform γ h, gl2_transform_polynomials.matrix_transform_invariance γ _ _ _ h],
    gl2_transform_polynomials.discriminant_transform_eq_gamma_action γ h⟩
omit [DecidableEq k] in
theorem field_hom_preserves_invariants {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι)
    (b l : ι → OnePoint k)
    (f g : k[X]) : approx_error a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) =
      approx_error a N b l f g ∧
      ∀ s, reduce_modulo_place (f.map φ) (g.map φ) (s.map φ) = (reduce_modulo_place f g s).map φ := by
  exact ⟨by simp only [approx_error, gl2_transform_polynomials.resultant_commutes_with_ring_map_gl2_transform_polynomials, gl2_transform_polynomials.multi_point_invariant_commutes_with_ring_map],
    gl2_transform_polynomials.ternary_invariant_commutes_with_ring_map φ f g⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
