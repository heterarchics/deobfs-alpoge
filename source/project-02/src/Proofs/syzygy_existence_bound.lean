module
public import Proofs.linear_indep_matrix_kernel
public import Proofs.matrix_kernel_factorization

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {E : F[X][Y]}
  (hE : transcendental_pair_structure x y E) (h_trans_3 : (make_size_from_height_scaled F J).half_module.size E ≤ G^[i] b)
include hG hE h_trans_3

theorem transcendental_pair_structure.syzygy_existence_bound {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, approximable_by_bounded_polys F J x y (G^[i] b) (u a)) :
    ∃ z : ι → ι → F, (∀ a l, (make_size_from_height_scaled F J).size (z a l) ≤ G^[i + 22] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  obtain ⟨N, M, hMs, hM⟩ := transcendental_pair_structure.isomorphism_with_dual_and_invariance hG hE h_trans_3 hι hu
  obtain ⟨z, hzs, hz⟩ := matrix_kernel_factorization hG (hG.up hι (by omega)) hMs
  exact ⟨z, fun a l => hG.up (hzs a l) (by omega), fun c => (hM c).trans (hz c)⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
