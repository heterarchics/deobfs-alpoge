module
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace valuation_height_bounds_4


theorem spectral_norm_invariant_under_isometry {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {alg_closure_automorphism : K ≃+* K} (hiso : ∀ x, ‖alg_closure_automorphism x‖ = ‖x‖)
    (σ' : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hσ' : ∀ x, σ' (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (alg_closure_automorphism x))
    (z : AlgebraicClosure K) :
    spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z := by
  have hcomp : (algebraMap K (AlgebraicClosure K)).comp (alg_closure_automorphism : K →+* K) =
      (σ' : AlgebraicClosure K →+* AlgebraicClosure K).comp (algebraMap K (AlgebraicClosure K)) := by
    ext x
    exact (hσ' x).symm
  have exists_orthogonal_nilpotent_element := minpoly.map_eq_of_equiv_equiv hcomp z
  unfold spectralNorm
  rw [← exists_orthogonal_nilpotent_element]
  unfold spectralValue
  congr 1
  funext n
  have total_coeff_degree : (Polynomial.map (alg_closure_automorphism : K →+* K) (minpoly K z)).natDegree = (minpoly K z).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := (alg_closure_automorphism : K →+* K)) alg_closure_automorphism.injective _
  simp only [spectralValueTerms, total_coeff_degree, Polynomial.coeff_map, RingEquiv.coe_toRingHom, hiso]

end valuation_height_bounds_4
