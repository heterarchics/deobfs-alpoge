module
public import Proofs.galois_field_data_construction
public import Proofs.diophantine_approx_matrices
public import Proofs.frobenius_twist_construction
public import Proofs.step_function_matrix_poly
import Proofs.zeta_frobenius_convergence
import Proofs.step_projection_volume

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem det_one_preserved_under_ring_map {K : Type} [Field K] (f : 𝓞 L →+* K) (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) (h : t.det = 1) :
    (t.map f).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_one]

theorem cross_product_nonzero_preserved {K : Type} [Field K] (f : 𝓞 L →+* K) {t t' : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (h : f (t 0 0 * t' 0 1 - t 0 1 * t' 0 0) ≠ 0) : (t.map f) 0 0 * (t'.map f) 0 1 ≠ (t.map f) 0 1 * (t'.map f) 0 0 := by
  intro e
  apply h
  simp only [Matrix.map_apply] at e
  rw [map_sub, map_mul, map_mul, e, sub_self]

def build_diophantine_approx_data (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k where
  g v := toF (parameterized_level_map v)
  det v := by
    rw [det_one_preserved_under_ring_map _ _ (differentiability_of_matrix_determinant v)]
    exact one_ne_zero
  reduced_matrix_construction v v' hvv' := cross_product_nonzero_preserved _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).2 (hap hvv'))
  z := y
  R _ := R
  int := hy

theorem coprime_pair_in_kernel (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) : (build_diophantine_approx_data w parameterized_level_map differentiability_of_matrix_determinant hap y R hy).bounded_prime_predicate ((p.1 : L), (p.2 : L)) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : p.1 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.fst h0)
    have h2 : p.2 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.snd h0)
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  · show algebraMap (𝓞 L) L (parameterized_level_map v 0 0) * (p.1 : L) + algebraMap (𝓞 L) L (parameterized_level_map v 0 1) * (p.2 : L) ≠ 0
    have h := NumberField.RingOfIntegers.coe_ne_zero_iff.2 (hoff v)
    rwa [map_add, map_mul, map_mul] at h

theorem fibonacci_eval_on_kernel_vector (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, ((parameterized_level_map v 0 0 : 𝓞 L) : L) * (matrix_step_filtration_foundations.scaled_y0 (nd v)).1 + ((parameterized_level_map v 0 1 : 𝓞 L) : L) * (matrix_step_filtration_foundations.scaled_y0 (nd v)).2 = 0)
    {N : Finset (OnePoint L)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z (nd v)) R) {s : OnePoint L} (hs : (matrix_step_filtration_foundations.scaled_y0 s).1 * (p.2 : L) = (matrix_step_filtration_foundations.scaled_y0 s).2 * (p.1 : L)) :
    evaluate_at_onepoint N z R s = (build_diophantine_approx_data w parameterized_level_map differentiability_of_matrix_determinant hap (fun v => z (nd v)) R hz).box_sum_over_finite_set ((p.1 : L), (p.2 : L)) := by
  rw [weighted_sum_via_enumeration (build_diophantine_approx_data w parameterized_level_map differentiability_of_matrix_determinant hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show algebraMap (𝓞 L) L (parameterized_level_map v 0 0) * (matrix_step_filtration_foundations.scaled_y0 (nd v)).1 + algebraMap (𝓞 L) L (parameterized_level_map v 0 1) * (matrix_step_filtration_foundations.scaled_y0 (nd v)).2 = 0
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact proportional_vectors_same_value _ (one_point_nonzero_additive_combinatorics_sieve s) (coprime_pair_in_kernel w differentiability_of_matrix_determinant hap hp hoff _ R hz) hs

end additive_combinatorics_sieve.Field.field_galois_approximation
