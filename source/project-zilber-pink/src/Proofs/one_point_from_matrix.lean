module
public import Proofs.galois_field_data_construction
public import Proofs.matrix_null_vector

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace one_point_from_matrix

open Classical in
def onePoint_from_matrix {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) : OnePoint K :=
  if f (g 0 0) = 0 then OnePoint.infty else ((-(f (g 0 1)) / f (g 0 0) : K) : OnePoint K)

theorem onePoint_from_matrix_kills_row {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    f (g 0 0) * (matrix_step_filtration_foundations.scaled_y0 (onePoint_from_matrix f g)).1 + f (g 0 1) * (matrix_step_filtration_foundations.scaled_y0 (onePoint_from_matrix f g)).2 = 0 := by
  unfold onePoint_from_matrix
  split_ifs with h
  · simp [matrix_step_filtration_foundations.scaled_y0, h]
  · simp only [matrix_step_filtration_foundations.scaled_y0, OnePoint.elim_some]
    field_simp
    ring

theorem determinant_vanishes_on_common_root {K : Type} [Field K] (f : 𝓞 L →+* K) {g h : Matrix (Fin 2) (Fin 2) (𝓞 L)} {x : K × K}
    (hx : x ≠ 0) (hg : f (g 0 0) * x.1 + f (g 0 1) * x.2 = 0) (hh : f (h 0 0) * x.1 + f (h 0 1) * x.2 = 0) :
    f (g 0 0 * h 0 1 - g 0 1 * h 0 0) = 0 := by
  rw [map_sub, map_mul, map_mul]
  have h1 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.1 = 0 := by
    linear_combination f (h 0 1) * hg - f (g 0 1) * hh
  have h2 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.2 = 0 := by
    linear_combination f (g 0 0) * hh - f (h 0 0) * hg
  by_contra kernel_nonzero
  apply hx
  ext
  · exact (mul_eq_zero.1 h1).resolve_left kernel_nonzero
  · exact (mul_eq_zero.1 h2).resolve_left kernel_nonzero

theorem onePoint_from_matrix_injective {k : ℕ} {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) :
    Function.Injective fun v => onePoint_from_matrix (algebraMap (𝓞 L) L) (parameterized_level_map v) := by
  intro v v' h_mul_self_sqrt
  by_contra kernel_nonzero
  apply hap kernel_nonzero
  have hw := onePoint_from_matrix_kills_row (algebraMap (𝓞 L) L) (parameterized_level_map v')
  rw [← show onePoint_from_matrix (algebraMap (𝓞 L) L) (parameterized_level_map v) = onePoint_from_matrix (algebraMap (𝓞 L) L) (parameterized_level_map v') from h_mul_self_sqrt] at hw
  have := determinant_vanishes_on_common_root (algebraMap (𝓞 L) L) (matrix_step_filtration_foundations.one_point_coord_nonzero _) (onePoint_from_matrix_kills_row _ (parameterized_level_map v)) hw
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).1 this

end one_point_from_matrix

end additive_combinatorics_sieve.Field.field_galois_approximation
