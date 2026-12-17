module

public import Proofs.filtration_measure_construction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

def matrix_patch (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) : E.w.W.M.F :=
  E.product_construction_diophantine_approximation_main_10 (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
    (fun j => if (j : ℕ) < k then F.X.X' j else F.X.X j)

theorem u_equals_smul_truncation (F : E.filtration_data_diophantine_approximation_main_10) : F.u = E.A • matrix_patch F F.r := by
  have h : ∀ j : Fin F.S.r, (j : ℕ) < F.r := fun j => F.r_eq ▸ j.isLt
  simp only [filtration_data_diophantine_approximation_main_10.u, matrix_patch, h, ite_true]

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation

end
