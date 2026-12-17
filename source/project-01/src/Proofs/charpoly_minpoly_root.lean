import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

namespace bounded_height_framework_2.field_jacobian_criterion_main.coefficient_product_bounds
open Polynomial

theorem charpoly_root_implies_minpoly_root {k F L : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F]
    [Field L] [Algebra k L] (x : F) (r : L)
    (hr : ((Algebra.lmul k F x).charpoly.map (algebraMap k L)).IsRoot r) :
    ((minpoly k x).map (algebraMap k L)).IsRoot r := by
  classical
  have : Nonempty (Fin (Module.finrank k F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  set b := Module.finBasis k F
  set A := Algebra.leftMulMatrix b x with ha_def_2
  have hA : aeval A (minpoly k x) = 0 := by
    rw [ha_def_2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  set dominates_level := A.map (algebraMap k L) with h_dominates_def
  have a_jl_decomposition : aeval dominates_level ((minpoly k x).map (algebraMap k L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : dominates_level = (Algebra.ofId k L).mapMatrix A := rfl
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Polynomial.aeval_algHom_apply, hA, map_zero]
  have hch : (Algebra.lmul k F x).charpoly = A.charpoly := by
    rw [ha_def_2, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  rw [hch, ← Matrix.charpoly_map] at hr
  have hspec : r ∈ spectrum L dominates_level := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr
  have hmem := spectrum.subset_polynomial_aeval dominates_level ((minpoly k x).map (algebraMap k L)) ⟨r, hspec, rfl⟩
  rw [a_jl_decomposition, spectrum.zero_eq] at hmem
  exact Set.mem_singleton_iff.mp hmem

end bounded_height_framework_2.field_jacobian_criterion_main.coefficient_product_bounds
