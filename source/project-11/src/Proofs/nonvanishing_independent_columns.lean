import Proofs.height_lattice_inequality
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

theorem nonvanishing_rows_of_independent_column_matrix : nonvanishing_rows_property := by
  intro K _ _ n q L hn hnq hL j
  have hs : Function.Injective fun i : Fin n =>
      Equiv.swap (Fin.castLE hnq ⟨0, hn⟩) j (Fin.castLE hnq i) :=
    (Equiv.injective _).comp (Fin.castLE_injective hnq)
  have h := (hL _ hs).ne_zero ⟨0, hn⟩
  simpa using h

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
