module
public import Proofs.place_sum_lattice_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem nonvanishing_rows_of_independent_column_matrix : nonvanishing_rows_property := by
  intro K _ _ n q L hn hnq hL j
  have hs : Function.Injective fun i : Fin n =>
      Equiv.swap (Fin.castLE hnq ⟨0, hn⟩) j (Fin.castLE hnq i) :=
    (Equiv.injective _).comp (Fin.castLE_injective hnq)
  have h := (hL _ hs).ne_zero ⟨0, hn⟩
  simpa using h

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
