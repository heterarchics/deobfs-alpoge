module
public import Proofs.bounded_solution_recurrence_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

private theorem bounded_integer_pairs_finite (N M : ℕ) :
    {p : (Fin N → ℤ) × (Fin N → ℤ) | (∀ i, |p.1 i| ≤ M) ∧ ∀ i, |p.2 i| ≤ M}.Finite := by
  have hI : (Set.pi Set.univ fun _ : Fin N => Set.Icc (-(M : ℤ)) M).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hI.prod hI).subset ?_
  rintro ⟨c, u⟩ ⟨hc, hu⟩
  exact ⟨fun i _ => abs_le.mp (hc i), fun i _ => abs_le.mp (hu i)⟩

open Classical in
private def first_zero_index (N : ℕ) (p : (Fin N → ℤ) × (Fin N → ℤ)) : ℕ :=
  if h : ∃ k, iterate_recurrence N p.1 p.2 k = 0 then Nat.find h else 0

private def max_first_zero_index (N M : ℕ) : ℕ :=
  Classical.choose ((bounded_integer_pairs_finite N M).image (first_zero_index N)).bddAbove

private theorem first_zero_index_le_max (N M : ℕ) (c u0 : Fin N → ℤ)
    (hc : ∀ i, |c i| ≤ M) (hu : ∀ i, |u0 i| ≤ M) :
    first_zero_index N (c, u0) ≤ max_first_zero_index N M :=
  Classical.choose_spec ((bounded_integer_pairs_finite N M).image (first_zero_index N)).bddAbove
    ⟨(c, u0), ⟨hc, hu⟩, rfl⟩

theorem exists_bounded_hitting_time_function : exists_bound_function_height_and_lattice_definitions := by
  refine ⟨max_first_zero_index, fun N M c u0 hc hu h => ⟨first_zero_index N (c, u0), ?_, ?_⟩⟩
  · exact first_zero_index_le_max N M c u0 hc hu
  · simp only [first_zero_index, h, ↓reduceDIte]
    exact Nat.find_spec h

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
