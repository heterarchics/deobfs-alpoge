import Proofs.tower_growth_lattice_bound

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.field_jacobian_criterion_main

namespace trivial_lattice_base_case

private noncomputable def trivial_lattice (d : ℕ) : system_data (Fin d) 0 :=
  system_data.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem fin_map_univ_mem (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (trivial_lattice d).e Finset.univ := by
  simp only [trivial_lattice, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem zero_trivial_lattice_base_case (d : ℕ) : (trivial_lattice d).size_bound_class 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [trivial_lattice, bounded_height_number_field_conditions]

private theorem height_sum_empty_eq_one (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    conductor_sum c = 1 := by
  simp [conductor_sum]

private theorem holds_trivial_lattice_base_case (k : Type) [Field k] (d : ℕ) (c : (trivial_lattice d).γ → k)
    (a : Fin d → k) : full_solution_conditions (trivial_lattice d) c a := by
  refine ⟨fun i hi => absurd (fin_map_univ_mem d i) hi, fun v ratio_le_sum_cross _ => funext fun l => ratio_le_sum_cross l (fin_map_univ_mem d l)⟩

end trivial_lattice_base_case

open trivial_lattice_base_case in
theorem lattice_existence_holds : trivial_lattice_base_case := fun k _ _ d =>
  ⟨trivial_lattice d, Empty.elim, rfl, zero_trivial_lattice_base_case d, height_sum_empty_eq_one k _, holds_trivial_lattice_base_case k d _⟩

end bounded_height_framework_2.witt_vector_valuation_filtration
