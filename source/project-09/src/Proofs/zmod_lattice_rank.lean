module
public import Proofs.bounded_vector_construction
public import Proofs.bounded_index_witt

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller

def zmod_to_lattice_vector (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : tree_truncation_data (ZMod (p ^ n))) : graded_ideal_witt_constructions.tree_truncation_data p (Fin 7) K :=
  graded_ideal_witt_constructions.int_to_witt_vector p K fun l => ((z l).val : ℤ)

def zmod_to_submodule (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    move_type (tree_truncation_data (ZMod (p ^ n))) → Submodule K (graded_ideal_witt_constructions.filtration_dual p (graded_ideal_witt_constructions.special_index_seq n) K N)
  | .t z T θ => graded_ideal_witt_constructions.dual_annihilator_of_submodule p (graded_ideal_witt_constructions.special_index_seq n) K N (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions (graded_ideal_witt_constructions.special_index_seq n) K (zmod_to_lattice_vector p K z) (graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T) (θ * N))
  | .c ω γ => graded_ideal_witt_constructions.dual_annihilator_of_submodule p (graded_ideal_witt_constructions.special_index_seq n) K N (graded_ideal_witt_constructions.weight_lt_submodule_graded_ideal_witt_constructions_2 p (graded_ideal_witt_constructions.special_index_seq n) K (fun l => (ω l : ℝ)) (γ * N))

def relative_rank_complement {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

def normalized_relative_rank : pairing_on_zmod_type := fun p _ n N x y =>
  relative_rank_complement (x.eval (zmod_to_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n N)) (y.eval (zmod_to_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n N)) /
    Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (graded_ideal_witt_constructions.filtration_dual p (graded_ideal_witt_constructions.special_index_seq n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N)

end entropy_decomposition_determinant.module_map_teichmuller
