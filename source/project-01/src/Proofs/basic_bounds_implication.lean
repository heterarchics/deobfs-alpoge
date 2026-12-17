import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism
import Proofs.transcendence_energy_bounds
import Proofs.computable_transcendence_bounds

namespace matrix_quadratic_forms_2.height_approximation_main

open matrix_quadratic_forms_2.ring_like_structure_on_relation

theorem sequence_selector_def : approximation_condition_weighted_triple_approximation := fun e C => ⟨approximation_condition_weighted_triple_approximation.computable_computable_transcendence_bounds_3_7, fun G hG he hC g d => by
  have : subadditive_bound_class (iterated_99_composition G) C := ⟨fun n d => (hC n d).trans (hG.G_le_f_omega _)⟩
  have : relation_path_of_length (iterated_99_composition G) e := @subadditive_bound_class.bound _ e ⟨he⟩ hG
  have key := approximation_condition_weighted_triple_approximation.energy_bound_monotone_in_dimension (E := e) (C := C) hG.iterated_99_composition g d
  rw [Function.iterate_succ_apply']
  exact key.trans (hG.iterated_99_composition.iterated_99_composition.G_le_f_omega _)⟩

end matrix_quadratic_forms_2.height_approximation_main
