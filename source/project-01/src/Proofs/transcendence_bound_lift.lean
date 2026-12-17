import Proofs.height_proportionality_relation
import Proofs.transcendence_lift_instances_2

namespace matrix_quadratic_forms_2.height_approximation_main.approximation_condition_weighted_triple_approximation

open Finset matrix_quadratic_forms_2.ring_like_structure_on_relation

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [bounded_by_iterate_transcendence_lift_instances H s x i] [bounded_by_iterate_transcendence_lift_instances H s y j]
  [bounded_by_iterate_transcendence_lift_instances H s z k] [bounded_by_iterate_transcendence_lift_instances H s u l] [bounded_by_iterate_transcendence_lift_instances H s v m] [relation_path_of_length H E] [subadditive_bound_class H C]

instance has_bound_64_2 : bounded_by_iterate_transcendence_lift_instances H s 64 2 := .bounded_small_number (by decide)

instance has_bound_128_2 : bounded_by_iterate_transcendence_lift_instances H s 128 2 := .bounded_small_number (by decide)

instance has_bound_1000_2 : bounded_by_iterate_transcendence_lift_instances H s 1000 2 := .bounded_small_number (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_bound_gkd x y z) (max i (max j k) + 30) := .lift₃ x y z fun _ => by
  unfold factorial_bound_gkd
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (sum_bound_gNd E C x y z) (max i (max j k) + 150) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold sum_bound_gNd extended_bound_e_g_n_r
  have : bounded_by_iterate_transcendence_lift_instances H t (threshold_g_N_d x y z) _ := inferInstance
  have (q) (k : equiv_structure H t q) := bounded_by_iterate_transcendence_lift_instances.pullback_section_to_ring (H := H) (s := t) (x := k.val) (y := auxiliary_natural_number_bound x y (threshold_g_N_d x y z))
    (C := fun k => schmidt_evertse_ferretti_toolkit.bound (E k))
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (double_sum_factorial_bound E C x y) (max i j + 300) := .lift₂ x y fun _ => by
  unfold double_sum_factorial_bound
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (auxiliary_double_sum_bound E C x y) (max i j + 300) := .lift₂ x y fun t => by
  unfold auxiliary_double_sum_bound
  exact .Le_antitone (.G_sum (b := fun _ => .G_sum (b := fun _ => by
    extract_lets N D
    have : bounded_by_iterate_transcendence_lift_instances H t N _ := inferInstance
    have : bounded_by_iterate_transcendence_lift_instances H t D _ := inferInstance
    infer_instance))) (by decide)

end matrix_quadratic_forms_2.height_approximation_main.approximation_condition_weighted_triple_approximation
