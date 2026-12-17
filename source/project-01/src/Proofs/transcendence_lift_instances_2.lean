import Proofs.transcendence_lift_instances

namespace matrix_quadratic_forms_2.ring_like_structure_on_relation

open discriminant_bound_number_field multivariable_power_series_bounds lattice_embedding_norm_bounds bounded_star_subalgebra

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [bounded_by_iterate_transcendence_lift_instances H s x i] [bounded_by_iterate_transcendence_lift_instances H s y j]
  [bounded_by_iterate_transcendence_lift_instances H s z k] [bounded_by_iterate_transcendence_lift_instances H s u l] [bounded_by_iterate_transcendence_lift_instances H s v m] [bounded_by_iterate_transcendence_lift_instances H s w n] [relation_path_of_length H fun _ => e] [relation_path_of_length H E] [subadditive_bound_class H C]

instance : bounded_by_iterate_transcendence_lift_instances H s (vanishing_bound_threshold x y z) (max i (max j k) + 6) := .lift₃ x y z fun _ => by
  unfold vanishing_bound_threshold
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (composite_bound_g_N_d_c x y z u) (max i (max j (max k l)) + 26) := .lift_quadruple x y z u fun _ => by
  unfold composite_bound_g_N_d_c
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (coefficient_bound_g_n x y) (max i j + 19) := .lift₂ x y fun _ => by
  unfold coefficient_bound_g_n
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (poly_d_explicit x) (i + 12) := .lift_single_arg x fun _ => by
  unfold poly_d_explicit
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (threshold_g_N_d x y z) (max i (max j k) + 22) := .lift₃ x y z fun _ => by
  unfold threshold_g_N_d
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (auxiliary_natural_number_bound x y z) (max i (max j k) + 20) := .lift₃ x y z fun _ => by
  unfold auxiliary_natural_number_bound
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (main_expression_g_N_d E C x y z) (max i (max j k) + 57) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold main_expression_g_N_d extended_bound_e_g_n_r
  have : bounded_by_iterate_transcendence_lift_instances H t (threshold_g_N_d x y z) _ := inferInstance
  have (q) (k : equiv_structure H t q) := bounded_by_iterate_transcendence_lift_instances.pullback_section_to_ring (H := H) (s := t) (x := k.val) (y := auxiliary_natural_number_bound x y (threshold_g_N_d x y z))
    (C := fun k => schmidt_evertse_ferretti_toolkit.bound (E k))
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (final_bound_matrix_quadratic_forms E C x y z) (max i (max j k) + 83) := .lift₃ x y z fun _ => by
  unfold final_bound_matrix_quadratic_forms
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (auxiliary_factorial_bound x y z u) (max i (max j (max k l)) + 10) := .lift_quadruple x y z u fun _ => by
  unfold auxiliary_factorial_bound
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (height_bound_formula_matrix_quadratic_forms_2 x y z u v w) (max i (max j (max k (max l (max m n)))) + 15) :=
    .lift_sextuple x y z u v w fun _ => by
  unfold height_bound_formula_matrix_quadratic_forms_2
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (height_bound_with_sums e C x y z u v) (max i (max j (max k (max l m))) + 57) :=
    .lift_quintuple x y z u v fun t => by
  intro _ _ _ _ _
  unfold height_bound_with_sums
  extract_lets n'
  have : bounded_by_iterate_transcendence_lift_instances H t n' _ := inferInstance
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (height_bound_computation x y z u) (max i (max j (max k l)) + 19) := .lift_quadruple x y z u fun t => by
  intro _ _ _ _
  unfold height_bound_computation
  extract_lets B'
  have : bounded_by_iterate_transcendence_lift_instances H t B' _ := inferInstance
  rw [map_length_sum_formula]
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (explicit_height_bound_formula_matrix_quadratic_forms e C x y z u) (max i (max j (max k l)) + 128) := .lift_quadruple x y z u fun t => by
  intro _ _ _ _
  unfold explicit_height_bound_formula_matrix_quadratic_forms
  extract_lets d' c'
  have : bounded_by_iterate_transcendence_lift_instances H t d' _ := inferInstance
  have : bounded_by_iterate_transcendence_lift_instances H t c' _ := inferInstance
  exact .Le_antitone inferInstance (by decide)

theorem pair_components_satisfy_bound : bounded_by_iterate_transcendence_lift_instances H s (blowup_square_main_step e C x (y, z)).1 (max i (max j k) + 10 * 10) ∧
    bounded_by_iterate_transcendence_lift_instances H s (blowup_square_main_step e C x (y, z)).2 (max i (max j k) + 10 * 10) := by
  unfold blowup_square_main_step
  exact ⟨.lift₃ x y z fun _ => .Le_antitone inferInstance (by decide), .lift₃ x y z fun _ => .Le_antitone inferInstance (by decide)⟩

theorem arithmetic_progression_iterated_pair_bound (g : good_basis_data H) (a d : ℕ) : iterated_pair_second_component e C a d ≤ iterated_99_composition H (a + d) := by
  have ⟨_, _⟩ : bounded_by_iterate_transcendence_lift_instances H (a + d) a 0 ∧ bounded_by_iterate_transcendence_lift_instances H (a + d) d 0 := ⟨.lift_to_extended_index le_self_add, .lift_to_extended_index le_add_self⟩
  unfold iterated_pair_second_component
  extract_lets G
  have o : bounded_by_iterate_transcendence_lift_instances H (a + d) G 10 := .Le_antitone inferInstance (by decide)
  have one : bounded_by_iterate_transcendence_lift_instances H (a + d) 1 10 := .Le_antitone inferInstance (by decide)
  refine (bounded_by_iterate_transcendence_lift_instances.iterate (P := fun j (p : ℕ × ℕ) => bounded_by_iterate_transcendence_lift_instances H (a + d) p.1 j ∧ bounded_by_iterate_transcendence_lift_instances H (a + d) p.2 j) (10 * 10) ⟨one, one⟩
    (fun j p l ⟨_, _⟩ => ?_) (G + 1)).2.G_le_f_omega g inferInstance (by decide)
  have := o.Le_antitone l
  simpa only [max_self] using pair_components_satisfy_bound (H := H) (e := e) (C := C) (s := a + d) (x := G) (y := p.1) (z := p.2)

end matrix_quadratic_forms_2.ring_like_structure_on_relation
