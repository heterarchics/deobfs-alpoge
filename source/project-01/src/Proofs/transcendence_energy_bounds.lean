import Proofs.transcendence_bound_lift

namespace matrix_quadratic_forms_2.height_approximation_main.approximation_condition_weighted_triple_approximation

open matrix_quadratic_forms_2.ring_like_structure_on_relation

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [bounded_by_iterate_transcendence_lift_instances H s x i] [bounded_by_iterate_transcendence_lift_instances H s y j]
  [bounded_by_iterate_transcendence_lift_instances H s z k] [bounded_by_iterate_transcendence_lift_instances H s u l] [bounded_by_iterate_transcendence_lift_instances H s v m] [relation_path_of_length H E] [subadditive_bound_class H C]

theorem triple_component_bound : bounded_by_iterate_transcendence_lift_instances H s (triple_step_function E C x y (z, u, v)).1 (max i (max j (max k (max l m))) + 1000) ∧
    bounded_by_iterate_transcendence_lift_instances H s (triple_step_function E C x y (z, u, v)).2.1 (max i (max j (max k (max l m))) + 1000) ∧
    bounded_by_iterate_transcendence_lift_instances H s (triple_step_function E C x y (z, u, v)).2.2 (max i (max j (max k (max l m))) + 1000) := by
  unfold triple_step_function
  exact ⟨.lift_quintuple x y z u v fun _ => .Le_antitone inferInstance (by decide),
    .lift_quintuple x y z u v fun _ => .Le_antitone inferInstance (by decide),
    .lift_quintuple x y z u v fun _ => .Le_antitone inferInstance (by decide)⟩

omit [bounded_by_iterate_transcendence_lift_instances H s x i] [bounded_by_iterate_transcendence_lift_instances H s y j] [bounded_by_iterate_transcendence_lift_instances H s z k] [bounded_by_iterate_transcendence_lift_instances H s u l] [bounded_by_iterate_transcendence_lift_instances H s v m] in
theorem energy_bound_monotone_in_dimension (hH : good_basis_data H) (a d : ℕ) : scaled_iterated_value E C a d ≤ iterated_99_composition H (a + d) := by
  have ⟨_, _⟩ : bounded_by_iterate_transcendence_lift_instances H (a + d) a 0 ∧ bounded_by_iterate_transcendence_lift_instances H (a + d) d 0 := ⟨.lift_to_extended_index le_self_add, .lift_to_extended_index le_add_self⟩
  unfold scaled_iterated_value iterate_triple_third_component
  have o : bounded_by_iterate_transcendence_lift_instances H (a + d) (8 * a) 10 := .Le_antitone inferInstance (by decide)
  have one : bounded_by_iterate_transcendence_lift_instances H (a + d) 1 10 := .Le_antitone inferInstance (by decide)
  have it := (bounded_by_iterate_transcendence_lift_instances.iterate (F := triple_step_function E C d (8 * a)) (a := (1, 1, 1)) (i := 10)
    (P := fun j (p : ℕ × ℕ × ℕ) => bounded_by_iterate_transcendence_lift_instances H (a + d) p.1 j ∧ bounded_by_iterate_transcendence_lift_instances H (a + d) p.2.1 j ∧ bounded_by_iterate_transcendence_lift_instances H (a + d) p.2.2 j)
    1000 ⟨one, one, one⟩ (fun j p l ⟨_, _, _⟩ => ?_) (8 * a + 1)).2.2
  · have : bounded_by_iterate_transcendence_lift_instances H (a + d) (128 * (d + 1) * ((triple_step_function E C d (8 * a))^[8 * a + 1] (1, 1, 1)).2.2)
        (10 + (8 * a + 1) * 1000 + 10) := .Le_antitone inferInstance (by omega)
    exact this.G_le_f_omega hH inferInstance (by decide)
  · have := o.Le_antitone l
    obtain ⟨p₁, p₂, p₃⟩ := triple_component_bound (H := H) (E := E) (C := C) (s := a + d) (x := d) (y := 8 * a)
      (z := p.1) (u := p.2.1) (v := p.2.2)
    exact ⟨p₁.Le_antitone (by omega), p₂.Le_antitone (by omega), p₃.Le_antitone (by omega)⟩

end matrix_quadratic_forms_2.height_approximation_main.approximation_condition_weighted_triple_approximation
