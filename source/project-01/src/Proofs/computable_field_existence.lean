import Proofs.quadratic_form_auxiliary_data
import Proofs.complex_embedding_primcodable

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec

theorem primcodable_field_existence : ∃ _ : Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic, computable_add_mul_on_algebraic_closure :=
  have ⟨i, h, _⟩ := number_field_discriminant_height_bounds.primcodable_complex_embedding_exists
  ⟨i, h.add, h.mul⟩

theorem computable_field_completeness [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] (field : computable_add_mul_on_algebraic_closure) {β : ℕ → ℕ} (hβ : Computable β)
    (sound : main_existence_statement_matrix_quadratic_forms) (complete : computable_bound_existence_matrix_quadratic_forms_3 β) (search : computable_classification) : lattice_function_correctness β := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := search field
  refine ⟨fun x => (List.range (β x.2 + 1)).flatMap fun g => R (x, g, H x.2), number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_flatMap
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_range_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (hβ.comp .snd) (.const 1))) (h := fun (x : algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ) g => R (x, g, H x.2))
    (hR.comp (Computable.fst.pair (Computable.snd.pair (hH.comp (Computable.snd.comp .fst))))),
    fun α n _ h₂ deg field_sum_sq_bound => ⟨fun x hx => ?_, fun A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, trivial_cone_ring_equiv_extension⟩ := (search α n g (H n)).1 x hx
    obtain ⟨A, good, h_dim_3⟩ := sound g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, trivial_cone_ring_equiv_extension A h_dim_3⟩
  · obtain ⟨k, m, c, valid, small, h_dim_3⟩ := complete _ n A h₂ deg field_sum_sq_bound good
    obtain ⟨x, hx, trivial_cone_ring_equiv_extension⟩ := (search α n _ (H n)).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, trivial_cone_ring_equiv_extension A h_dim_3⟩

end matrix_quadratic_forms_2
