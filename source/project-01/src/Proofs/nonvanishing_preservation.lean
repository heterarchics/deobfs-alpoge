import Proofs.measurable_closure_axioms
import Proofs.predicate_morphism_closure
import Proofs.vandermonde_determinant
set_option autoImplicit false

namespace derivation_frame_existence.primcodable_structure.elliptic_curve_axioms
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure
variable (K : full_closure_structure) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {p : Γ.α → ℕ}
include K
theorem inv_2 {F : Γ.α → ℂ} (h : bounded_degree_condition_witness_weighted_valuation Γ F) : bounded_degree_condition_witness_weighted_valuation Γ fun a => (F a)⁻¹ := by
  have f : bounded_degree_condition_witness_weighted_valuation (Γ.element_family_pullback_morphism fun _ => Unit) fun z => F z.1 := prime_ideal K (index_map_apply K Γ fun _ => Unit) h
  have s : bounded_degree_condition_witness_weighted_valuation (Γ.element_family_pullback_morphism fun _ => Unit) fun z => z.2 () := (approx_of_leq_R K (val_zero_is_zero_valuation_transfer_and_valuation_properties K Γ fun _ => Unit) (commutator_N_d _ ()) :)
  exact pred_iff_subst (analytic_or K (eq K (sigma_fst_U K f s) (analytic_one K _)) (and_of_pred K (eq K f (constant_bound_in_T K _)) (eq K s (constant_bound_in_T K _)))) fun z => term_inv (z.2 ()) (F z.1)
theorem map_div_2 {F G : Γ.α → ℂ} (h : bounded_degree_condition_witness_weighted_valuation Γ F) (h' : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a / G a := vanishing_property_congruence (sigma_fst_U K h (inv_2 K h')) fun a => div_eq_mul_inv (F a) (G a)
theorem bounded_of_le {n : Γ.α → ℕ} (h : prime_ideal_with_homogeneous_conditions Γ n) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ((n a : ℤ) : ℂ) := K.morphism_encodability_closure.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1
theorem vanishing_lifting (hp : prime_ideal_with_homogeneous_conditions Γ p) {u : ∀ a, Fin (p a) → ℂ} (h : vec_2 Γ u) : bounded_degree_condition_witness_weighted_valuation Γ fun a => (Matrix.vandermonde (u a)).det := by
  have w := left_projection_relation K Γ fun a => Fin (p a) × Fin (p a)
  obtain ⟨d1, d2⟩ := ((K.bprime_vanishes_on_shifted_rep (Γ.index_reindexing_map fun a => Fin (p a) × Fin (p a)) (fun z => Fin (p z.1)) (fun z => Fin (p z.1)) fun _ => 0).2.2.2.2.1 fun z => z.2).1
    (snd_on_left_injection K Γ fun a => Fin (p a) × Fin (p a))
  have a1 : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map fun a => Fin (p a) × Fin (p a)) fun z => u z.1 z.2.2 - u z.1 z.2.1 := (coeff_map_sum K (analytic_apply_shift K w h d2) (analytic_apply_shift K w h d1) :)
  have a2 : formula_in_context (Γ.index_reindexing_map fun a => Fin (p a) × Fin (p a)) fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2 := (nat_val_le_is_prop K (nat_val_add K (vec_val_fin_to_nat_valued K d1) (commutator_N_d _ 1)) (vec_val_fin_to_nat_valued K d2) :)
  have a3 : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map fun a => Fin (p a) × Fin (p a)) fun z => if (z.2.1 : ℕ) + 1 ≤ z.2.2 then u z.1 z.2.2 - u z.1 z.2.1 else 1 :=
    (K.morphism_encodability_closure.1 _ _ _ a1 (analytic_one K _)).2.2.2.2.2 (fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2) a2
  exact vanishing_property_congruence (probability_x K (fin_suffix K (filtered_measure K hp) (filtered_measure K hp)) a3) fun a => vandermonde_determinant_product (u a)
theorem det (hp : prime_ideal_with_homogeneous_conditions Γ p) {M : ∀ a, Fin (p a) × Fin (p a) → ℂ} (h : vec_2 Γ M) : bounded_degree_condition_witness_weighted_valuation Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  have w := left_projection_relation K Γ fun a => Fin (p a) → Fin (p a)
  have w' := left_projection_relation K (Γ.index_reindexing_map fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have i := snd_on_left_injection K (Γ.index_reindexing_map fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have d : flatness_data ((Γ.index_reindexing_map fun a => Fin (p a) → Fin (p a)).index_reindexing_map fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1)) fun r => r.1.2 r.2 :=
    (K.bprime_vanishes_on_shifted_rep ((Γ.index_reindexing_map fun a => Fin (p a) → Fin (p a)).index_reindexing_map fun s => Fin (p s.1)) (fun r => Fin (p r.1.1)) (fun r => Fin (p r.1.1)) fun r => p r.1.1).2.2.2.2.2.1
      (fun r => r.1.2) (fun r => r.2) (value_function_pullback_along_sigma K w' (snd_on_left_injection K Γ fun a => Fin (p a) → Fin (p a)) :) i
  have d' : flatness_data ((Γ.index_reindexing_map fun a => Fin (p a) → Fin (p a)).index_reindexing_map fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1) × Fin (p r.1.1)) fun r => (r.2, r.1.2 r.2) := vec_val_pair K i d
  have m : homogeneous_injective_system Γ ((Γ.index_reindexing_map fun a => Fin (p a) → Fin (p a)).index_reindexing_map fun s => Fin (p s.1)) fun r => r.1.1 := relation_compose K w w'
  have hp' : prime_ideal_with_homogeneous_conditions (Γ.index_reindexing_map fun a => Fin (p a) → Fin (p a)) fun s => p s.1 := (value_function_pullback_along_sigma K w hp :)
  have p0 := analytic_apply_shift K m h (v := fun r => (r.2, r.1.2 r.2)) d'
  have a1 : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map fun a => Fin (p a) → Fin (p a)) fun s => ∏ j, M s.1 (j, s.2 j) := (probability_x K (filtered_measure K hp') p0 :)
  have a2 : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map fun a => Fin (p a) → Fin (p a)) fun s => (Matrix.vandermonde fun j => (((s.2 j : ℕ) : ℤ) : ℂ)).det :=
    vanishing_lifting K (Γ := Γ.index_reindexing_map fun a => Fin (p a) → Fin (p a)) (p := fun s => p s.1) hp' (u := fun s j => (((s.2 j : ℕ) : ℤ) : ℂ)) (bounded_of_le K (vec_val_fin_to_nat_valued K d) :)
  have a3 : bounded_degree_condition_witness_weighted_valuation Γ fun a => (Matrix.vandermonde fun j : Fin (p a) => (((j : ℕ) : ℤ) : ℂ)).det :=
    vanishing_lifting K hp (u := fun a j => (((j : ℕ) : ℤ) : ℂ)) (bounded_of_le K (vec_val_fin_to_nat_valued K (snd_on_left_injection K Γ fun a => Fin (p a))) :)
  have t : adic_completion_fundamentals Γ fun a => Fin (p a) → Fin (p a) := ((K.bprime_vanishes_on_shifted_rep Γ (fun a => Fin (p a)) (fun a => Fin (p a)) p).2.2.1 (filtered_measure K hp)).2.1 hp
  exact vanishing_property_congruence (map_div_2 K (sum_is_type_fn K t (sigma_fst_U K a1 a2)) a3) fun a => pullback_section (M a)
end derivation_frame_existence.primcodable_structure.elliptic_curve_axioms

open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure in
theorem derivation_frame_existence.primcodable_structure.implication_between_properties : full_closure_structure → derivation_frame_existence.primcodable_structure.uniform_bound_properties := fun K =>
  ⟨fun _ _ _ h h' => ⟨analytic_or K h h', implies_of_pred K h h'⟩, fun _ _ _ h h' => ⟨elliptic_curve_axioms.inv_2 K h, elliptic_curve_axioms.map_div_2 K h h'⟩,
    fun _ _ _ _ t => ⟨fun _ h => (measurable_sigma_exists_fiber K t h :), fun _ h => (fin4_to_finsupp K t h :)⟩, fun _ _ _ hp h => elliptic_curve_axioms.det K hp h⟩
