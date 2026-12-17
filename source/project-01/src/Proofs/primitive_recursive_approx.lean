import Proofs.primitive_recursive_approximation
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace transcendence_main_conjectures.primitive_recursive_approximation
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms derivation_frame_existence.primcodable_structure.parametric_vanishing_property
open derivation_frame_existence.primcodable_structure (scaled_val_at_bound polynomial_data_structure independent_pair_structure local_solution_data_group_action_analytic_solution auxiliary_structure_for_height_bound to_matrix sigma_tendsto_at_top)

section feasible_set_def
variable {ι : Type} [Fintype ι] {s r : ℕ} (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ)
def matrix_bound_from_data (A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ) : Prop := q (some i) = 0 ∧
  (∀ j, ∃ v', local_solution_data_group_action_analytic_solution n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧ eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def lie_adjoint_and_bilinear_forms : Prop := (∀ l, polynomial_data_structure n y (a l)) ∧ (∀ o, polynomial_data_structure n y (q o)) ∧ (∀ o, scaled_val_at_bound n (Sum.elim a η) (η' o)) ∧ (∀ o, scaled_val_at_bound n (Sum.elim a η') (η o)) ∧
  (∃ χ, main_construction_polynomial_degree_height_tower n y χ ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0) ∧
  ∃ A, main_construction_polynomial_degree_height_tower n y A ∧ ∃ B, main_construction_polynomial_degree_height_tower n y B ∧ eval q B ≠ 0 ∧ ∃ i v, matrix_bound_from_data n η m f a η' q A B i v
theorem main_equivalence_primitive_recursive_approximation : (∃ a η' q, lie_adjoint_and_bilinear_forms n y η m f a η' q) ↔ polynomially_bounded_transcendence_valuation_bounds n y η m f :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, h2, h3, h4, ⟨χ, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index⟩, A, combined_param, B, tower_height_base, h5, i, v, reduction_coordinate_height_dichotomy⟩ => ⟨χ, A, B, i, v, h1, fun o => ⟨h2 o, h3 o⟩, h4, c1, combined_param, tower_height_base, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, h5, reduction_coordinate_height_dichotomy⟩,
      fun ⟨χ, A, B, i, v, h1, h2, h4, c1, combined_param, tower_height_base, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, h5, reduction_coordinate_height_dichotomy⟩ =>
        ⟨h1, fun o => (h2 o).1, fun o => (h2 o).2, h4, ⟨χ, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index⟩, A, combined_param, B, tower_height_base, h5, i, v, reduction_coordinate_height_dichotomy⟩⟩
end feasible_set_def

structure indexed_family_data (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (n m s r : Γ.α → ℕ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) (f : Γ.α → ℂ) (c : ∀ a, Fin (n a) → ℂ) (η' q : ∀ a, Option (Fin (r a)) → ℂ) : Prop where
  hn : prime_ideal_with_homogeneous_conditions Γ n
  hm : prime_ideal_with_homogeneous_conditions Γ m
  hs : prime_ideal_with_homogeneous_conditions Γ s
  hr : prime_ideal_with_homogeneous_conditions Γ r
  hη : vec_2 Γ η
  hf : bounded_degree_condition_witness_weighted_valuation Γ f
  hc : vec_2 Γ c
  eta_bound : vec_2 Γ η'
  hq : vec_2 Γ q

variable {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] {n m s r : Γ.α → ℕ} {y : ∀ a, ι a → ℂ}
  {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} {f : Γ.α → ℂ} {c : ∀ a, Fin (n a) → ℂ} {η' q : ∀ a, Option (Fin (r a)) → ℂ} (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure)
include K
theorem transfer_property_primitive_recursive_approximation (t : adic_completion_fundamentals Γ ι) (t' : adic_completion_fundamentals Γ κ) (hn : prime_ideal_with_homogeneous_conditions Γ n) (hy : vec_2 Γ y) {Φ : ∀ a, MvPolynomial (κ a) ℂ → Prop}
    (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ P : ∀ z, MvPolynomial (κ (σ z)) ℂ, transcendence_period_bounds Δ P → formula_in_context Δ fun z => Φ (σ z) (P z)) : formula_in_context Γ fun a => ∃ P, main_construction_polynomial_degree_height_tower (n a) (y a) P ∧ Φ a P := by
  have w := pi_fin_is_finite_family K (option_preserves_finite_family K t') hn
  refine pred_iff_subst (function_existence_transfer K w (Φ := fun a x => (∀ l, polynomial_data_structure (n a) (y a) (x l)) ∧ Φ a (mv_poly_from_option_function x)) fun Δ σ μ x hx => ?_)
    fun _ => ⟨fun ⟨x, h1, h2⟩ => ⟨_, ⟨x, h1, rfl⟩, h2⟩, fun ⟨_, ⟨x, h1, e⟩, h2⟩ => ⟨x, h1, e ▸ h2⟩⟩
  have t₁ := index_family_pullback_morphism K μ t
  have t₂ := index_family_pullback_morphism K μ t'
  have w₁ := index_family_pullback_morphism K μ w
  have n₁ := natural_transform_pullback_morphism K μ hn
  have y₁ := element_family_pullback_morphism K μ hy
  have a1 := analytic_property_primitive_recursive_approximation_2 K t₁ w₁ n₁ y₁ hx
  have p := definable_complex_symmetric_function K t₂ n₁ hx
  have a2 := h Δ σ μ _ p
  exact (and_of_pred K a1 a2 :)

variable (D : indexed_family_data Γ n m s r η f c η' q)
include D
theorem pullback_preserves_property_primitive_recursive_approximation {Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} (μ : homogeneous_injective_system Γ Δ σ) : indexed_family_data Δ (fun z => n (σ z)) (fun z => m (σ z)) (fun z => s (σ z)) (fun z => r (σ z)) (fun z => η (σ z))
    (fun z => f (σ z)) (fun z => c (σ z)) (fun z => η' (σ z)) fun z => q (σ z) :=
  ⟨(natural_transform_pullback_morphism K μ D.hn :), (natural_transform_pullback_morphism K μ D.hm :), (natural_transform_pullback_morphism K μ D.hs :), (natural_transform_pullback_morphism K μ D.hr :), (element_family_pullback_morphism K μ D.hη :), (function_pullback_morphism K μ D.hf :), (element_family_pullback_morphism K μ D.hc :), (element_family_pullback_morphism K μ D.eta_bound :), (element_family_pullback_morphism K μ D.hq :)⟩
theorem bilinear_form_witness {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : transcendence_period_bounds Γ A) (hB : transcendence_period_bounds Γ B) {i : ∀ a, Fin (r a)} (hi : flatness_data Γ i) {v : ∀ a, Fin (r a) → Fin (r a) → ℂ} (ratio_le_sum_cross : matrix_weighted_bound_property Γ v) :
    formula_in_context Γ fun a => matrix_bound_from_data (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) (i a) (v a) := by
  have yr := fin_is_finite_family K D.hr
  have implies_real_condition := fin_is_finite_family K D.hn
  have yo := option_preserves_finite_family K yr
  have Y_sum_component := sum_is_type_fn K implies_real_condition yr
  have pointwise_sum_lift := definable_some_option K hi
  have a1 := poly_size_bound K (evaluate_finite_family K D.hq pointwise_sum_lift)
  have z := sum_elim_preserves_family K implies_real_condition D.hc (analytic_option_map_some K D.eta_bound)
  have e := family_restrict_to_inr K D.hη
  have hv' : vec_2 Γ fun a (p : Fin (r a) × Fin (r a)) => v a p.1 p.2 := ratio_le_sum_cross
  have a2 : formula_in_context Γ fun a => ∀ j, ∃ v', local_solution_data_group_action_analytic_solution (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j)) :=
    decidable_forall_sigma K yr (Φ := fun a j => ∃ v', local_solution_data_group_action_analytic_solution (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j))) fun Δ σ μ j hj => by
      have n₁ := index_family_pullback_morphism K μ implies_real_condition
      refine function_existence_transfer K n₁ (Φ := fun w v' => local_solution_data_group_action_analytic_solution (n (σ w)) (Sum.elim (c (σ w)) (η' (σ w) ∘ some)) (η (σ w) (.inr (j w))) (Sum.elim v' (v (σ w) · (j w)))) fun Θ θ μ' v' hx => ?_
      have M := morphism_composition_predicate_morphism_family_closure K μ μ'
      have s₂ := index_family_pullback_morphism K M Y_sum_component
      have y₂ := index_family_pullback_morphism K M implies_real_condition
      have n₂ := natural_transform_pullback_morphism K M D.hn
      have z₂ := element_family_pullback_morphism K M z
      have j₂ := reindex_preserves_finite K μ' hj
      have e₂ := compose_finite_morphism_finite_family K M e j₂
      have v₂ := element_family_pullback_morphism K M hv'
      have v₃ := specialization_preserves K v₂ j₂
      have h_v1_v2_v3 := sum_elim_preserves_family K y₂ hx v₃
      have a := parametric_quaternary_op K s₂ n₂ z₂ e₂ h_v1_v2_v3
      exact a
  have d := (derivation_frame_existence.primcodable_structure.implication_between_properties K).2.2.2 Γ r (fun a p => v a p.1 p.2) D.hr hv'
  have a3 := bool_eq_definable K (definable_eval_complex K yo hB D.eta_bound) (bool_mul_definable K (bool_mul_definable K (bool_mul_definable K (evaluate_finite_family K D.eta_bound pointwise_sum_lift) (definable_eval_complex K yo hA D.eta_bound)) D.hf) (bool_pow_definable K d D.hm))
  have a := and_of_pred K a1 (and_of_pred K a2 a3)
  exact a
theorem bilinear_form_existence_primitive_recursive_approximation {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : transcendence_period_bounds Γ A) (hB : transcendence_period_bounds Γ B) :
    formula_in_context Γ fun a => ∃ i v, matrix_bound_from_data (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) i v := by
  have yr := fin_is_finite_family K D.hr
  refine embed_fin_z_into_fin_ten K yr fun Δ σ μ i hi => ?_
  have y₁ := index_family_pullback_morphism K μ yr
  refine bilinear_existence_transfer K y₁ y₁ fun Θ θ μ' v ratio_le_sum_cross => ?_
  have M := morphism_composition_predicate_morphism_family_closure K μ μ'
  have D' := pullback_preserves_property_primitive_recursive_approximation K D M
  have A' := mv_polynomial_family_pullback_morphism K M hA
  have B' := mv_polynomial_family_pullback_morphism K M hB
  have i' := reindex_preserves_finite K μ' hi
  have a := bilinear_form_witness K D' A' B' i' ratio_le_sum_cross
  exact a
theorem evaluation_identity_primitive_recursive_approximation (t : adic_completion_fundamentals Γ ι) (hy : vec_2 Γ y) : formula_in_context Γ fun a => lie_adjoint_and_bilinear_forms (n a) (y a) (η a) (m a) (f a) (c a) (η' a) (q a) := by
  have yr := fin_is_finite_family K D.hr
  have implies_real_condition := fin_is_finite_family K D.hn
  have yo := option_preserves_finite_family K yr
  have ye := sum_is_type_fn K (fin_is_finite_family K D.hs) yr
  have a1 := analytic_property_primitive_recursive_approximation_2 K t implies_real_condition D.hn hy D.hc
  have a2 := analytic_property_primitive_recursive_approximation_2 K t yo D.hn hy D.hq
  have a3 := analytic_property_primitive_recursive_approximation_3 K (sum_is_type_fn K implies_real_condition ye) yo D.hn (sum_elim_preserves_family K implies_real_condition D.hc D.hη) D.eta_bound
  have a_le_t_minus_invR_times_J_with_Q := analytic_property_primitive_recursive_approximation_3 K (sum_is_type_fn K implies_real_condition yo) ye D.hn (sum_elim_preserves_family K implies_real_condition D.hc D.eta_bound) D.hη
  have iterated_double_bound_ackermann_five := transfer_property_primitive_recursive_approximation K t yo D.hn hy (Φ := fun a χ => Irreducible χ ∧ eval (η' a) χ = 0 ∧ eval (q a) χ = 0 ∧ eval (q a) (pderiv none χ) ≠ 0) fun Δ σ μ χ hχ => by
    have D' := pullback_preserves_property_primitive_recursive_approximation K D μ
    have o := index_family_pullback_morphism K μ yo
    have box_power := ((K.map_aeval_2 Δ _ o).2 χ hχ).2.2
    have box_scalar_multiple := poly_size_bound K (definable_eval_complex K o hχ D'.eta_bound)
    have card_le_two_pow_threshold := poly_size_bound K (definable_eval_complex K o hχ D'.hq)
    have d := definable_partial_derivative K o hχ (definable_none_option K (Γ := Δ) (ι := fun z => Fin (r (σ z))))
    have complex_expression_le_bound := not_of_pred K (poly_size_bound K (definable_eval_complex K o d D'.hq))
    have a := and_of_pred K box_power (and_of_pred K box_scalar_multiple (and_of_pred K card_le_two_pow_threshold complex_expression_le_bound))
    exact a
  have iterate_ack_four_le_ack_six := transfer_property_primitive_recursive_approximation K t yo D.hn hy (Φ := fun a A => ∃ B, main_construction_polynomial_degree_height_tower (n a) (y a) B ∧ eval (q a) B ≠ 0 ∧ ∃ i v, matrix_bound_from_data (n a) (η a) (m a) (f a) (c a) (η' a) (q a) A B i v) fun Δ σ μ A hA => by
    have t₁ := index_family_pullback_morphism K μ t
    have o₁ := index_family_pullback_morphism K μ yo
    have n₁ := natural_transform_pullback_morphism K μ D.hn
    have y₁ := element_family_pullback_morphism K μ hy
    have a := transfer_property_primitive_recursive_approximation K t₁ o₁ n₁ y₁ (Φ := fun z B => eval (q (σ z)) B ≠ 0 ∧
      ∃ i v, matrix_bound_from_data (n (σ z)) (η (σ z)) (m (σ z)) (f (σ z)) (c (σ z)) (η' (σ z)) (q (σ z)) (A z) B i v) fun Θ θ μ' B hB => by
      have M := morphism_composition_predicate_morphism_family_closure K μ μ'
      have D' := pullback_preserves_property_primitive_recursive_approximation K D M
      have o := index_family_pullback_morphism K M yo
      have A' := mv_polynomial_family_pullback_morphism K μ' hA
      have box_power := not_of_pred K (poly_size_bound K (definable_eval_complex K o hB D'.hq))
      have box_scalar_multiple := bilinear_form_existence_primitive_recursive_approximation K D' A' hB
      have a := and_of_pred K box_power box_scalar_multiple
      exact a
    exact a
  have a := and_of_pred K a1 (and_of_pred K a2 (and_of_pred K a3 (and_of_pred K a_le_t_minus_invR_times_J_with_Q (and_of_pred K iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six))))
  exact a
omit D in
theorem evaluation_identity_extended (t : adic_completion_fundamentals Γ ι) (hn : prime_ideal_with_homogeneous_conditions Γ n) (hm : prime_ideal_with_homogeneous_conditions Γ m) (hs : prime_ideal_with_homogeneous_conditions Γ s) (hr : prime_ideal_with_homogeneous_conditions Γ r) (hy : vec_2 Γ y) (hη : vec_2 Γ η) (hf : bounded_degree_condition_witness_weighted_valuation Γ f) :
    formula_in_context Γ fun a => polynomially_bounded_transcendence_valuation_bounds (n a) (y a) (η a) (m a) (f a) := by
  have implies_real_condition := fin_is_finite_family K hn
  have yo := option_preserves_finite_family K (fin_is_finite_family K hr)
  refine pred_iff_subst ?_ fun a => main_equivalence_primitive_recursive_approximation (n a) (y a) (η a) (m a) (f a)
  refine function_existence_transfer K implies_real_condition fun Δ₁ σ₁ m₁ c hc => ?_
  have o₁ := index_family_pullback_morphism K m₁ yo
  refine function_existence_transfer K o₁ fun Δ₂ σ₂ m₂ η' eta_bound => ?_
  have o₂ := index_family_pullback_morphism K m₂ o₁
  refine function_existence_transfer K o₂ fun Δ σ m₃ q hq => ?_
  have M₂ := morphism_composition_predicate_morphism_family_closure K m₂ m₃
  have M := morphism_composition_predicate_morphism_family_closure K m₁ M₂
  have t' := index_family_pullback_morphism K M t
  have y' := element_family_pullback_morphism K M hy
  have D : indexed_family_data Δ (fun z => n (σ₁ (σ₂ (σ z)))) (fun z => m (σ₁ (σ₂ (σ z)))) (fun z => s (σ₁ (σ₂ (σ z)))) (fun z => r (σ₁ (σ₂ (σ z)))) (fun z => η (σ₁ (σ₂ (σ z))))
      (fun z => f (σ₁ (σ₂ (σ z)))) (fun z => c (σ₂ (σ z))) (fun z => η' (σ z)) q :=
    ⟨(natural_transform_pullback_morphism K M hn :), (natural_transform_pullback_morphism K M hm :), (natural_transform_pullback_morphism K M hs :), (natural_transform_pullback_morphism K M hr :), (element_family_pullback_morphism K M hη :), (function_pullback_morphism K M hf :), (element_family_pullback_morphism K M₂ hc :), (element_family_pullback_morphism K m₃ eta_bound :), hq⟩
  have a := evaluation_identity_primitive_recursive_approximation K D t' y'
  exact a
end transcendence_main_conjectures.primitive_recursive_approximation

theorem transcendence_main_conjectures.primitive_recursive_approximation.namespace_composition_theorem (full_closure_structure_instance : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) : transcendence_main_conjectures.pointwise_parametrized_relation_lift := fun _ _ _ _ t _ _ _ _ _ _ _ hn hm hs hr hy hη hf => transcendence_main_conjectures.primitive_recursive_approximation.evaluation_identity_extended full_closure_structure_instance t hn hm hs hr hy hη hf
