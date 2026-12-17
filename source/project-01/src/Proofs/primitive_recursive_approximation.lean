import Proofs.transcendence_witness
import Proofs.definable_vanishing_property
import Proofs.nonvanishing_preservation
import Proofs.bounded_rational_combination
import Proofs.graded_data_measurable_structure
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace transcendence_main_conjectures.primitive_recursive_approximation
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms derivation_frame_existence.primcodable_structure.parametric_vanishing_property
open derivation_frame_existence.primcodable_structure (scaled_val_at_bound polynomial_data_structure independent_pair_structure local_solution_data_group_action_analytic_solution auxiliary_structure_for_height_bound to_matrix sigma_tendsto_at_top)

def inductive_hypothesis {p c : ℕ} (b m : ℕ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) (v : Fin c → Fin p → Fin p → ℂ) : Prop :=
  (∀ j, to_matrix (u j) (v j) ≠ 0 ∧ ∀ i, local_solution_data_group_action_analytic_solution b τ (u j i) fun a => v j a i) ∧ auxiliary_structure_for_height_bound b (fun _ : Unit => (0 : ℂ)) (fun j => sigma_tendsto_at_top (to_matrix (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
def inverse_sq_list {ι : Type} [Fintype ι] {p c : ℕ} (E b n m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) : Prop :=
  continuity_law_structure E b m τ u f ∧ scaled_val_at_bound n y f ∧ ∀ i, scaled_val_at_bound n y (τ i) ∧ ∀ j, scaled_val_at_bound n y (u j i)
theorem approximation_condition_equivalence {ι : Type} [Fintype ι] (E b n : ℕ) (y : ι → ℂ) :
    (∃ m ≤ b, ∃ p ≤ b, ∃ c ≤ b, ∃ (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ), inverse_sq_list E b n m y τ u f) ↔ fiber_structure E b n y :=
  ⟨fun ⟨m, _, p, _, c, _, h⟩ => ⟨m, p, c, h⟩, fun ⟨m, p, c, τ, u, f, h⟩ => ⟨m, h.1.2.2.2.1, p, h.1.2.1, c, h.1.2.2.1, τ, u, f, h⟩⟩

variable {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] {E b n m p c : Γ.α → ℕ} {f g : Γ.α → ℂ} (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure)
include K
theorem zero_function_is_primitive_recursive_approximation_2 : bounded_degree_condition_witness_weighted_valuation Γ fun _ => (0 : ℂ) := vanishing_property_congruence (K.morphism_encodability_closure.2.1 Γ (fun _ => 0) (commutator_N_d (0 : ℤ))) fun _ => Int.cast_zero
theorem zero_function_is_primitive_recursive_approximation_3 : vec_2 Γ fun a (_ : ι a) => (0 : ℂ) := zero_function_is_primitive_recursive_approximation_2 K
theorem quotient_preserves (hf : bounded_degree_condition_witness_weighted_valuation Γ f) (hg : bounded_degree_condition_witness_weighted_valuation Γ g) : bounded_degree_condition_witness_weighted_valuation Γ fun a => f a / g a := derivation_frame_existence.primcodable_structure.wirtinger_coefficients.adjugate_times_eval (derivation_frame_existence.primcodable_structure.implication_between_properties K) hf hg
theorem positive_n_implies (h : prime_ideal_with_homogeneous_conditions Γ n) : formula_in_context Γ fun a => 0 < n a := pred_iff_subst (le K (const_nat_is_pred 1) h) fun _ => Nat.succ_le_iff
theorem specialization_preserves {x : ∀ a, ι a × κ a → ℂ} (h : vec_2 Γ x) {j : ∀ a, κ a} (hj : flatness_data Γ j) : vec_2 Γ fun a l => x a (l, j a) :=
  analytic_definable_of_substitution K (x := fun a l => x a (l, j a)) fun Δ σ μ l hl => by
    have j' := reindex_preserves_finite K μ hj
    have q := pair_definable_intro K hl j'
    exact (compose_finite_morphism_finite_family K μ h q :)
theorem analytic_option_map_some {x : ∀ a, Option (ι a) → ℂ} (h : vec_2 Γ x) : vec_2 Γ fun a => x a ∘ some :=
  analytic_definable_of_substitution K (x := fun a => x a ∘ some) fun Δ σ μ l hl => by
    have q := definable_some_option K hl
    have a := compose_finite_morphism_finite_family K μ h q
    exact a
theorem analytic_pair_indexed_family (hp : prime_ideal_with_homogeneous_conditions Γ p) {u : ∀ a, Fin (p a) → ℂ} (hu : vec_2 Γ u) {x : ∀ a, Fin (p a) × Fin (p a) → ℂ} (hx : vec_2 Γ x) : bounded_degree_condition_witness_weighted_valuation Γ fun a => to_matrix (u a) fun l i => x a (l, i) :=
  derivation_frame_existence.primcodable_structure.wirtinger_coefficients.bilinear_form_measurable K (derivation_frame_existence.primcodable_structure.implication_between_properties K) (v := fun a l i => x a (l, i)) hp hu hx
section
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : adic_completion_fundamentals Γ ι) (t' : adic_completion_fundamentals Γ κ) (hn : prime_ideal_with_homogeneous_conditions Γ n) {y : ∀ a, ι a → ℂ} (hy : vec_2 Γ y) {x : ∀ a, κ a → ℂ} (hx : vec_2 Γ x)
include t t' hn hy hx
theorem analytic_property_primitive_recursive_approximation_2 : formula_in_context Γ fun a => ∀ w, polynomial_data_structure (n a) (y a) (x a w) :=
  decidable_forall_sigma K t' (Φ := fun a w => polynomial_data_structure (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := index_family_pullback_morphism K μ t
    have n₁ := natural_transform_pullback_morphism K μ hn
    have y₁ := element_family_pullback_morphism K μ hy
    have v := compose_finite_morphism_finite_family K μ hx hw
    exact (parametric_composite_op2 K t₁ n₁ y₁ v :)
theorem analytic_property_primitive_recursive_approximation_3 : formula_in_context Γ fun a => ∀ w, scaled_val_at_bound (n a) (y a) (x a w) :=
  decidable_forall_sigma K t' (Φ := fun a w => scaled_val_at_bound (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := index_family_pullback_morphism K μ t
    have n₁ := natural_transform_pullback_morphism K μ hn
    have y₁ := element_family_pullback_morphism K μ hy
    have v := compose_finite_morphism_finite_family K μ hx hw
    exact (parametric_composite_op1 K t₁ n₁ y₁ v :)
end

section
variable (hb : prime_ideal_with_homogeneous_conditions Γ b) (hm : prime_ideal_with_homogeneous_conditions Γ m) (hp : prime_ideal_with_homogeneous_conditions Γ p) (hc : prime_ideal_with_homogeneous_conditions Γ c) {τ : ∀ a, Fin (p a) → ℂ} (hτ : vec_2 Γ τ) {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} (hu : matrix_weighted_bound_property Γ u) (hf : bounded_degree_condition_witness_weighted_valuation Γ f)
include hb hm hp hc hτ hu hf
theorem analytic_pair_decomposition {x : ∀ a, Fin (c a) → Fin (p a) × Fin (p a) → ℂ} (hx : matrix_weighted_bound_property Γ x) : formula_in_context Γ fun a => inductive_hypothesis (b a) (m a) (τ a) (u a) (f a) fun j l i => x a j (l, i) := by
  have yp := fin_is_finite_family K hp
  have point_y_coordinate := fin_is_finite_family K hc
  have J : vec_2 Γ fun a j => to_matrix (u a j) fun l i => x a j (l, i) :=
    analytic_definable_of_substitution K (x := fun a j => to_matrix (u a j) fun l i => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := natural_transform_pullback_morphism K μ hp
      have u₁ := analytic_eval_definable K (analytic_substitution K μ hu) hj
      have x₁ := analytic_eval_definable K (analytic_substitution K μ hx) hj
      exact (analytic_pair_indexed_family K p₁ u₁ x₁ :)
  have a1 : formula_in_context Γ fun a => ∀ j, (to_matrix (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, local_solution_data_group_action_analytic_solution (b a) (τ a) (u a j i) fun l => x a j (l, i) :=
    decidable_forall_sigma K point_y_coordinate (Φ := fun a j => (to_matrix (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, local_solution_data_group_action_analytic_solution (b a) (τ a) (u a j i) fun l => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := index_family_pullback_morphism K μ yp
      have u₁ := analytic_eval_definable K (analytic_substitution K μ hu) hj
      have x₁ := analytic_eval_definable K (analytic_substitution K μ hx) hj
      have box_power := not_of_pred K (poly_size_bound K (compose_finite_morphism_finite_family K μ J hj))
      have box_scalar_multiple : formula_in_context Δ fun z => ∀ i, local_solution_data_group_action_analytic_solution (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i) :=
        decidable_forall_sigma K p₁ (Φ := fun z i => local_solution_data_group_action_analytic_solution (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i)) fun Θ θ μ' i hi => by
          have M := morphism_composition_predicate_morphism_family_closure K μ μ'
          have p₂ := index_family_pullback_morphism K M yp
          have b₂ := natural_transform_pullback_morphism K M hb
          have τ₂ := element_family_pullback_morphism K M hτ
          have sum_problem_instance_parameters := compose_finite_morphism_finite_family K μ' u₁ hi
          have x₂ := element_family_pullback_morphism K μ' x₁
          have x₃ := specialization_preserves K x₂ hi
          exact (parametric_quaternary_op K p₂ b₂ τ₂ sum_problem_instance_parameters x₃ :)
      exact (and_of_pred K box_power box_scalar_multiple :)
  have yb := sum_is_type_fn K (option_preserves_finite_family K yp) (option_preserves_finite_family K (sum_is_type_fn K yp yp))
  have B : vec_2 Γ fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      sigma_tendsto_at_top ((to_matrix (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2 :=
    analytic_definable_of_substitution K (x := fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      sigma_tendsto_at_top ((to_matrix (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2) fun Δ σ μ q hq => by
      have d := (pair_definable_iff K).1 hq
      have p₁ := natural_transform_pullback_morphism K μ hp
      have m₁ := natural_transform_pullback_morphism K μ hm
      have f₁ := function_pullback_morphism K μ hf
      have τ₁ := element_family_pullback_morphism K μ hτ
      have u₁ := analytic_eval_definable K (analytic_substitution K μ hu) d.1
      have j₁ := compose_finite_morphism_finite_family K μ J d.1
      have s := quotient_preserves K (bool_pow_definable K j₁ m₁) f₁
      have w := derivation_frame_existence.primcodable_structure.wirtinger_coefficients.sc_iterate_predicate K (derivation_frame_existence.primcodable_structure.implication_between_properties K) p₁ s τ₁ u₁ (definable_complex_one K)
      have a := evaluate_finite_family K w d.2
      exact a
  have a2 := derivation_frame_existence.primcodable_structure.implication_chain_computable_height_bounds_4_3 K (derivation_frame_existence.primcodable_structure.implication_between_properties K) (field_extension_valuation_closure K) Γ (fun _ => Unit) (unit_is_type_fn K) (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c (fun _ _ => 0)
    (fun a j => sigma_tendsto_at_top ((to_matrix (u a j) fun l i => x a j (l, i)) ^ m a / f a) (τ a) (u a j) 1) (fun _ _ _ => 0) yb hb hc (zero_function_is_primitive_recursive_approximation_2 K) B (zero_function_is_primitive_recursive_approximation_2 K)
  have a := and_of_pred K a1 a2
  exact a
theorem analytic_construction_primitive_recursive_approximation (hE : prime_ideal_with_homogeneous_conditions Γ E) : formula_in_context Γ fun a => continuity_law_structure (E a) (b a) (m a) (τ a) (u a) (f a) := by
  have yp := fin_is_finite_family K hp
  have point_y_coordinate := fin_is_finite_family K hc
  have a1 : formula_in_context Γ fun a => ∀ i, τ a i ≠ 0 := decidable_forall_sigma K yp (Φ := fun a i => τ a i ≠ 0) fun Δ σ μ i hi => (not_of_pred K (poly_size_bound K (compose_finite_morphism_finite_family K μ hτ hi)) :)
  have a2 : formula_in_context Γ fun a => ∃ v, inductive_hypothesis (b a) (m a) (τ a) (u a) (f a) v := by
    refine pred_iff_subst (bilinear_existence_transfer K (product_preserves_finite_family K yp yp) point_y_coordinate (Φ := fun a x => inductive_hypothesis (b a) (m a) (τ a) (u a) (f a) fun j l i => x j (l, i)) fun Δ σ μ x hx => ?_)
      fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨v, h⟩ => ⟨fun j q => v j q.1 q.2, h⟩⟩
    have b₁ := natural_transform_pullback_morphism K μ hb
    have m₁ := natural_transform_pullback_morphism K μ hm
    have p₁ := natural_transform_pullback_morphism K μ hp
    have c₁ := natural_transform_pullback_morphism K μ hc
    have τ₁ := element_family_pullback_morphism K μ hτ
    have u₁ := analytic_substitution K μ hu
    have f₁ := function_pullback_morphism K μ hf
    have a := analytic_pair_decomposition K b₁ m₁ p₁ c₁ τ₁ u₁ f₁ hx
    exact a
  have a := and_of_pred K (positive_n_implies K hp) (and_of_pred K (le K hp hb) (and_of_pred K (le K hc hb) (and_of_pred K (le K hm hb) (and_of_pred K (parametric_binary_op K yp hE hτ) (and_of_pred K (not_of_pred K (poly_size_bound K hf)) (and_of_pred K a1 a2))))))
  exact a
theorem analytic_finite_type_primitive_recursive_approximation_2 [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι) (hE : prime_ideal_with_homogeneous_conditions Γ E) (hn : prime_ideal_with_homogeneous_conditions Γ n) {y : ∀ a, ι a → ℂ} (hy : vec_2 Γ y) :
    formula_in_context Γ fun a => inverse_sq_list (E a) (b a) (n a) (m a) (y a) (τ a) (u a) (f a) := by
  have yp := fin_is_finite_family K hp
  have finite_product := product_preserves_finite_family K (fin_is_finite_family K hc) yp
  have a1 := analytic_construction_primitive_recursive_approximation K hb hm hp hc hτ hu hf hE
  have a2 := parametric_composite_op1 K t hn hy hf
  have a3 := analytic_property_primitive_recursive_approximation_3 K t yp hn hy hτ
  have a_le_t_minus_invR_times_J_with_Q := analytic_property_primitive_recursive_approximation_3 K t finite_product hn hy (x := fun a q => u a q.1 q.2) hu
  exact pred_iff_subst (and_of_pred K a1 (and_of_pred K a2 (and_of_pred K a3 a_le_t_minus_invR_times_J_with_Q))) fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i => ⟨h.1 i, fun j => h.2 (j, i)⟩, fun h => ⟨fun i => (h i).1, fun q => (h q.2).2 q.1⟩⟩
end

theorem analytic_finite_type_primitive_recursive_approximation_3 [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι) (hE : prime_ideal_with_homogeneous_conditions Γ E) (hb : prime_ideal_with_homogeneous_conditions Γ b) (hn : prime_ideal_with_homogeneous_conditions Γ n) {y : ∀ a, ι a → ℂ} (hy : vec_2 Γ y) :
    formula_in_context Γ fun a => fiber_structure (E a) (b a) (n a) (y a) := by
  refine pred_iff_subst ?_ fun a => approximation_condition_equivalence (E a) (b a) (n a) (y a)
  refine bounded_nat_existence_transfer K hb fun Δ₁ σ₁ m₁ m hm => ?_
  have b₁ := natural_transform_pullback_morphism K m₁ hb
  refine bounded_nat_existence_transfer K b₁ fun Δ₂ σ₂ m₂ p hp => ?_
  have b₂ := natural_transform_pullback_morphism K m₂ b₁
  refine bounded_nat_existence_transfer K b₂ fun h_eval_zero_11 σ₃ m₃ c hc => ?_
  have p₃ := natural_transform_pullback_morphism K m₃ hp
  have y₃ := fin_is_finite_family K p₃
  refine function_existence_transfer K y₃ fun h_transfer_3 σ₄ m₄ τ hτ => ?_
  have y₄ := index_family_pullback_morphism K m₄ y₃
  have c₄ := index_family_pullback_morphism K m₄ (fin_is_finite_family K hc)
  refine bilinear_existence_transfer K y₄ c₄ fun h_embedding σ₅ h_closure_3 u hu => ?_
  refine complex_existence_transfer K fun Δ σ h_rank_mono f hf => ?_
  have M₅ := morphism_composition_predicate_morphism_family_closure K h_closure_3 h_rank_mono
  have M₄ := morphism_composition_predicate_morphism_family_closure K m₄ M₅
  have M₃ := morphism_composition_predicate_morphism_family_closure K m₃ M₄
  have M₂ := morphism_composition_predicate_morphism_family_closure K m₂ M₃
  have M := morphism_composition_predicate_morphism_family_closure K m₁ M₂
  have b' := natural_transform_pullback_morphism K M hb
  have m' := natural_transform_pullback_morphism K M₂ hm
  have p' := natural_transform_pullback_morphism K M₃ hp
  have c' := natural_transform_pullback_morphism K M₄ hc
  have τ' := element_family_pullback_morphism K M₅ hτ
  have u' := analytic_substitution K h_rank_mono hu
  have t' := index_family_pullback_morphism K M t
  have E' := natural_transform_pullback_morphism K M hE
  have n' := natural_transform_pullback_morphism K M hn
  have y' := element_family_pullback_morphism K M hy
  have a := analytic_finite_type_primitive_recursive_approximation_2 K b' m' p' c' τ' u' hf t' E' n' y'
  exact a
end transcendence_main_conjectures.primitive_recursive_approximation

theorem transcendence_main_conjectures.primitive_recursive_approximation.instance_from (full_closure_structure_instance : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) : transcendence_main_conjectures.transfer_to_number_field := fun _ _ _ _ t _ _ _ _ hE hb hn hy => transcendence_main_conjectures.primitive_recursive_approximation.analytic_finite_type_primitive_recursive_approximation_3 full_closure_structure_instance t hE hb hn hy
