import Proofs.measurable_closure_axioms
import Proofs.measurable_composition_laws

set_option autoImplicit false
noncomputable section
namespace derivation_frame_existence.primcodable_structure
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure measurability_and_transfer
namespace wirtinger_coefficients

def witness_condition_measurability_and_witness_data {ι : Type} [Fintype ι] {p c : ℕ} (E b m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ)
    (v : Fin c → Fin p → Fin p → ℂ) (ξ : Fin c → ℂ) (f : ℂ) : Prop :=
  independent_pair_structure E τ ∧ f ≠ 0 ∧ scaled_val_at_bound b y f ∧ (∀ a, τ a ≠ 0 ∧ scaled_val_at_bound b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ to_matrix (u j) (v j) ≠ 0 ∧ scaled_val_at_bound b y (ξ j) ∧ ∀ i, scaled_val_at_bound b y (u j i) ∧ local_solution_data_group_action_analytic_solution b τ (u j i) fun a => v j a i) ∧
  auxiliary_structure_for_height_bound b (fun _ : Unit => (0 : ℂ)) (fun j (i : Option (Fin p)) => to_matrix (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  auxiliary_structure_for_height_bound b y (fun j => sigma_tendsto_at_top ((to_matrix (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

structure graded_data_structure (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {ι : Γ.α → Type} [∀ a, has_injective_code (ι a)] (E b m c : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : adic_completion_fundamentals Γ ι
  E : prime_ideal_with_homogeneous_conditions Γ E
  b : prime_ideal_with_homogeneous_conditions Γ b
  m : prime_ideal_with_homogeneous_conditions Γ m
  c : prime_ideal_with_homogeneous_conditions Γ c
  p : prime_ideal_with_homogeneous_conditions Γ p
  y : vec_2 Γ y
  τ : vec_2 Γ τ

variable (K : full_closure_structure) (M : uniform_bound_properties) (V : valuation_closure_property) (R : polynomial_evaluation_closure) (C : indexed_family_closure) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, has_injective_code (ι a)] {E b m c p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {f g : Γ.α → ℂ}

include M in
theorem adjugate_times_eval (hf : bounded_degree_condition_witness_weighted_valuation Γ f) (hg : bounded_degree_condition_witness_weighted_valuation Γ g) : bounded_degree_condition_witness_weighted_valuation Γ fun a => f a / g a := (M.2.1 Γ f g hf hg).2
include M in
theorem term_inv (hf : bounded_degree_condition_witness_weighted_valuation Γ f) : bounded_degree_condition_witness_weighted_valuation Γ fun a => (f a)⁻¹ := (M.2.1 Γ f f hf hf).1

include K
theorem graded_data_structure.power_basis_from_adjoin (h : graded_data_structure Γ E b m c y τ) (w : homogeneous_injective_system Γ Δ σ) : graded_data_structure Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => m (σ e))
    (fun e => c (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨indexed_family_pullback_along_sigma K w h.t, natural_transform_pullback_morphism K w h.E, natural_transform_pullback_morphism K w h.b, natural_transform_pullback_morphism K w h.m, natural_transform_pullback_morphism K w h.c, natural_transform_pullback_morphism K w h.p, (analytic_shift_preservation K w h.y :), (analytic_shift_preservation K w h.τ :)⟩

include M
theorem bilinear_form_measurable {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (hp : prime_ideal_with_homogeneous_conditions Γ p) (hu : vec_2 Γ u)
    (ratio_le_sum_cross : vec_2 Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) : bounded_degree_condition_witness_weighted_valuation Γ fun a => to_matrix (u a) (v a) :=
  M.2.2.2 Γ p (fun a q => v a q.1 q.2 / u a q.2) hp
    (measurable_dependent_composition_criterion K fun _ _ w _ hq => (adjugate_times_eval M (analytic_apply_shift K w ratio_le_sum_cross hq :) (analytic_apply_shift K w hu (measurable_pair_projections K hq).2 :) :))

theorem sc_iterate_predicate {u : ∀ a, Fin (p a) → ℂ} (hp : prime_ideal_with_homogeneous_conditions Γ p) (hf : bounded_degree_condition_witness_weighted_valuation Γ f) (hτ : vec_2 Γ τ) (hu : vec_2 Γ u) (hg : bounded_degree_condition_witness_weighted_valuation Γ g) :
    vec_2 Γ fun a => sigma_tendsto_at_top (f a) (τ a) (u a) (g a) := by
  have y := filtered_measure K hp
  have s1 : vec_2 Γ fun a (i : Option (Fin (p a))) => f a / i.elim 1 (τ a) :=
    adjugate_times_eval M (prime_ideal K (left_projection_relation K Γ fun a => Option (Fin (p a))) hf) (option_elim_one_base K y hτ)
  have s2 : vec_2 Γ fun a i => (u a i)⁻¹ := term_inv M hu
  have s := tuple_l_a_P_Q_R K (measurable_option_wrap K y) s1 (option_elim_general_base K (sup_over_finset K y y) (tuple_l_a_P_Q_R K y hu s2) (term_inv M hg))
  exact s

theorem fin2_to_int_embedding (hp : prime_ideal_with_homogeneous_conditions Γ p) (hg : bounded_degree_condition_witness_weighted_valuation Γ g) : vec_2 Γ fun a =>
    (Sum.elim (fun _ => 0) fun _ => (g a)⁻¹ : Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)) → ℂ) :=
  tuple_l_a_P_Q_R K (measurable_option_wrap K (filtered_measure K hp)) (x := fun _ _ => 0) (z := fun a (_ : Option (Fin (p a) ⊕ Fin (p a))) => (g a)⁻¹) (constant_bound_in_T K _)
    (prime_ideal K (left_projection_relation K Γ fun a => Option (Fin (p a) ⊕ Fin (p a))) (term_inv M hg))

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem isomorphic_extension_criterion (h : graded_data_structure Γ E b m c y τ) (hf : bounded_degree_condition_witness_weighted_valuation Γ f) : formula_in_context Γ fun a => scaled_val_at_bound (b a) (y a) (f a) := (V Γ ι h.t b y f h.b h.y hf).2.1

omit M in
include V R in
theorem root_of_mapped_polynomial {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : graded_data_structure Γ E b m c y τ) (hu : vec_2 Γ u)
    (ratio_le_sum_cross : vec_2 Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) :
    formula_in_context Γ fun a => ∀ i, scaled_val_at_bound (b a) (y a) (u a i) ∧ local_solution_data_group_action_analytic_solution (b a) (τ a) (u a i) fun l => v a l i :=
  forall_measurable K (filtered_measure K h.p) (Φ := fun a i => scaled_val_at_bound (b a) (y a) (u a i) ∧ local_solution_data_group_action_analytic_solution (b a) (τ a) (u a i) fun l => v a l i) fun Δ σ w i hi => by
    have h' := h.power_basis_from_adjoin K w
    have x := analytic_apply_shift K w hu hi
    have z : vec_2 Δ fun e l => v (σ e) l (i e) := measurable_dependent_composition_criterion K fun _ _ w' _ hl => (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K w w') ratio_le_sum_cross (vec_val_pair K hl (value_function_pullback_along_sigma K w' hi :) :) :)
    exact and_of_pred K (isomorphic_extension_criterion V h' x) ((R Δ (fun e => Fin (p (σ e))) (filtered_measure K h'.p) _ _ h'.b h'.τ).2 _ _ x z)

variable {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} {v : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {ξ : ∀ a, Fin (c a) → ℂ}
include V R C

theorem full_witness_property (h : graded_data_structure Γ E b m c y τ) (hu : vec_2 Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (ratio_le_sum_cross : vec_2 Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) (hξ : vec_2 Γ ξ) (hf : bounded_degree_condition_witness_weighted_valuation Γ f) :
    formula_in_context Γ fun a => witness_condition_measurability_and_witness_data (E a) (b a) (m a) (y a) (τ a) (u a) (v a) (ξ a) (f a) := by
  have yp := filtered_measure K h.p
  have left_kernel_of_one_minus_eps : vec_2 Γ fun a j => to_matrix (u a j) (v a j) := measurable_dependent_composition_criterion K fun _ σ w j hj =>
    bilinear_form_measurable K M (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (natural_transform_pullback_morphism K w h.p) (measurable_partial_application K (analytic_shift_preservation K w hu :) hj :)
      (measurable_partial_application K (analytic_shift_preservation K w ratio_le_sum_cross :) hj :)
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have s2 := forall_measurable K yp (Φ := fun a i => τ a i ≠ 0 ∧ scaled_val_at_bound (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    and_of_pred K (term_nat_zero K (analytic_apply_shift K w h.τ hi :) :) (isomorphic_extension_criterion V (h.power_basis_from_adjoin K w) (analytic_apply_shift K w h.τ hi :) :)
  have main_theorem_chain_2_main_implication_chains := forall_measurable K (filtered_measure K h.c) (Φ := fun a j => ξ a j ≠ 0 ∧ to_matrix (u a j) (v a j) ≠ 0 ∧ scaled_val_at_bound (b a) (y a) (ξ a j) ∧
      ∀ i, scaled_val_at_bound (b a) (y a) (u a j i) ∧ local_solution_data_group_action_analytic_solution (b a) (τ a) (u a j i) fun l => v a j l i) fun _ σ w j hj =>
    and_of_pred K (term_nat_zero K (analytic_apply_shift K w hξ hj :) :) (and_of_pred K (term_nat_zero K (analytic_apply_shift K w left_kernel_of_one_minus_eps hj :) :) (and_of_pred K (isomorphic_extension_criterion V (h.power_basis_from_adjoin K w) (analytic_apply_shift K w hξ hj :) :)
      (root_of_mapped_polynomial K V R (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (h.power_basis_from_adjoin K w) (measurable_partial_application K (analytic_shift_preservation K w hu :) hj :)
        (measurable_partial_application K (analytic_shift_preservation K w ratio_le_sum_cross :) hj :))))
  have main_theorem_chain_3_main_implication_chains := C Γ (fun _ => Unit) (unit_is_type_valued K Γ) (fun a => Option (Fin (p a))) b c (fun _ _ => 0)
    (fun a j i => to_matrix (u a j) (v a j) ^ m a / f a / i.elim 1 (τ a)) (fun _ _ _ => 0) (measurable_option_wrap K yp) h.b h.c (constant_bound_in_T K _)
    (measurable_dependent_composition_criterion K fun _ _ w _ hq => (adjugate_times_eval M (adjugate_times_eval M (power_sum_product_bound K (analytic_apply_shift K w left_kernel_of_one_minus_eps (measurable_pair_projections K hq).1 :) (natural_transform_pullback_morphism K w h.m)) (prime_ideal K w hf))
      (analytic_apply_shift K w (option_elim_one_base K yp h.τ) (measurable_pair_projections K hq).2 :) :)) (constant_bound_in_T K _)
  have hypotheses_implication_chain := C Γ ι h.t (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c y
    (fun a j => sigma_tendsto_at_top ((to_matrix (u a j) (v a j) * ξ a j) ^ m a / f a) (τ a) (u a j) (ξ a j))
    (fun a j => Sum.elim (fun _ => 0) fun _ => (ξ a j)⁻¹) (sup_over_finset K (measurable_option_wrap K yp) (measurable_option_wrap K (sup_over_finset K yp yp))) h.b h.c h.y
    (measurable_dependent_composition_criterion K fun _ _ w _ hq => by
      have j := (measurable_pair_projections K hq).1
      have x := analytic_apply_shift K w hξ j
      have s := approx_of_leq_R K (sc_iterate_predicate K M (natural_transform_pullback_morphism K w h.p) (adjugate_times_eval M (power_sum_product_bound K (sigma_fst_U K (analytic_apply_shift K w left_kernel_of_one_minus_eps j :) x) (natural_transform_pullback_morphism K w h.m)) (prime_ideal K w hf)) (analytic_shift_preservation K w h.τ :)
        (measurable_partial_application K (analytic_shift_preservation K w hu :) j :) x) (measurable_pair_projections K hq).2
      exact s)
    (measurable_dependent_composition_criterion K fun _ _ w _ hq => (approx_of_leq_R K (fin2_to_int_embedding K M (natural_transform_pullback_morphism K w h.p) (analytic_apply_shift K w hξ (measurable_pair_projections K hq).1 :)) (measurable_pair_projections K hq).2 :))
  have s := and_of_pred K s1 (and_of_pred K (term_nat_zero K hf) (and_of_pred K (isomorphic_extension_criterion V h hf) (and_of_pred K s2 (and_of_pred K main_theorem_chain_2_main_implication_chains (and_of_pred K main_theorem_chain_3_main_implication_chains hypotheses_implication_chain)))))
  exact s

theorem existence_of_t_and_pi (h : graded_data_structure Γ E b m c y τ) (hu : vec_2 Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (ratio_le_sum_cross : vec_2 Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) :
    formula_in_context Γ fun a => ∃ ξ f, witness_condition_measurability_and_witness_data (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f :=
  a2_2 K (filtered_measure K h.c) (Φ := fun a ξ => ∃ f, witness_condition_measurability_and_witness_data (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f) fun _ σ w ξ hξ =>
    witt_index_inr_inr_inr_inl K (Φ := fun e f => witness_condition_measurability_and_witness_data (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e)) (u (σ e)) (v (σ e)) (ξ e) f)
      fun _ ρ w' _ hf => full_witness_property K M V R C (u := fun e => u (σ (ρ e))) (v := fun e => v (σ (ρ e))) (ξ := fun e => ξ (ρ e))
        (h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w')) (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') hu :) (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') ratio_le_sum_cross :) (analytic_shift_preservation K w' hξ :) hf

theorem existence_of_z_v_t_pi (h : graded_data_structure Γ E b m c y τ) : formula_in_context Γ fun a => ∃ (u : Fin (c a) → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
    witness_condition_measurability_and_witness_data (E a) (b a) (m a) (y a) (τ a) u v ξ f := by
  have yp := filtered_measure K h.p
  have point_y_coordinate := filtered_measure K h.c
  have s := a2_2 K (fin_suffix K point_y_coordinate yp) (Φ := fun a U => ∃ W : Fin (c a) × Fin (p a) × Fin (p a) → ℂ, ∃ ξ f,
      witness_condition_measurability_and_witness_data (E a) (b a) (m a) (y a) (τ a) (fun j i => U (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ σ w U hU =>
    a2_2 K (indexed_family_pullback_along_sigma K w (fin_suffix K point_y_coordinate (fin_suffix K yp yp)) :) (Φ := fun e W => ∃ ξ f, witness_condition_measurability_and_witness_data (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e))
      (fun j i => U e (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ ρ w' W hW =>
        existence_of_t_and_pi K M V R C (u := fun e j i => U (ρ e) (j, i)) (v := fun e j l i => W e (j, l, i)) (h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w'))
          (analytic_shift_preservation K w' hU :) hW
  exact pred_iff_subst s fun a => ⟨fun ⟨u, v, r⟩ => ⟨fun q => u q.1 q.2, fun q => v q.1 q.2.1 q.2.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩
end wirtinger_coefficients

theorem main_implication_chain_7 : full_closure_structure → uniform_bound_properties → valuation_closure_property → polynomial_evaluation_closure → indexed_family_closure → power_series_closure := by
  intro K M V R C Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have s := bounded_nat_quantifier_transfer K hb (Φ := fun a c => ∃ m ≤ b a, ∃ (u : Fin c → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
      wirtinger_coefficients.witness_condition_measurability_and_witness_data (E a) (b a) m (y a) (τ a) u v ξ f) fun _ σ w c hc =>
    bounded_nat_quantifier_transfer K (natural_transform_pullback_morphism K w hb) (Φ := fun e m => ∃ (u : Fin (c e) → Fin (p (σ e)) → ℂ) (v : _) (ξ : _) (f : ℂ),
      wirtinger_coefficients.witness_condition_measurability_and_witness_data (E (σ e)) (b (σ e)) m (y (σ e)) (τ (σ e)) u v ξ f) fun _ ρ w' _ hm =>
        wirtinger_coefficients.existence_of_z_v_t_pi K M V R C (y := fun e => y (σ (ρ e))) (τ := fun e => τ (σ (ρ e)))
          ⟨indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K w w') t, natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K w w') hE, natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K w w') hb, hm, natural_transform_pullback_morphism K w' hc, natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K w w') hp,
            (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') hy :), (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') hτ :)⟩
  exact s

end derivation_frame_existence.primcodable_structure
