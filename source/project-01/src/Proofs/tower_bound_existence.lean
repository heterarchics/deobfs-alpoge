import Proofs.gauge_data_framework
import Proofs.witness_data_regularity

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.C
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.measurability_and_transfer ideal_saturation_main_theorems.E ideal_saturation_main_theorems.E.measurability_and_witness_data
namespace zmod_two

def bounded_by_m {ι : Type} [Fintype ι] {p q c m : ℕ} (E k : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ) (Ξ : Fin c → Fin p × Fin q → ℂ)
    (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  primcodable_structure.independent_pair_structure E τ ∧ π ≠ 0 ∧ (∀ I, scaled_val_at_bound k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ scaled_val_at_bound k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ scaled_val_at_bound k y (z l) ∧ primcodable_structure.local_solution_data_group_action_analytic_solution k τ (z l) (v l)) ∧ (∀ h, (∀ u, scaled_val_at_bound k y (Ξ h u)) ∧ ∀ a b, scaled_val_at_bound k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ is_quasi_polarizable_by k y τ π z Ξ t

variable (K : full_closure_structure) (M : uniform_bound_properties) (V : valuation_closure_property) (R : polynomial_evaluation_closure) (C : indexed_family_closure) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {ι : Γ.α → Type}
  [∀ a, has_injective_code (ι a)] {E b q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (p a) → ℂ}

include K
theorem one_le_two_pow_nat {f g : Γ.α → ℂ} (hf : bounded_degree_condition_witness_weighted_valuation Γ f) (hg : bounded_degree_condition_witness_weighted_valuation Γ g) : bounded_degree_condition_witness_weighted_valuation Γ fun a => cond_one_or_id ![f a] (g a) :=
  vanishing_property_congruence (ite_measurable K (P := fun a => f a = 0) (fun _ => Classical.propDecidable _) (eq K hf (constant_bound_in_T K Γ)) (analytic_one K Γ) hg) fun a => by
    by_cases e : f a = 0 <;> simp [cond_one_or_id, e]

include M
theorem unit_is_type_fn {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} (hp : prime_ideal_with_homogeneous_conditions Γ p) (hq : prime_ideal_with_homogeneous_conditions Γ q) (hz : vec_2 Γ z) (h_stabilizer_3 : vec_2 Γ Ξ) :
    (vec_2 Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => cond_one_or_id ![Ξ a (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹)) ∧
      vec_2 Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => (Ξ a (u.elim id id))⁻¹ := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, vec_2 Γ x → vec_2 Γ fun a (u : Fin (p a) × Fin (q a)) => cond_one_or_id ![Ξ a u] (x a u.2) := fun hx => measurable_dependent_composition_criterion K fun _ _ w _ hu =>
    one_le_two_pow_nat K (analytic_apply_shift K w h_stabilizer_3 hu :) (analytic_apply_shift K w hx (measurable_pair_projections K hu).2 :)
  have s2 : vec_2 Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  have main_theorem_chain_2_main_implication_chains : vec_2 Γ fun a u => (Ξ a u)⁻¹ := (M.2.1 _ _ _ h_stabilizer_3 h_stabilizer_3).1
  exact ⟨vanishing_property_congruence (measurability_and_transfer.tuple_l_a_P_Q_R K (fin_suffix K (filtered_measure K hp) (filtered_measure K hq)) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl),
    vanishing_property_congruence (measurability_and_transfer.tuple_l_a_P_Q_R K (fin_suffix K (filtered_measure K hp) (filtered_measure K hq)) main_theorem_chain_2_main_implication_chains main_theorem_chain_2_main_implication_chains) (by rintro ⟨a, l | l⟩ <;> rfl)⟩

variable [∀ a, Fintype (ι a)]
include V
theorem row {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : graded_data_structure Γ E b b q c m y τ) (hz : vec_2 Γ z)
    (ratio_le_sum_cross : vec_2 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2) (h_stabilizer_3 : vec_2 Γ Ξ) (ht : vec_2 Γ fun a (r : Fin (p a) × Fin (p a)) => t a r.1 r.2) :
    formula_in_context Γ fun a => (∀ u, scaled_val_at_bound (b a) (y a) (Ξ a u)) ∧ ∀ i k, scaled_val_at_bound (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0 :=
  and_of_pred K (forall_measurable K (fin_suffix K (filtered_measure K h.p) (filtered_measure K h.q)) (Φ := fun a u => scaled_val_at_bound (b a) (y a) (Ξ a u)) fun _ _ w _ hi => (isomorphic_extension_criterion V (h.power_basis_from_adjoin K w) (analytic_apply_shift K w h_stabilizer_3 hi :) :))
    (forall_measurable K (filtered_measure K h.p) (Φ := fun a i => ∀ k, scaled_val_at_bound (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0) fun _ σ s i hi =>
      forall_measurable K (filtered_measure K (natural_transform_pullback_morphism K s h.p)) (Φ := fun e k => scaled_val_at_bound (b (σ e)) (y (σ e)) (t (σ e) (i e) k) ∧
          ∑ j, t (σ e) j (i e) * ∑ l, Ξ (σ e) (j, l) * (v (σ e) l k / z (σ e) l) = if k = i e then 1 else 0) fun _ ρ s' k hk => by
        have s₂ := morphism_composition_predicate_morphism_family_closure K s s'
        have a := sum_measurable K (filtered_measure K (natural_transform_pullback_morphism K s₂ h.p)) (x := fun e j => t (σ (ρ e)) j (i (ρ e)) * ∑ l, Ξ (σ (ρ e)) (j, l) * (v (σ (ρ e)) l (k e) / z (σ (ρ e)) l))
          fun _ θ s₃ j hj => sigma_fst_U K (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K s₂ s₃) ht (vec_val_pair K hj (value_function_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K s' s₃) hi :)) :)
            (sum_measurable K (filtered_measure K (natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K s₂ s₃) h.q)) (x := fun e l => Ξ (σ (ρ (θ e))) (j e, l) * (v (σ (ρ (θ e))) l (k (θ e)) / z (σ (ρ (θ e))) l)) fun _ _ s₄ _ hl =>
              sigma_fst_U K (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K (morphism_composition_predicate_morphism_family_closure K s₂ s₃) s₄) h_stabilizer_3 (vec_val_pair K (value_function_pullback_along_sigma K s₄ hj :) hl) :)
                (M.2.1 _ _ _ (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K (morphism_composition_predicate_morphism_family_closure K s₂ s₃) s₄) ratio_le_sum_cross (vec_val_pair K hl (value_function_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K s₃ s₄) hk :)) :) (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K (morphism_composition_predicate_morphism_family_closure K s₂ s₃) s₄) hz hl :)).2)
        exact and_of_pred K (isomorphic_extension_criterion V (h.power_basis_from_adjoin K s₂) (analytic_apply_shift K s₂ ht (vec_val_pair K (value_function_pullback_along_sigma K s' hi :) hk) :) :) (eq K a (ite_measurable K _ (vec_val_eq_is_prop K hk (value_function_pullback_along_sigma K s' hi :)) (analytic_one K _) (constant_bound_in_T K _))))

variable {Ξ : ∀ a, Fin (c a) → Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}
include R C
theorem mollified_bound (h : graded_data_structure Γ E b b q c m y τ) (hz : vec_2 Γ z) (ratio_le_sum_cross : vec_2 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (h_stabilizer_3 : vec_2 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2)
    (ht : vec_2 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : vec_2 Γ π) :
    formula_in_context Γ fun a => bounded_by_m (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (t a) (π a) := by
  have yp := filtered_measure K h.p
  have finite_product := fin_suffix K yp (filtered_measure K h.q)
  have linearized_direction_value := morphism_to_option_family K yp h.m
  have h_eventual_log_bound := fin_suffix K (measurable_option_wrap K yp) linearized_direction_value
  have point_y_coordinate := sup_over_finset K h_eventual_log_bound finite_product
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have hypotheses_implication_chain := forall_measurable K linearized_direction_value (Φ := fun a I => scaled_val_at_bound (b a) (y a) (π a I)) fun _ _ w _ hi => (isomorphic_extension_criterion V (h.power_basis_from_adjoin K w) (analytic_apply_shift K w hπ hi :) :)
  have e6_weight_finset := forall_measurable K yp (Φ := fun a i => τ a i ≠ 0 ∧ scaled_val_at_bound (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    and_of_pred K (term_nat_zero K (analytic_apply_shift K w h.τ hi :) :) (isomorphic_extension_criterion V (h.power_basis_from_adjoin K w) (analytic_apply_shift K w h.τ hi :) :)
  have e7_weight_finset := forall_measurable K (filtered_measure K h.q) (Φ := fun a l => z a l ≠ 0 ∧ scaled_val_at_bound (b a) (y a) (z a l) ∧ primcodable_structure.local_solution_data_group_action_analytic_solution (b a) (τ a) (z a l) (v a l)) fun Δ σ w l hl => by
    have x := analytic_apply_shift K w hz hl
    have C0prime_lower_bound : vec_2 Δ fun e => v (σ e) (l e) := (measurable_partial_application K (analytic_shift_preservation K w ratio_le_sum_cross :) hl :)
    exact and_of_pred K (term_nat_zero K x) (and_of_pred K (isomorphic_extension_criterion V (h.power_basis_from_adjoin K w) x) ((R Δ (fun e => Fin (p (σ e))) (filtered_measure K (natural_transform_pullback_morphism K w h.p)) _ _ (natural_transform_pullback_morphism K w h.b) (analytic_shift_preservation K w h.τ :)).2 _ _ x C0prime_lower_bound))
  have r : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), flatness_data Δ j → vec_2 Δ fun e => Ξ (σ e) (j e) := fun _ _ w _ hj => (measurable_partial_application K (analytic_shift_preservation K w h_stabilizer_3 :) hj :)
  have h_combined_bound := forall_measurable K (filtered_measure K h.c) (Φ := fun a j => (∀ u, scaled_val_at_bound (b a) (y a) (Ξ a j u)) ∧ ∀ i k, scaled_val_at_bound (b a) (y a) (t a j i k) ∧
      ∑ r, t a j r i * ∑ l, Ξ a j (r, l) * (v a l k / z a l) = if k = i then 1 else 0) fun Δ σ w j hj =>
    row K M V (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (h.power_basis_from_adjoin K w) (analytic_shift_preservation K w hz :) (analytic_shift_preservation K w ratio_le_sum_cross :) (r Δ σ w j hj) (measurable_partial_application K (analytic_shift_preservation K w ht :) hj :)
  have a : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), flatness_data Δ j →
      vec_2 Δ fun e => stab_sup_pi (τ (σ e)) (π (σ e)) (Ξ (σ e) (j e)) (t (σ e) (j e)) := fun Δ σ w j hj => by
    have a1 : vec_2 Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e)))) => inv_or_one (u.1.elim 1 (τ (σ e)) * rel_prod_x (π (σ e)) (t (σ e) (j e) ∘ u.2)) :=
      choice_I2_lower_bound K M (main_result_6_2 K (t := fun e => t (σ e) (j e)) (natural_transform_pullback_morphism K w h.m) (natural_transform_pullback_morphism K w h.p) (analytic_shift_preservation K w h.τ :) (analytic_shift_preservation K w hπ :) (measurable_partial_application K (analytic_shift_preservation K w ht :) hj :))
    have a2 : vec_2 Δ fun e u => inv_or_one (Ξ (σ e) (j e) u) := choice_I2_lower_bound K M (r Δ σ w j hj)
    have s := measurability_and_transfer.tuple_l_a_P_Q_R K (indexed_family_pullback_along_sigma K w h_eventual_log_bound :) a1 a2
    exact s
  have h_shift_result := C Γ (fun _ => Unit) (unit_is_type_valued K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) b c (fun _ _ => 0)
    (fun a j => stab_sup_pi (τ a) (π a) (Ξ a j) (t a j)) (fun _ _ _ => 0) point_y_coordinate h.b h.c (constant_bound_in_T K _)
    (measurable_dependent_composition_criterion K fun Δ σ w _ hr => (approx_of_leq_R K (a Δ σ w _ (measurable_pair_projections K hr).1) (measurable_pair_projections K hr).2 :)) (constant_bound_in_T K _)
  have h_construction := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) ⊕ (Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a))) b c y
    (fun a j => Sum.elim (stab_sup_pi (τ a) (π a) (Ξ a j) (t a j)) fun u => cond_one_or_id ![Ξ a j (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹))
    (fun a j => Sum.elim (fun _ => 0) fun u => (Ξ a j (u.elim id id))⁻¹) (sup_over_finset K point_y_coordinate (sup_over_finset K finite_product finite_product)) h.b h.c h.y
    (measurable_dependent_composition_criterion K fun Δ σ w _ hr => by
      have j := (measurable_pair_projections K hr).1
      have s := approx_of_leq_R K (measurability_and_transfer.tuple_l_a_P_Q_R K (indexed_family_pullback_along_sigma K w point_y_coordinate :) (a Δ σ w _ j) (unit_is_type_fn K M (natural_transform_pullback_morphism K w h.p) (natural_transform_pullback_morphism K w h.q) (analytic_shift_preservation K w hz :) (r Δ σ w _ j)).1) (measurable_pair_projections K hr).2
      exact s)
    (measurable_dependent_composition_criterion K fun Δ σ w _ hr => by
      have z0 : vec_2 Δ fun e (_ : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e))) ⊕ Fin (p (σ e)) × Fin (q (σ e))) => (0 : ℂ) := constant_bound_in_T K _
      have s := approx_of_leq_R K (measurability_and_transfer.tuple_l_a_P_Q_R K (indexed_family_pullback_along_sigma K w point_y_coordinate :) z0 (unit_is_type_fn K M (natural_transform_pullback_morphism K w h.p) (natural_transform_pullback_morphism K w h.q) (analytic_shift_preservation K w hz :) (r Δ σ w _ (measurable_pair_projections K hr).1)).2) (measurable_pair_projections K hr).2
      exact s)
  have s := and_of_pred K s1 (and_of_pred K (analytic_not K (mem_zero_locus_iff K linearized_direction_value hπ)) (and_of_pred K hypotheses_implication_chain (and_of_pred K e6_weight_finset (and_of_pred K e7_weight_finset (and_of_pred K h_combined_bound (and_of_pred K h_shift_result h_construction))))))
  exact s

theorem existence_of_t_and_pi (h : graded_data_structure Γ E b b q c m y τ) (hz : vec_2 Γ z) (ratio_le_sum_cross : vec_2 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (h_stabilizer_3 : vec_2 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2) :
    formula_in_context Γ fun a => ∃ (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), bounded_by_m (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) t π := by
  have s := a2_2 K (fin_suffix K (filtered_measure K h.c) (fin_suffix K (filtered_measure K h.p) (filtered_measure K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      bounded_by_m (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    a2_2 K (indexed_family_pullback_along_sigma K w (morphism_to_option_family K (filtered_measure K h.p) h.m) :) (Φ := fun e π => bounded_by_m (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (v (σ e)) (Ξ (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        mollified_bound K M V R C (v := fun e => v (σ (ρ e))) (Ξ := fun e => Ξ (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w'))
          (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') hz :) (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') ratio_le_sum_cross :) (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') h_stabilizer_3 :) (analytic_shift_preservation K w' hT :) hπ
  exact pred_iff_subst s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem existence_of_z_v_t_pi (h : graded_data_structure Γ E b b q c m y τ) (hz : vec_2 Γ z) :
    formula_in_context Γ fun a => ∃ (v : Fin (q a) → Fin (p a) → ℂ) (Ξ : Fin (c a) → Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), bounded_by_m (E a) (b a) (y a) (τ a) (z a) v Ξ t π := by
  have s := a2_2 K (fin_suffix K (filtered_measure K h.q) (filtered_measure K h.p)) (Φ := fun a U => ∃ (W : Fin (c a) × Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), bounded_by_m (E a) (b a) (y a) (τ a) (z a) (fun l i => U (l, i)) (fun j u => W (j, u)) t π) fun _ σ w U hU =>
    a2_2 K (indexed_family_pullback_along_sigma K w (fin_suffix K (filtered_measure K h.c) (fin_suffix K (filtered_measure K h.p) (filtered_measure K h.q))) :) (Φ := fun e W => ∃ (t : Fin (c (σ e)) → Fin (p (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), bounded_by_m (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (fun l i => U e (l, i)) (fun j u => W (j, u)) t π)
      fun _ ρ w' W hW => existence_of_t_and_pi K M V R C (v := fun e l i => U (ρ e) (l, i)) (Ξ := fun e j u => W e (j, u)) (h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w')) (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') hz :) (analytic_shift_preservation K w' hU :) hW
  exact pred_iff_subst s fun a => ⟨fun ⟨v, Ξ, r⟩ => ⟨fun u => v u.1 u.2, fun u => Ξ u.1 u.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩

omit K M V R C in
def solvable_existence_prop {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (q c m : ℕ) : Prop := ∃ (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ)
  (Ξ : Fin c → Fin p × Fin q → ℂ) (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ), bounded_by_m E e y τ z v Ξ t π

theorem bounded_solvability (h : graded_data_structure Γ E b b q b b y τ) : formula_in_context Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, solvable_existence_prop (E a) (b a) (y a) (τ a) (q a) c m :=
  bounded_nat_quantifier_transfer K h.b (Φ := fun a c => ∃ m ≤ b a, solvable_existence_prop (E a) (b a) (y a) (τ a) (q a) c m) fun _ σ w c hc =>
    bounded_nat_quantifier_transfer K (natural_transform_pullback_morphism K w h.b) (Φ := fun e m => solvable_existence_prop (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (q (σ e)) (c e) m) fun _ ρ w' m hm =>
      a2_2 K (filtered_measure K (natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K w w') h.q)) (Φ := fun e z => ∃ (v : Fin (q (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (Ξ : Fin (c (ρ e)) → Fin (p (σ (ρ e))) × Fin (q (σ (ρ e))) → ℂ)
        (t : Fin (c (ρ e)) → Fin (p (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (π : (Fin (m e) → Fin (p (σ (ρ e)))) → ℂ),
          bounded_by_m (E (σ (ρ e))) (b (σ (ρ e))) (y (σ (ρ e))) (τ (σ (ρ e))) z v Ξ t π) fun _ _ w₃ _ hz =>
        have h' := h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K (morphism_composition_predicate_morphism_family_closure K w w') w₃)
        existence_of_z_v_t_pi K M V R C ⟨h'.t, h'.E, h'.b, h'.b, h'.q, natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K w' w₃) hc, natural_transform_pullback_morphism K w₃ hm, h'.p, h'.y, h'.τ⟩ hz
end zmod_two

theorem main_implication_effective_nullstellensatz_framework_3 : structure_extended_data → prop_frobenius_type := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.tofull_closure_structure
  have h : measurability_and_witness_data.graded_data_structure Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := bounded_nat_quantifier_transfer K hb (Φ := fun a q => ∃ c ≤ b a, ∃ m ≤ b a, zmod_two.solvable_existence_prop (E a) (b a) (y a) (τ a) q c m) fun _ _ w _ hq =>
    have h' := h.power_basis_from_adjoin K w
    zmod_two.bounded_solvability K o.more o.val_closure_prop o.poly_eval_closure o.indexed_closure ⟨h'.t, h'.E, h'.b, h'.b, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end ideal_saturation_main_theorems.C
