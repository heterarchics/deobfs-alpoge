import Proofs.equiv_polynomial_axioms
import Proofs.fiberwise_measurability

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.measurability_and_transfer
namespace measurability_and_witness_data

def witness_condition_measurability_and_witness_data {ι : Type} [Fintype ι] {p k q c m : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (f : Fin p → Fin k) (ξ : Fin k → ℂ)
    (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  primcodable_structure.independent_pair_structure E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, scaled_val_at_bound e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ scaled_val_at_bound e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ scaled_val_at_bound e y (z l) ∧ primcodable_structure.local_solution_data_group_action_analytic_solution e ξ (z l) (v l) ∧ ∀ h a, scaled_val_at_bound e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    auxiliary_structure_for_height_bound e (fun _ : Unit => (0 : ℂ)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      inv_or_one (u.1.elim 1 τ * rel_prod_x π (t h ∘ u.2))) (fun _ _ => 0) ∧
    auxiliary_structure_for_height_bound e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => inv_or_one (u.1.elim 1 τ * rel_prod_x π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => cond_one_or_id (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

structure graded_data_structure (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {ι : Γ.α → Type} [∀ a, has_injective_code (ι a)] (E b k q c m : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : adic_completion_fundamentals Γ ι
  E : prime_ideal_with_homogeneous_conditions Γ E
  b : prime_ideal_with_homogeneous_conditions Γ b
  k : prime_ideal_with_homogeneous_conditions Γ k
  q : prime_ideal_with_homogeneous_conditions Γ q
  c : prime_ideal_with_homogeneous_conditions Γ c
  m : prime_ideal_with_homogeneous_conditions Γ m
  p : prime_ideal_with_homogeneous_conditions Γ p
  y : vec_2 Γ y
  τ : vec_2 Γ τ

variable (K : full_closure_structure) (M : uniform_bound_properties) (V : valuation_closure_property) (R : polynomial_evaluation_closure) (C : indexed_family_closure) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, has_injective_code (ι a)] {E b k q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {g : Γ.α → ℂ}

include K
theorem graded_data_structure.power_basis_from_adjoin (h : graded_data_structure Γ E b k q c m y τ) (w : homogeneous_injective_system Γ Δ σ) : graded_data_structure Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => k (σ e))
    (fun e => q (σ e)) (fun e => c (σ e)) (fun e => m (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨indexed_family_pullback_along_sigma K w h.t, natural_transform_pullback_morphism K w h.E, natural_transform_pullback_morphism K w h.b, natural_transform_pullback_morphism K w h.k, natural_transform_pullback_morphism K w h.q, natural_transform_pullback_morphism K w h.c, natural_transform_pullback_morphism K w h.m, natural_transform_pullback_morphism K w h.p, (analytic_shift_preservation K w h.y :), (analytic_shift_preservation K w h.τ :)⟩

theorem one_le_I1 (hp : prime_ideal_with_homogeneous_conditions Γ p) (hτ : vec_2 Γ τ) (hg : bounded_degree_condition_witness_weighted_valuation Γ g) : bounded_degree_condition_witness_weighted_valuation Γ fun a => cond_one_or_id (τ a) (g a) :=
  vanishing_property_congruence (ite_measurable K (P := fun a => τ a = 0) (fun _ => Classical.propDecidable _) (mem_zero_locus_iff K (filtered_measure K hp) hτ) (analytic_one K Γ) hg) fun a => by
    unfold cond_one_or_id
    split_ifs <;> rfl

include M
theorem choice_I2_lower_bound (hg : bounded_degree_condition_witness_weighted_valuation Γ g) : bounded_degree_condition_witness_weighted_valuation Γ fun a => inv_or_one (g a) :=
  ite_measurable K (P := fun a => g a = 0) (fun _ => Classical.propDecidable _) (eq K hg (constant_bound_in_T K Γ)) (analytic_one K Γ) (M.2.1 Γ g g hg hg).1

theorem teichm_ller_lift {z : ∀ a, Fin (q a) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : prime_ideal_with_homogeneous_conditions Γ p) (hq : prime_ideal_with_homogeneous_conditions Γ q) (hz : vec_2 Γ z)
    (ht : vec_2 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) : vec_2 Γ fun a (l : Fin (q a) ⊕ Fin (q a)) =>
      cond_one_or_id (t a (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹) := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, vec_2 Γ x → vec_2 Γ fun a l => cond_one_or_id (t a l) (x a l) := fun hx => measurable_dependent_composition_criterion K fun _ σ w l hl =>
    one_le_I1 K (τ := fun e => t (σ e) (l e)) (natural_transform_pullback_morphism K w hp) (measurable_partial_application K (analytic_shift_preservation K w ht :) hl :) (analytic_apply_shift K w hx hl :)
  have s2 : vec_2 Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  exact vanishing_property_congruence (measurability_and_transfer.tuple_l_a_P_Q_R K (filtered_measure K hq) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl)

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem isomorphic_extension_criterion (h : graded_data_structure Γ E b k q c m y τ) (hg : bounded_degree_condition_witness_weighted_valuation Γ g) : formula_in_context Γ fun a => scaled_val_at_bound (b a) (y a) (g a) := (V Γ ι h.t b y g h.b h.y hg).2.1

variable {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
  {t : ∀ a, Fin (c a) → Fin (q a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}

omit M in
include V in
theorem vanishing_of_t_entries {l : ∀ a, Fin (q a)} (h : graded_data_structure Γ E b k q c m y τ)
    (ht : vec_2 Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hl : flatness_data Γ l) :
    formula_in_context Γ fun a => ∀ j i, scaled_val_at_bound (b a) (y a) (t a j (l a) i) :=
  forall_measurable K (filtered_measure K h.c) (Φ := fun a j => ∀ i, scaled_val_at_bound (b a) (y a) (t a j (l a) i)) fun _ σ w j hj =>
    forall_measurable K (filtered_measure K (natural_transform_pullback_morphism K w h.p)) (Φ := fun e i => scaled_val_at_bound (b (σ e)) (y (σ e)) (t (σ e) (j e) (l (σ e)) i)) fun _ _ w' _ hi =>
      (isomorphic_extension_criterion V (h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w')) (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K w w') ht (vec_val_pair K (value_function_pullback_along_sigma K w' hj :) (vec_val_pair K (value_function_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K w w') hl :) hi)) :) :)

include V R C
theorem full_witness_property (h : graded_data_structure Γ E b k q c m y τ) (hf : flatness_data Γ f) (hξ : vec_2 Γ ξ) (hz : vec_2 Γ z)
    (ratio_le_sum_cross : vec_2 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2)
    (ht : vec_2 Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : vec_2 Γ π) :
    formula_in_context Γ fun a => witness_condition_measurability_and_witness_data (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (t a) (π a) := by
  have yp := filtered_measure K h.p
  have finite_product := filtered_measure K h.q
  have linearized_direction_value := morphism_to_option_family K yp h.m
  have h_eventual_log_bound := fin_suffix K (measurable_option_wrap K yp) (morphism_to_option_family K finite_product h.m)
  have s1 := (R Γ (fun a => Fin (k a)) (filtered_measure K h.k) E ξ h.E hξ).1
  have hypotheses_implication_chain := forall_measurable K linearized_direction_value (Φ := fun a I => scaled_val_at_bound (b a) (y a) (π a I)) fun _ _ w _ hi => (isomorphic_extension_criterion V (h.power_basis_from_adjoin K w) (analytic_apply_shift K w hπ hi :) :)
  have e6_weight_finset := forall_measurable K (filtered_measure K h.k) (Φ := fun a i => ξ a i ≠ 0 ∧ scaled_val_at_bound (b a) (y a) (ξ a i)) fun _ _ w _ hi =>
    and_of_pred K (term_nat_zero K (analytic_apply_shift K w hξ hi :) :) (isomorphic_extension_criterion V (h.power_basis_from_adjoin K w) (analytic_apply_shift K w hξ hi :) :)
  have e7_weight_finset := forall_measurable K finite_product (Φ := fun a l => z a l ≠ 0 ∧ scaled_val_at_bound (b a) (y a) (z a l) ∧ primcodable_structure.local_solution_data_group_action_analytic_solution (b a) (ξ a) (z a l) (v a l) ∧
      ∀ j i, scaled_val_at_bound (b a) (y a) (t a j l i)) fun Δ σ w l hl => by
    have x := analytic_apply_shift K w hz hl
    have C0prime_lower_bound : vec_2 Δ fun e => v (σ e) (l e) := (measurable_partial_application K (analytic_shift_preservation K w ratio_le_sum_cross :) hl :)
    exact and_of_pred K (term_nat_zero K x) (and_of_pred K (isomorphic_extension_criterion V (h.power_basis_from_adjoin K w) x) (and_of_pred K
      ((R Δ (fun e => Fin (k (σ e))) (filtered_measure K (natural_transform_pullback_morphism K w h.k)) _ _ (natural_transform_pullback_morphism K w h.b) (analytic_shift_preservation K w hξ :)).2 _ _ x C0prime_lower_bound)
      (vanishing_of_t_entries K V (t := fun e => t (σ e)) (h.power_basis_from_adjoin K w) (analytic_shift_preservation K w ht :) hl)))
  have h_combined_bound := forall_measurable K (filtered_measure K h.c) (Φ := fun a j => ∀ i l, ∑ r, t a j r i * (v a r l / z a r) = if l = f a i then 1 else 0)
    fun _ σ w j hj => inverse_matrix_identity_measurability_and_witness_data K M (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (natural_transform_pullback_morphism K w h.p) (natural_transform_pullback_morphism K w h.k) (natural_transform_pullback_morphism K w h.q)
      (value_function_pullback_along_sigma K w hf :) (analytic_shift_preservation K w hz :) (analytic_shift_preservation K w ratio_le_sum_cross :) (measurable_partial_application K (analytic_shift_preservation K w ht :) hj :)
  have a : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), flatness_data Δ j →
      vec_2 Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (q (σ e)))) =>
        inv_or_one (u.1.elim 1 (τ (σ e)) * rel_prod_x (π (σ e)) (t (σ e) (j e) ∘ u.2)) := fun _ σ w j hj =>
    choice_I2_lower_bound K M (main_result_6_2 K (t := fun e => t (σ e) (j e)) (natural_transform_pullback_morphism K w h.m) (natural_transform_pullback_morphism K w h.p) (analytic_shift_preservation K w h.τ :) (analytic_shift_preservation K w hπ :) (measurable_partial_application K (analytic_shift_preservation K w ht :) hj :))
  have h_shift_result := C Γ (fun _ => Unit) (unit_is_type_valued K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (q a))) b c (fun _ _ => 0)
    (fun a j u => inv_or_one (u.1.elim 1 (τ a) * rel_prod_x (π a) (t a j ∘ u.2))) (fun _ _ _ => 0) h_eventual_log_bound h.b h.c (constant_bound_in_T K _)
    (measurable_dependent_composition_criterion K fun Δ σ w _ hr => (approx_of_leq_R K (a Δ σ w _ (measurable_pair_projections K hr).1) (measurable_pair_projections K hr).2 :)) (constant_bound_in_T K _)
  have h_construction := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (q a))) ⊕ (Fin (q a) ⊕ Fin (q a))) b c y
    (fun a j => Sum.elim (fun u => inv_or_one (u.1.elim 1 (τ a) * rel_prod_x (π a) (t a j ∘ u.2)))
      fun l => cond_one_or_id (t a j (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹)) (fun _ _ _ => 0) (sup_over_finset K h_eventual_log_bound (sup_over_finset K finite_product finite_product)) h.b h.c h.y
    (measurable_dependent_composition_criterion K fun Δ σ w r hr => by
      have j := (measurable_pair_projections K hr).1
      have s := approx_of_leq_R K (measurability_and_transfer.tuple_l_a_P_Q_R K (indexed_family_pullback_along_sigma K w h_eventual_log_bound :) (a Δ σ w _ j) (teichm_ller_lift K M (t := fun e => t (σ e) (r e).1) (natural_transform_pullback_morphism K w h.p) (natural_transform_pullback_morphism K w h.q)
        (analytic_shift_preservation K w hz :) (measurable_partial_application K (analytic_shift_preservation K w ht :) j :))) (measurable_pair_projections K hr).2
      exact s) (constant_bound_in_T K _)
  have s := and_of_pred K s1 (and_of_pred K (inj K h.p hf) (and_of_pred K (measurable_pointwise_eq K yp h.τ (swap_sum_components K hf hξ)) (and_of_pred K (analytic_not K (mem_zero_locus_iff K linearized_direction_value hπ))
    (and_of_pred K hypotheses_implication_chain (and_of_pred K e6_weight_finset (and_of_pred K e7_weight_finset (and_of_pred K h_combined_bound (and_of_pred K h_shift_result h_construction))))))))
  exact s

theorem existence_of_t_and_pi (h : graded_data_structure Γ E b k q c m y τ) (hf : flatness_data Γ f) (hξ : vec_2 Γ ξ) (hz : vec_2 Γ z)
    (ratio_le_sum_cross : vec_2 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) :
    formula_in_context Γ fun a => ∃ (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ),
      witness_condition_measurability_and_witness_data (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) t π := by
  have s := a2_2 K (fin_suffix K (filtered_measure K h.c) (fin_suffix K (filtered_measure K h.q) (filtered_measure K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      witness_condition_measurability_and_witness_data (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    a2_2 K (indexed_family_pullback_along_sigma K w (morphism_to_option_family K (filtered_measure K h.p) h.m) :) (Φ := fun e π => witness_condition_measurability_and_witness_data (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z (σ e)) (v (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        full_witness_property K M V R C (v := fun e => v (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w'))
          (value_function_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K w w') hf :) (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') hξ :) (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') hz :) (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') ratio_le_sum_cross :) (analytic_shift_preservation K w' hT :) hπ
  exact pred_iff_subst s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem existence_of_z_v_t_pi (h : graded_data_structure Γ E b k q c m y τ) (hf : flatness_data Γ f) (hξ : vec_2 Γ ξ) :
    formula_in_context Γ fun a => ∃ (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), witness_condition_measurability_and_witness_data (E a) (b a) (y a) (τ a) (f a) (ξ a) z v t π := by
  have s := a2_2 K (filtered_measure K h.q) (Φ := fun a z => ∃ (U : Fin (q a) × Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), witness_condition_measurability_and_witness_data (E a) (b a) (y a) (τ a) (f a) (ξ a) z (fun l i => U (l, i)) t π) fun _ σ w z hz =>
    a2_2 K (indexed_family_pullback_along_sigma K w (fin_suffix K (filtered_measure K h.q) (filtered_measure K h.k)) :) (Φ := fun e U => ∃ (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), witness_condition_measurability_and_witness_data (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z e) (fun l i => U (l, i)) t π)
      fun _ _ w' U hU => existence_of_t_and_pi K M V R C (v := fun e l i => U e (l, i)) (h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w')) (value_function_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K w w') hf :)
        (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K w w') hξ :) (analytic_shift_preservation K w' hz :) hU
  exact pred_iff_subst s fun a => ⟨fun ⟨z, v, r⟩ => ⟨z, fun u => v u.1 u.2, r⟩, fun ⟨z, _, r⟩ => ⟨z, _, r⟩⟩

omit K M V R C in
def bounded_poly_property {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (k q c m : ℕ) : Prop := ∃ (f : Fin p → Fin k)
  (ξ : Fin k → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ),
    witness_condition_measurability_and_witness_data E e y τ f ξ z v t π

theorem pointwise_has_witness (h : graded_data_structure Γ E b k q c m y τ) : formula_in_context Γ fun a => bounded_poly_property (E a) (b a) (y a) (τ a) (k a) (q a) (c a) (m a) :=
  exists_measurable K (morphism_to_option_family K (filtered_measure K h.k) h.p) (Φ := fun a f => ∃ (ξ : Fin (k a) → ℂ) (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ)
      (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), witness_condition_measurability_and_witness_data (E a) (b a) (y a) (τ a) f ξ z v t π)
    fun _ σ w f hf => a2_2 K (filtered_measure K (natural_transform_pullback_morphism K w h.k)) (Φ := fun e ξ => ∃ (z : Fin (q (σ e)) → ℂ) (v : Fin (q (σ e)) → Fin (k (σ e)) → ℂ)
      (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ) (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ),
        witness_condition_measurability_and_witness_data (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f e) ξ z v t π) fun _ _ w' _ hξ => existence_of_z_v_t_pi K M V R C (h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w')) (value_function_pullback_along_sigma K w' hf :) hξ

theorem bounded_solvability (h : graded_data_structure Γ E b k q b b y τ) : formula_in_context Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, bounded_poly_property (E a) (b a) (y a) (τ a) (k a) (q a) c m :=
  bounded_nat_quantifier_transfer K h.b (Φ := fun a c => ∃ m ≤ b a, bounded_poly_property (E a) (b a) (y a) (τ a) (k a) (q a) c m) fun _ σ w c hc =>
    bounded_nat_quantifier_transfer K (natural_transform_pullback_morphism K w h.b) (Φ := fun e m => bounded_poly_property (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k (σ e)) (q (σ e)) (c e) m) fun _ _ w' _ hm =>
      have h' := h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w')
      pointwise_has_witness K M V R C ⟨h'.t, h'.E, h'.b, h'.k, h'.q, natural_transform_pullback_morphism K w' hc, hm, h'.p, h'.y, h'.τ⟩
end measurability_and_witness_data

theorem main_implication_main_implication_chain_5_2 : analytic_data → pointwise_local_condition := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.tofull_closure_structure
  have h : measurability_and_witness_data.graded_data_structure Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := bounded_nat_quantifier_transfer K hb (Φ := fun a k => ∃ q ≤ b a, ∃ c ≤ b a, ∃ m ≤ b a, measurability_and_witness_data.bounded_poly_property (E a) (b a) (y a) (τ a) k q c m) fun _ σ w k hk =>
    bounded_nat_quantifier_transfer K (natural_transform_pullback_morphism K w hb) (Φ := fun e q => ∃ c ≤ b (σ e), ∃ m ≤ b (σ e), measurability_and_witness_data.bounded_poly_property (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k e) q c m) fun _ _ w' _ hq =>
      have h' := h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w')
      measurability_and_witness_data.bounded_solvability K o.more o.val_closure_prop o.poly_eval_closure o.indexed_closure ⟨h'.t, h'.E, h'.b, natural_transform_pullback_morphism K w' hk, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end ideal_saturation_main_theorems.E
