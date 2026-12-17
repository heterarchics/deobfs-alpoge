import Proofs.measurable_closure_axioms
import Proofs.measurable_composition_laws
import Proofs.iterated_directional_derivative

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E.measurability_and_witness_data
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.measurability_and_transfer

variable (K : full_closure_structure) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {ι : Γ.α → Type} [∀ a, has_injective_code (ι a)] {m p k q c : Γ.α → ℕ} {F G : Γ.α → ℂ}
include K

theorem ite_measurable {P : Γ.α → Prop} (d : DecidablePred P) (h : formula_in_context Γ P) (hF : bounded_degree_condition_witness_weighted_valuation Γ F) (hG : bounded_degree_condition_witness_weighted_valuation Γ G) :
    bounded_degree_condition_witness_weighted_valuation Γ fun a => @ite _ (P a) (d a) (F a) (G a) := (K.morphism_encodability_closure.1 Γ F G hF hG).2.2.2.2.2 P h

section
variable [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι)
include t
theorem exists_measurable {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, ι (σ b), flatness_data Δ i → formula_in_context Δ fun b => Φ (σ b) (i b)) :
    formula_in_context Γ fun a => ∃ i, Φ a i :=
  measurable_sigma_exists_fiber K t (P := fun z => Φ z.1 z.2) (h _ _ (left_projection_relation K Γ ι) _ (snd_on_left_injection K Γ ι))
theorem sum_measurable {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, ι (σ b), flatness_data Δ i → bounded_degree_condition_witness_weighted_valuation Δ fun b => x (σ b) (i b)) :
    bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ i, x a i := (K.morphism_encodability_closure.2.2.2 Γ ι t x (measurable_dependent_composition_criterion K h)).1
theorem prod_measurable {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, ι (σ b), flatness_data Δ i → bounded_degree_condition_witness_weighted_valuation Δ fun b => x (σ b) (i b)) :
    bounded_degree_condition_witness_weighted_valuation Γ fun a => ∏ i, x a i := (K.morphism_encodability_closure.2.2.2 Γ ι t x (measurable_dependent_composition_criterion K h)).2.1
theorem mem_zero_locus_iff {x : ∀ a, ι a → ℂ} (h : vec_2 Γ x) : formula_in_context Γ fun a => x a = 0 := measurable_pointwise_eq K t (y := fun _ _ => 0) h (constant_bound_in_T K _)
end

theorem permanent_measurable {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {w : ∀ a, Fin (m a) → Fin (p a) → ℂ} (hm : prime_ideal_with_homogeneous_conditions Γ m) (hp : prime_ideal_with_homogeneous_conditions Γ p) (hπ : vec_2 Γ π)
    (hw : vec_2 Γ fun a (r : Fin (m a) × Fin (p a)) => w a r.1 r.2) : bounded_degree_condition_witness_weighted_valuation Γ fun a => rel_prod_x (π a) (w a) :=
  sum_measurable K (morphism_to_option_family K (filtered_measure K hp) hm) (x := fun a I => π a I * ∏ i, w a i (I i)) fun _ σ s I hI =>
    sigma_fst_U K (analytic_apply_shift K s hπ hI :) (prod_measurable K (filtered_measure K (natural_transform_pullback_morphism K s hm)) (x := fun e i => w (σ e) i (I e i)) fun _ _ s' _ hi =>
      (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K s s') hw (vec_val_pair K hi (measurable_apply_x K (value_function_pullback_along_sigma K s' hI :) hi)) :))

theorem inj {f : ∀ a, Fin (p a) → Fin (k a)} (hp : prime_ideal_with_homogeneous_conditions Γ p) (hf : flatness_data Γ f) : formula_in_context Γ fun a => (f a).Injective :=
  forall_measurable K (filtered_measure K hp) (Φ := fun a i => ∀ j, f a i = f a j → i = j) fun _ σ s i hi =>
    forall_measurable K (filtered_measure K (natural_transform_pullback_morphism K s hp)) (Φ := fun e j => f (σ e) (i e) = f (σ e) j → i e = j) fun _ _ s' _ hj =>
      implies_of_pred K (vec_val_eq_is_prop K (measurable_apply_x K (value_function_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K s s') hf :) (value_function_pullback_along_sigma K s' hi :)) (measurable_apply_x K (value_function_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K s s') hf :) hj)) (vec_val_eq_is_prop K (value_function_pullback_along_sigma K s' hi :) hj)

theorem swap_sum_components {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} (hf : flatness_data Γ f) (hξ : vec_2 Γ ξ) : vec_2 Γ fun a => ξ a ∘ f a :=
  measurable_dependent_composition_criterion K fun _ _ s _ hi => (analytic_apply_shift K s hξ (measurable_apply_x K (value_function_pullback_along_sigma K s hf :) hi) :)

theorem main_result_6_2 {τ : ∀ a, Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hm : prime_ideal_with_homogeneous_conditions Γ m)
    (hp : prime_ideal_with_homogeneous_conditions Γ p) (hτ : vec_2 Γ τ) (hπ : vec_2 Γ π) (ht : vec_2 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    vec_2 Γ fun a (u : Option (Fin (p a)) × (Fin (m a) → Fin (q a))) => u.1.elim 1 (τ a) * rel_prod_x (π a) (t a ∘ u.2) :=
  measurable_dependent_composition_criterion K fun _ σ s u hu => sigma_fst_U K (analytic_apply_shift K s (option_elim_one_base K (filtered_measure K hp) hτ) (measurable_pair_projections K hu).1 :)
    (permanent_measurable K (w := fun e => t (σ e) ∘ (u e).2) (natural_transform_pullback_morphism K s hm) (natural_transform_pullback_morphism K s hp) (analytic_shift_preservation K s hπ :) (measurable_dependent_composition_criterion K fun _ _ s' _ hr =>
      (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K s s') ht (vec_val_pair K (measurable_apply_x K (value_function_pullback_along_sigma K s' (measurable_pair_projections K hu).2 :) (measurable_pair_projections K hr).1) (measurable_pair_projections K hr).2) :)))

theorem inverse_matrix_identity_measurability_and_witness_data (M : uniform_bound_properties) {f : ∀ a, Fin (p a) → Fin (k a)} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
    {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : prime_ideal_with_homogeneous_conditions Γ p) (hk : prime_ideal_with_homogeneous_conditions Γ k) (hq : prime_ideal_with_homogeneous_conditions Γ q) (hf : flatness_data Γ f) (hz : vec_2 Γ z)
    (ratio_le_sum_cross : vec_2 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) (ht : vec_2 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    formula_in_context Γ fun a => ∀ j i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0 :=
  forall_measurable K (filtered_measure K hp) (Φ := fun a j => ∀ i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0) fun _ σ s j hj =>
    forall_measurable K (filtered_measure K (natural_transform_pullback_morphism K s hk)) (Φ := fun e i => ∑ l, t (σ e) l (j e) * (v (σ e) l i / z (σ e) l) = if i = f (σ e) (j e) then 1 else 0)
      fun _ ρ s' i hi => by
        have s₂ := morphism_composition_predicate_morphism_family_closure K s s'
        have a := sum_measurable K (filtered_measure K (natural_transform_pullback_morphism K s₂ hq)) (x := fun e l => t (σ (ρ e)) l (j (ρ e)) * (v (σ (ρ e)) l (i e) / z (σ (ρ e)) l))
          fun _ _ s₃ _ hl => sigma_fst_U K (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K s₂ s₃) ht (vec_val_pair K hl (value_function_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K s' s₃) hj :)) :)
            (M.2.1 _ _ _ (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K s₂ s₃) ratio_le_sum_cross (vec_val_pair K hl (value_function_pullback_along_sigma K s₃ hi :)) :) (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K s₂ s₃) hz hl :)).2
        exact eq K a (ite_measurable K _ (vec_val_eq_is_prop K hi (measurable_apply_x K (value_function_pullback_along_sigma K s₂ hf :) (value_function_pullback_along_sigma K s' hj :))) (analytic_one K _) (constant_bound_in_T K _))

end ideal_saturation_main_theorems.E.measurability_and_witness_data
