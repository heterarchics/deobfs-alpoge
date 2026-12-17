import Proofs.measurable_composition_laws

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E.compactness_and_coefficient_bounds
open MvPolynomial arithmetical_definability arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer

variable (K : full_closure_structure) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, has_injective_code (J a)] [∀ a, has_injective_code (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {e : Γ.α → ℕ} {x y : ∀ a, V a → ℂ} {S : ∀ a, Set (V a → ℂ)}
include K
theorem project_to_tail (m : homogeneous_injective_system Γ Δ σ) (h : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : flatness_data Δ j) : transcendence_period_bounds Δ fun b => G (σ b) (j b) :=
  (analytic_shift K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem section_map_base (h : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2) {j : ∀ a, J a} (hj : flatness_data Γ j) : transcendence_period_bounds Γ fun a => G a (j a) := (project_to_tail K (K.mor Γ J).1 h hj :)
theorem section_map_morphism_pullback (m : homogeneous_injective_system Γ Δ σ) (h : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2) : transcendence_period_bounds (Δ.index_reindexing_map fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (project_to_tail K (morphism_composition_predicate_morphism_family_closure K m (left_projection_relation K Δ fun b => J (σ b))) h (snd_on_left_injection K Δ fun b => J (σ b)) :)
theorem if_then_pick (h : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2) {ι : ∀ a, Fin (e a) → J a} (hι : flatness_data Γ ι) : transcendence_period_bounds (Γ.index_reindexing_map fun a => Fin (e a)) fun z => (G z.1 ∘ ι z.1) z.2 :=
  (project_to_tail K (left_projection_relation K Γ fun a => Fin (e a)) h (measurable_apply_x K (value_function_pullback_along_sigma K (left_projection_relation K Γ fun a => Fin (e a)) hι) (snd_on_left_injection K Γ fun a => Fin (e a))) :)
theorem section_inr_sum_embedding {v : ∀ a, V a} (h : flatness_data Γ v) : flatness_data Γ fun a => (.inr (v a) : J a ⊕ V a) := ((K.bprime_vanishes_on_shifted_rep Γ V J fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem unit_family_is_valid (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : valuation_compatible_data Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := pred_iff_subst (eq K (constant_bound_in_T K _) (constant_bound_in_T K _)) fun _ => ⟨fun _ => rfl, fun _ => trivial⟩
theorem shift_by_neg_mean (he : prime_ideal_with_homogeneous_conditions Γ e) (hx : vec_2 Γ x) : transcendence_period_bounds (Γ.index_reindexing_map fun a => Fin (e a) → V a) fun z => ∏ i, (X (z.2 i) - C (x z.1 (z.2 i)) : MvPolynomial (V z.1) ℂ) := by
  have m := left_projection_relation K Γ fun a => Fin (e a) → V a
  refine ⟨⟨_, natural_transform_pullback_morphism K m he, fun z => (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
    (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le ((totalDegree_C _).trans_le zero_le_one))).trans (by simp))⟩, ?_⟩
  have m1 := index_map_apply K (Γ.index_reindexing_map fun a => Fin (e a) → V a) fun z => V z.1
  have rho_inv_mul_eq_one := left_projection_relation K ((Γ.index_reindexing_map fun a => Fin (e a) → V a).element_family_pullback_morphism fun z => V z.1) fun z => Fin (e z.1.1)
  have d := measurable_apply_x K (value_function_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m1 rho_inv_mul_eq_one) (snd_on_left_injection K Γ fun a => Fin (e a) → V a)) (snd_on_left_injection K ((Γ.index_reindexing_map fun a => Fin (e a) → V a).element_family_pullback_morphism fun z => V z.1) fun z => Fin (e z.1.1))
  have s := coeff_map_sum K (analytic_apply_shift K rho_inv_mul_eq_one (val_zero_is_zero_valuation_transfer_and_valuation_properties K (Γ.index_reindexing_map fun a => Fin (e a) → V a) fun z => V z.1) d) (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K (morphism_composition_predicate_morphism_family_closure K m m1) rho_inv_mul_eq_one) hx d)
  exact vanishing_property_congruence (probability_x K (filtered_measure K (natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K m m1) he)) s) fun z => by simp
variable [∀ a, Fintype (V a)] (t : adic_completion_fundamentals Γ V)
include t
theorem exists_measurable {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, V (σ b), flatness_data Δ i → formula_in_context Δ fun b => Φ (σ b) (i b)) : formula_in_context Γ fun a => ∃ i, Φ a i :=
  (measurable_sigma_exists_fiber K t (h _ _ (left_projection_relation K Γ V) _ (snd_on_left_injection K Γ V)) :)
theorem bounded_finite_sum (hx : vec_2 Γ x) (hy : vec_2 Γ y) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ i, x a i * y a i := (sum_is_type_fn K t (sigma_fst_U K hx hy) :)
theorem validity_of_universal_property (s : valuation_compatible_data Γ S) {Φ : ∀ a, (V a → ℂ) → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, vec_2 Δ x → formula_in_context Δ fun b => Φ (σ b) (x b)) :
    formula_in_context Γ fun a => ∀ x ∈ S a, Φ a x :=
  to_algebra_object K t fun Δ σ m x hx => implies_of_pred K (mem_2 K (indexed_family_pullback_along_sigma K m t) (pS K m s) hx) (h Δ σ m x hx)
theorem bound_span (s : valuation_compatible_data Γ S) : formula_in_context Γ fun a => ∀ l : V a → ℂ, (∀ x ∈ S a, ∑ i, l i * x i = 0) → l = 0 :=
  to_algebra_object K t fun Δ _ m _ hl => implies_of_pred K (validity_of_universal_property K (indexed_family_pullback_along_sigma K m t) (pS K m s) fun Θ _ m' _ hx => eq K (bounded_finite_sum K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') t) (analytic_shift_preservation K m' hl) hx) (constant_bound_in_T K Θ))
    (measurable_pointwise_eq K (indexed_family_pullback_along_sigma K m t) hl (y := fun _ => 0) (constant_bound_in_T K _))
theorem vanishing_lifting (s : valuation_compatible_data Γ S) {f : ∀ a, MvPolynomial (V a) ℂ} (hf : transcendence_period_bounds Γ f) : formula_in_context Γ fun a => ∀ x ∈ S a, eval x (f a) = 0 :=
  validity_of_universal_property K t s fun Δ _ m _ hx => eq K (approx_eq_base_case K (indexed_family_pullback_along_sigma K m t) (analytic_shift K m hf) hx) (constant_bound_in_T K Δ)
theorem linear_map_preserves_reduction (s : valuation_compatible_data Γ S) (he : prime_ideal_with_homogeneous_conditions Γ e) {g : ∀ a, V a → MvPolynomial (V a) ℂ} (hg : transcendence_period_bounds (Γ.index_reindexing_map V) fun z => g z.1 z.2) :
    formula_in_context Γ fun a => (∀ x ∈ S a, ∀ l l', x l' ^ e a * eval x (g a l) = x l ^ e a * eval x (g a l')) →
      ∃ f : V a → ℂ, ∀ x ∈ S a, ∀ l, eval x (g a l) = x l ^ e a * ∑ i, f i * x i := by
  have k : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ (x : ∀ b, V (σ b) → ℂ) (l l' : ∀ b, V (σ b)), vec_2 Δ x → flatness_data Δ l → flatness_data Δ l' →
      bounded_degree_condition_witness_weighted_valuation Δ fun b => x b (l' b) ^ e (σ b) * eval (x b) (g (σ b) (l b)) := fun Δ σ m x l l' hx hl hl' =>
    sigma_fst_U K (power_sum_product_bound K (approx_of_leq_R K hx hl') (natural_transform_pullback_morphism K m he)) (approx_eq_base_case K (indexed_family_pullback_along_sigma K m t) (project_to_tail K m hg hl) hx)
  refine implies_of_pred K (validity_of_universal_property K t s fun Δ σ m x hx => forall_measurable K (indexed_family_pullback_along_sigma K m t) fun Θ τ m₁ l hl => forall_measurable K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m₁) t) fun Ξ ρ m₂ l' hl' => ?_)
    (a2_2 K t fun Δ σ m f hf => validity_of_universal_property K (indexed_family_pullback_along_sigma K m t) (pS K m s) fun Θ τ m₁ x hx => forall_measurable K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m₁) t) fun Ξ ρ m₂ l hl => ?_)
  · have hx' := analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K m₁ m₂) hx
    have hl₂ := value_function_pullback_along_sigma K m₂ hl
    exact (eq K (k Ξ _ (morphism_composition_predicate_morphism_family_closure K (morphism_composition_predicate_morphism_family_closure K m m₁) m₂) _ _ _ hx' hl₂ hl') (k Ξ _ (morphism_composition_predicate_morphism_family_closure K (morphism_composition_predicate_morphism_family_closure K m m₁) m₂) _ _ _ hx' hl' hl₂) :)
  · have M := morphism_composition_predicate_morphism_family_closure K (morphism_composition_predicate_morphism_family_closure K m m₁) m₂
    have hx' := analytic_shift_preservation K m₂ hx
    have hf' := analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K m₁ m₂) hf
    exact (eq K (approx_eq_base_case K (indexed_family_pullback_along_sigma K M t) (project_to_tail K M hg hl) hx') (sigma_fst_U K (power_sum_product_bound K (approx_of_leq_R K hx' hl) (natural_transform_pullback_morphism K M he)) (bounded_finite_sum K (indexed_family_pullback_along_sigma K M t) hf' hx')) :)
end ideal_saturation_main_theorems.E.compactness_and_coefficient_bounds
