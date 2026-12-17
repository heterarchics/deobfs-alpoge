import Proofs.measurable_composition_laws

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E.clifford_algebra_representations
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer

variable (K : full_closure_structure) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] {Z : Γ.α → Set ℂ}
include K

theorem substitution_preserves_property (m : homogeneous_injective_system Γ Δ σ) (morphism_evaluation_at_points : valuation_compatible_data Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) {F : Δ.α → ℂ} (h : bounded_degree_condition_witness_weighted_valuation Δ F) :
    formula_in_context Δ fun b => F b ∈ Z (σ b) :=
  ((K.measurable_instance.2.2 Δ (fun _ => Unit) (unit_is_type_valued K Δ)).2 (fun b x => x () ∈ Z (σ b)) (pS K m morphism_evaluation_at_points :)).2 (fun b _ => F b)
    (prime_ideal K (left_projection_relation K Δ fun _ => Unit) h :)

theorem section_existence_from_universal (h : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ c : Δ.α → ℂ, bounded_degree_condition_witness_weighted_valuation Δ c → formula_in_context Δ fun b => c b ∈ Z (σ b)) :
    valuation_compatible_data Γ fun a => {u : Unit → ℂ | u () ∈ Z a} :=
  h (Γ.element_family_pullback_morphism fun _ => Unit) Sigma.fst (index_map_apply K Γ fun _ => Unit) (fun z => z.2 ()) (eval_unit_family K Γ)

theorem conditional_select {G : ∀ a, κ a → MvPolynomial (ι a) ℂ}
    (h : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ j : ∀ b, κ (σ b), flatness_data Δ j → transcendence_period_bounds Δ fun b => G (σ b) (j b)) :
    transcendence_period_bounds (Γ.index_reindexing_map κ) fun z => G z.1 z.2 := h _ _ (left_projection_relation K Γ κ) _ (snd_on_left_injection K Γ κ)

theorem e2 (m : homogeneous_injective_system Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : vec_2 Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    {j : ∀ b, ι (σ b)} (hi : flatness_data Δ i) (hj : flatness_data Δ j) : bounded_degree_condition_witness_weighted_valuation Δ fun b => g (σ b) (i b) (j b) := (analytic_apply_shift K m hg (vec_val_pair K hi hj :) :)

theorem row (m : homogeneous_injective_system Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : vec_2 Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    (hi : flatness_data Δ i) : vec_2 Δ fun b => g (σ b) (i b) := (measurable_partial_application K (analytic_shift_preservation K m hg :) hi :)

variable [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι)
include t

theorem sc_from_ack {x : ∀ a, ι a → ℂ} (h : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, ι (σ b), flatness_data Δ i → bounded_degree_condition_witness_weighted_valuation Δ fun b => x (σ b) (i b)) :
    bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ i, x a i := (K.morphism_encodability_closure.2.2.2 Γ ι t x (measurable_dependent_composition_criterion K h)).1

theorem divided_power_add_mul [∀ a, DecidableEq (ι a)] {g g' : ∀ a, Matrix (ι a) (ι a) ℂ} (hg : vec_2 Γ fun a (u : ι a × ι a) => g a u.1 u.2)
    (hg' : vec_2 Γ fun a (u : ι a × ι a) => g' a u.1 u.2) : formula_in_context Γ fun a => g a * g' a = 1 := by
  refine pred_iff_subst (P := fun a => ∀ i j, (i = j → ∑ k, g a i k * g' a k j = 1) ∧ (¬ i = j → ∑ k, g a i k * g' a k j = 0))
    (forall_measurable K t fun Δ σ m i hi => forall_measurable K (indexed_family_pullback_along_sigma K m t :) fun Θ τ m' j hj => ?_) fun a => Matrix.ext_iff.symm.trans
      (forall₂_congr fun i j => by rw [Matrix.mul_apply, Matrix.one_apply]; by_cases e : i = j <;> simp [e])
  have M := morphism_composition_predicate_morphism_family_closure K m m'
  have s : bounded_degree_condition_witness_weighted_valuation Θ fun c => ∑ k, g (σ (τ c)) (i (τ c)) k * g' (σ (τ c)) k (j c) := sc_from_ack K (indexed_family_pullback_along_sigma K M t :) fun Ξ ρ m'' k hk =>
    (sigma_fst_U K (e2 K (morphism_composition_predicate_morphism_family_closure K M m'' :) hg (value_function_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m' m'' :) hi :) hk :) (e2 K (morphism_composition_predicate_morphism_family_closure K M m'' :) hg' hk (value_function_pullback_along_sigma K m'' hj :) :) :)
  have d := vec_val_eq_is_prop K (value_function_pullback_along_sigma K m' hi :) hj
  exact (and_of_pred K (implies_of_pred K d (eq K s (analytic_one K Θ))) (implies_of_pred K (analytic_not K d) (eq K s (constant_bound_in_T K Θ))) :)

variable [∀ a, Fintype (κ a)] (t' : adic_completion_fundamentals Γ κ) {Φ : ∀ a, (κ a → ι a → ℂ) → Prop}
  (h : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    (vec_2 Δ fun b (u : κ (σ b) × ι (σ b)) => x b u.1 u.2) → formula_in_context Δ fun b => Φ (σ b) (x b))
include t' h

theorem witt_index_inl : formula_in_context Γ fun a => ∃ x, Φ a x :=
  pred_iff_subst (a2_2 K (fin_suffix K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun ⟨x, e⟩ => ⟨fun u => x u.1 u.2, e⟩, fun ⟨_, e⟩ => ⟨_, e⟩⟩

theorem forall_phi_finite_support : formula_in_context Γ fun a => ∀ x, Φ a x :=
  pred_iff_subst (to_algebra_object K (fin_suffix K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun e _ => e _, fun e x => e fun u => x u.1 u.2⟩

end ideal_saturation_main_theorems.E.clifford_algebra_representations
