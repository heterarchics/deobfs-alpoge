import Proofs.section_valuation
import Proofs.finite_support_sections

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.C.weighted_summable_submodule
open MvPolynomial arithmetical_definability arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer ideal_saturation_main_theorems.E
attribute [local irreducible] transcendence_period_bounds bounded_degree_condition_witness_weighted_valuation formula_in_context flatness_data adic_completion_fundamentals homogeneous_injective_system

variable (K : full_closure_structure) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {V A B I : Γ.α → Type} [∀ a, has_injective_code (V a)] [∀ a, has_injective_code (A a)] [∀ a, has_injective_code (B a)] [∀ a, has_injective_code (I a)] [∀ a, Fintype (V a)]
  (t : adic_completion_fundamentals Γ V) {x : ∀ a, V a → ℂ} {E m : Γ.α → ℕ} {S : ∀ a, Set (V a → ℂ)}
include K t

theorem adjugate_times_eval {f : ∀ a, MvPolynomial (V a) ℂ} (hf : transcendence_period_bounds Γ f) (hx : vec_2 Γ x) {w : ∀ a, V a → ℂ} (hw : vec_2 Γ w) :
    bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ i, eval (x a) (pderiv i (f a)) * w a i :=
  clifford_algebra_representations.sc_from_ack K t (x := fun a i => eval (x a) (pderiv i (f a)) * w a i) fun _ σ m _ hi =>
    sigma_fst_U K (approx_eq_base_case K (x := fun b => x (σ b)) (indexed_family_pullback_along_sigma K m t) (measurable_pderiv_polynomial K (indexed_family_pullback_along_sigma K m t) (analytic_shift K m hf) hi) (analytic_shift_preservation K m hx)) (analytic_apply_shift K m hw hi)

theorem function_pullback_morphism {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ} (hh : transcendence_period_bounds (Γ.index_reindexing_map fun a => V a × A a) fun z => h z.1 z.2)
    (hM : transcendence_period_bounds (Γ.index_reindexing_map fun a => A a × B a) fun z => M z.1 z.2) (hE : prime_ideal_with_homogeneous_conditions Γ E) (hm : prime_ideal_with_homogeneous_conditions Γ m) (hx : vec_2 Γ x) {u u' : ∀ a, V a × A a} {κ : ∀ a, B a} (hu : flatness_data Γ u)
    (hu' : flatness_data Γ u') (hκ : flatness_data Γ κ) : bounded_degree_condition_witness_weighted_valuation Γ fun a => x a (u' a).1 ^ E a * eval (x a) (h a (u a)) * eval (x a) (M a ((u' a).2, κ a)) ^ m a := by
  have a1 := power_sum_product_bound K (approx_of_leq_R K hx (measurable_pair_projections K hu').1) hE
  have a2 := approx_eq_base_case K (x := x) t (compactness_and_coefficient_bounds.section_map_base K (G := h) hh hu) hx
  have a3 := approx_eq_base_case K (x := x) t (compactness_and_coefficient_bounds.section_map_base K (G := M) hM (vec_val_pair K (measurable_pair_projections K hu').2 hκ)) hx
  exact sigma_fst_U K (sigma_fst_U K a1 a2) (power_sum_product_bound K a3 hm)

variable [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (I a)] (action_e_n_k_definable : adic_completion_fundamentals Γ A) (auxiliary_expr_a23 : adic_completion_fundamentals Γ B) (binary_op_e_definable : adic_completion_fundamentals Γ I)

include action_e_n_k_definable auxiliary_expr_a23 in
theorem gl_integral_lift (s : valuation_compatible_data Γ S) {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ}
    (hh : transcendence_period_bounds (Γ.index_reindexing_map fun a => V a × A a) fun z => h z.1 z.2) (hM : transcendence_period_bounds (Γ.index_reindexing_map fun a => A a × B a) fun z => M z.1 z.2) (hE : prime_ideal_with_homogeneous_conditions Γ E) (hm : prime_ideal_with_homogeneous_conditions Γ m) {u : ∀ a, V a × A a} (hu : flatness_data Γ u) :
    formula_in_context Γ fun a => ∀ v : (V a × A a) × B a, ∀ x ∈ S a, x v.1.1 ^ E a * eval x (h a (u a)) * eval x (M a (v.1.2, v.2)) ^ m a =
      x (u a).1 ^ E a * eval x (h a v.1) * eval x (M a ((u a).2, v.2)) ^ m a := by
  refine forall_measurable K (fin_suffix K (fin_suffix K t action_e_n_k_definable) auxiliary_expr_a23) fun Δ σ n v ratio_le_sum_cross => ?_
  refine compactness_and_coefficient_bounds.validity_of_universal_property K (indexed_family_pullback_along_sigma K n t) (pS K n s) (Φ := fun b x => x (v b).1.1 ^ E (σ b) * eval x (h (σ b) (u (σ b))) * eval x (M (σ b) ((v b).1.2, (v b).2)) ^ m (σ b) =
    x (u (σ b)).1 ^ E (σ b) * eval x (h (σ b) (v b).1) * eval x (M (σ b) ((u (σ b)).2, (v b).2)) ^ m (σ b)) fun Θ τ n' x hx => ?_
  have c := morphism_composition_predicate_morphism_family_closure K n n'
  have k := fun u u' hu hu' => function_pullback_morphism K (indexed_family_pullback_along_sigma K c t) (h := fun b => h (σ (τ b))) (M := fun b => M (σ (τ b))) (compactness_and_coefficient_bounds.section_map_morphism_pullback K c (G := h) hh) (compactness_and_coefficient_bounds.section_map_morphism_pullback K c (G := M) hM)
    (natural_transform_pullback_morphism K c hE) (natural_transform_pullback_morphism K c hm) hx (u := u) (u' := u') hu hu' (value_function_pullback_along_sigma K n' (measurable_pair_projections K ratio_le_sum_cross).2 :)
  exact eq K (k _ _ (value_function_pullback_along_sigma K c hu :) (value_function_pullback_along_sigma K n' (measurable_pair_projections K ratio_le_sum_cross).1 :)) (k _ _ (value_function_pullback_along_sigma K n' (measurable_pair_projections K ratio_le_sum_cross).1 :) (value_function_pullback_along_sigma K c hu :))

variable {g : ∀ a, I a → MvPolynomial (V a) ℂ} (hg : transcendence_period_bounds (Γ.index_reindexing_map I) fun z => g z.1 z.2) (hx : vec_2 Γ x) {w : ∀ a, B a → V a → ℂ}
  (hw : vec_2 Γ fun a (u : B a × V a) => w a u.1 u.2)
include auxiliary_expr_a23 binary_op_e_definable hg hx hw

theorem perm_from_sum_elim : formula_in_context Γ fun a => ∀ b j, ∑ i, eval (x a) (pderiv i (g a j)) * w a b i = 0 := by
  refine forall_measurable K auxiliary_expr_a23 fun Δ σ n b hb => ?_
  refine forall_measurable K (indexed_family_pullback_along_sigma K n binary_op_e_definable) (Φ := fun z j => ∑ i, eval (x (σ z)) (pderiv i (g (σ z) j)) * w (σ z) (b z) i = 0) fun Θ τ n' j hj => ?_
  have c := morphism_composition_predicate_morphism_family_closure K n n'
  exact eq K (adjugate_times_eval K (indexed_family_pullback_along_sigma K c t) (x := fun z => x (σ (τ z))) (compactness_and_coefficient_bounds.project_to_tail K c (G := g) hg hj) (analytic_shift_preservation K c hx) (clifford_algebra_representations.row K c (g := w) hw (value_function_pullback_along_sigma K n' hb :))) (constant_bound_in_T K Θ)

theorem rank_in_subset : formula_in_context Γ fun a => ∀ c : I a → ℂ, ∑ i, c i * eval (x a) (g a i) = 0 →
    (∀ b, ∑ i, c i * ∑ j, eval (x a) (pderiv j (g a i)) * w a b j = 0) → c = 0 := by
  refine to_algebra_object K binary_op_e_definable fun Δ σ n c hc => implies_of_pred K (eq K ?_ (constant_bound_in_T K Δ)) (implies_of_pred K ?_ ?_)
  · refine clifford_algebra_representations.sc_from_ack K (indexed_family_pullback_along_sigma K n binary_op_e_definable) (x := fun z i => c z i * eval (x (σ z)) (g (σ z) i)) fun Θ τ n' i hi => ?_
    have k := morphism_composition_predicate_morphism_family_closure K n n'
    exact sigma_fst_U K (analytic_apply_shift K n' hc hi) (approx_eq_base_case K (x := fun z => x (σ (τ z))) (indexed_family_pullback_along_sigma K k t) (compactness_and_coefficient_bounds.project_to_tail K k (G := g) hg hi) (analytic_shift_preservation K k hx))
  · refine forall_measurable K (indexed_family_pullback_along_sigma K n auxiliary_expr_a23) (Φ := fun z b => ∑ i, c z i * ∑ j, eval (x (σ z)) (pderiv j (g (σ z) i)) * w (σ z) b j = 0)
      fun Θ τ n' b hb => eq K ?_ (constant_bound_in_T K Θ)
    have k := morphism_composition_predicate_morphism_family_closure K n n'
    refine clifford_algebra_representations.sc_from_ack K (indexed_family_pullback_along_sigma K k binary_op_e_definable) (x := fun z i => c (τ z) i * ∑ j, eval (x (σ (τ z))) (pderiv j (g (σ (τ z)) i)) * w (σ (τ z)) (b z) j)
      fun Λ ρ n'' i hi => ?_
    have k' := morphism_composition_predicate_morphism_family_closure K k n''
    exact sigma_fst_U K (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K n' n'') hc hi) (adjugate_times_eval K (indexed_family_pullback_along_sigma K k' t) (x := fun z => x (σ (τ (ρ z)))) (compactness_and_coefficient_bounds.project_to_tail K k' (G := g) hg hi) (analytic_shift_preservation K k' hx)
      (clifford_algebra_representations.row K k' (g := w) hw (value_function_pullback_along_sigma K n'' hb :)))
  · exact pred_iff_subst (forall_measurable K (indexed_family_pullback_along_sigma K n binary_op_e_definable) (Φ := fun z i => c z i = 0) fun Θ τ n' i hi => eq K (analytic_apply_shift K n' hc hi) (constant_bound_in_T K Θ)) fun _ => funext_iff

omit hx hw in
include action_e_n_k_definable in
theorem ex (s : valuation_compatible_data Γ S) {U : Γ.α → Type} [∀ a, has_injective_code (U a)] [∀ a, Fintype (U a)] (trans_basis_subset : adic_completion_fundamentals Γ U) {h : ∀ a, A a × U a → MvPolynomial (V a) ℂ}
    (hh : transcendence_period_bounds (Γ.index_reindexing_map fun a => A a × U a) fun z => h z.1 z.2) : formula_in_context Γ fun a => ∃ (x : V a → ℂ) (u : U a) (w : B a → V a → ℂ), x ∈ S a ∧
      (∀ b j, ∑ i, eval x (pderiv i (g a j)) * w b i = 0) ∧ ∀ c : A a → ℂ, ∑ i, c i * eval x (h a (i, u)) = 0 →
        (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (h a (i, u))) * w b j = 0) → c = 0 := by
  refine a2_2 K t fun Δ σ n x hx => ?_
  refine compactness_and_coefficient_bounds.exists_measurable K (indexed_family_pullback_along_sigma K n trans_basis_subset) (Φ := fun z u => ∃ w : B (σ z) → V (σ z) → ℂ, x z ∈ S (σ z) ∧ (∀ b j, ∑ i, eval (x z) (pderiv i (g (σ z) j)) * w b i = 0) ∧
    ∀ c : A (σ z) → ℂ, ∑ i, c i * eval (x z) (h (σ z) (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval (x z) (pderiv j (h (σ z) (i, u))) * w b j = 0) → c = 0)
    fun Θ τ n' u hu => ?_
  have k := morphism_composition_predicate_morphism_family_closure K n n'
  refine clifford_algebra_representations.witt_index_inl K (indexed_family_pullback_along_sigma K k t) (indexed_family_pullback_along_sigma K k auxiliary_expr_a23) (Φ := fun z w => x (τ z) ∈ S (σ (τ z)) ∧ (∀ b j, ∑ i, eval (x (τ z)) (pderiv i (g (σ (τ z)) j)) * w b i = 0) ∧
    ∀ c : A (σ (τ z)) → ℂ, ∑ i, c i * eval (x (τ z)) (h (σ (τ z)) (i, u z)) = 0 →
      (∀ b, ∑ i, c i * ∑ j, eval (x (τ z)) (pderiv j (h (σ (τ z)) (i, u z))) * w b j = 0) → c = 0) fun Λ ρ n'' w hw => ?_
  have k' := morphism_composition_predicate_morphism_family_closure K k n''
  have sup_valuation_of_finite_family : vec_2 Λ fun z => x (τ (ρ z)) := (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K n' n'') hx :)
  have p := clifford_algebra_representations.conditional_select K (Γ := Λ) (G := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) fun _ _ o _ hi =>
    (compactness_and_coefficient_bounds.project_to_tail K (morphism_composition_predicate_morphism_family_closure K k' o) (G := h) hh (vec_val_pair K hi (value_function_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K n'' o) hu :) :) :)
  exact and_of_pred K (mem_2 K (indexed_family_pullback_along_sigma K k' t) (S := fun z => S (σ (τ (ρ z)))) (pS K k' s) sup_valuation_of_finite_family) (and_of_pred K
    (perm_from_sum_elim K (indexed_family_pullback_along_sigma K k' t) (indexed_family_pullback_along_sigma K k' auxiliary_expr_a23) (indexed_family_pullback_along_sigma K k' binary_op_e_definable) (g := fun z => g (σ (τ (ρ z)))) (compactness_and_coefficient_bounds.section_map_morphism_pullback K k' (G := g) hg) sup_valuation_of_finite_family hw)
    (rank_in_subset K (indexed_family_pullback_along_sigma K k' t) (indexed_family_pullback_along_sigma K k' auxiliary_expr_a23) (indexed_family_pullback_along_sigma K k' action_e_n_k_definable) (g := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) p sup_valuation_of_finite_family hw))
end ideal_saturation_main_theorems.C.weighted_summable_submodule
