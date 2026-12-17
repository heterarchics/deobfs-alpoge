import Proofs.ball_containment_valuation
set_option autoImplicit false

namespace hilbert_function_degree_bounds.C.approximation_maps_construction
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.option_elimination_reduction
open Fintype (card)
variable {γ γ' τ α : Type} {g g' : ℕ} {p : tangent_space_structure γ τ} {P Q : algebraic_dependence_evaluation γ}

theorem dense_implies_sparse_with_vanishing (h : place_type_measure_minkowski_constructions g p) : invariant_under_equivalence g fun Ω _ c => p Ω c = 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Empty, (sumAlgEquiv ℤ τ γ R).support, inferInstance, inferInstance,
    fun a => rename .inl ((sumAlgEquiv ℤ τ γ R).coeff a), by simp, fun a => valuation_rename_ball_containment_valuation_properties (valuation_coeff_sum_alg_equiv b _) _, fun Ω _ c => ?_⟩
  simp only [fiber_nonempty_noether_lemma_and_nullstellensatz, aeval_rename_inl_ball_containment_valuation_properties, e, e_zero_eq_one_antisymmetric_bilinear_lattice, exists_const]
theorem sparse_with_nonzero_eval [Fintype τ] (h : place_type_measure_minkowski_constructions g p) : invariant_under_equivalence (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Option τ, Unit, inferInstance, inferInstance,
    fun _ => rename (Sum.elim (fun t => .inr (some t)) .inl) R * X (.inr none) - 1, by rw [Fintype.card_option]; omega,
    fun _ => monotone_in_degree_ball_containment_valuation_properties (by omega) (valuation_sub_ball_containment_valuation_properties (valuation_mul_ball_containment_valuation_properties (valuation_rename_ball_containment_valuation_properties b _) (X_degree_one _)) (monotone_in_degree_ball_containment_valuation_properties (Nat.zero_le _) valuation_one_ball_containment_valuation_properties)), fun Ω _ c => ?_⟩
  have k : ∀ y : Option τ → Ω, aeval (Sum.elim c y) (rename (Sum.elim (fun t => .inr (some t)) .inl) R :
      MvPolynomial (γ ⊕ Option τ) ℤ) = eval (fun t => y (some t)) (p Ω c) := fun y => by
    rw [e, eval_aeval_sum_elim, aeval_rename_eq (w := Sum.elim (fun t => y (some t)) c) (by rintro (a | a) <;> rfl)]
  simp only [fiber_nonempty_noether_lemma_and_nullstellensatz, map_sub, map_mul, map_one, aeval_X, k, Sum.elim_inr, sub_eq_zero, forall_const]
  exact ⟨fun ⟨x, h⟩ => ⟨fun o => o.elim (eval x (p Ω c))⁻¹ x, by simpa only [Option.elim] using mul_inv_cancel₀ h⟩,
    fun ⟨y, h⟩ => ⟨_, left_ne_zero_of_mul_eq_one h⟩⟩
theorem sparse_conjunction (h : invariant_under_equivalence g P) (h' : invariant_under_equivalence g' Q) : invariant_under_equivalence (g + g') fun Ω _ c => P Ω c ∧ Q Ω c := by
  obtain ⟨ι, κ, _, _, Y, n, s, e⟩ := h
  obtain ⟨ι', κ', _, _, Y', n', s', e'⟩ := h'
  refine ⟨ι ⊕ ι', κ ⊕ κ', inferInstance, inferInstance,
    Sum.elim (fun i => rename (Sum.map id .inl) (Y i)) fun i => rename (Sum.map id .inr) (Y' i),
    by rw [Fintype.card_sum]; omega, ?_, fun Ω _ c => ?_⟩
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun i => monotone_in_degree_ball_containment_valuation_properties (Nat.le_add_right _ _) (valuation_rename_ball_containment_valuation_properties (s i) _), fun i => monotone_in_degree_ball_containment_valuation_properties (Nat.le_add_left _ _) (valuation_rename_ball_containment_valuation_properties (s' i) _)⟩
  · simp only [e, e', fiber_nonempty_noether_lemma_and_nullstellensatz, Sum.forall, Sum.elim_inl, Sum.elim_inr, annihilator_map_composition, Function.comp_id]
    exact ⟨fun ⟨⟨y, h⟩, y', h'⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact ⟨h, h'⟩⟩,
      fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩⟩
theorem sparse_finite_conjunction [Fintype α] {P : α → algebraic_dependence_evaluation γ} (h : ∀ i, invariant_under_equivalence g (P i)) : invariant_under_equivalence (card α * g) fun Ω _ c => ∀ i, P i Ω c := by
  choose ι κ a b Y n s e using h
  refine ⟨Σ i, ι i, Σ i, κ i, inferInstance, inferInstance, fun k => rename (Sum.map id (Sigma.mk k.1)) (Y k.1 k.2), ?_,
    fun k => monotone_in_degree_ball_containment_valuation_properties (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨k.1⟩)) (valuation_rename_ball_containment_valuation_properties (s _ _) _), fun Ω _ c => ?_⟩
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => n i
  · simp only [e, fiber_nonempty_noether_lemma_and_nullstellensatz, Sigma.forall, annihilator_map_composition, Function.comp_id]
    refine ⟨fun h => ?_, fun ⟨z, h⟩ i => ⟨_, h i⟩⟩
    choose y h using h
    exact ⟨fun k => y k.1 k.2, fun i => by rw [show (fun k : Σ i, ι i => y k.1 k.2) ∘ Sigma.mk i = y i from rfl]; exact h i⟩
theorem sparse_sum_elim [Fintype α] {P : algebraic_dependence_evaluation (γ ⊕ α)} (h : invariant_under_equivalence g P) : invariant_under_equivalence (g + card α) fun Ω _ c => ∃ y, P Ω (Sum.elim c y) := by
  obtain ⟨ι, κ, _, b, Y, n, s, e⟩ := h
  refine ⟨α ⊕ ι, κ, inferInstance, b, fun i => rename (Equiv.sumAssoc γ α ι) (Y i), by rw [Fintype.card_sum]; omega,
    fun i => monotone_in_degree_ball_containment_valuation_properties (Nat.le_add_right _ _) (valuation_rename_ball_containment_valuation_properties (s i) _), fun Ω _ c => ?_⟩
  simp only [e, fiber_nonempty_noether_lemma_and_nullstellensatz, aeval_sum_assoc_rename]
  exact ⟨fun ⟨y, y', h⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact h⟩, fun ⟨z, h⟩ => ⟨_, _, h⟩⟩
theorem sparse_precompose (j : γ → γ') (h : invariant_under_equivalence g P) : invariant_under_equivalence g fun Ω _ c => P Ω (c ∘ j) := by
  obtain ⟨ι, κ, a, b, Y, n, s, e⟩ := h
  refine ⟨ι, κ, a, b, fun i => rename (Sum.map j id) (Y i), n, fun i => valuation_rename_ball_containment_valuation_properties (s i) _, fun Ω _ c => ?_⟩
  simp only [e, fiber_nonempty_noether_lemma_and_nullstellensatz, annihilator_map_composition, Function.comp_id]

theorem rel_iff_char_equiv : bounded_complexity_predicate_closure where
  mono h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n.trans h, fun i => monotone_in_degree_ball_containment_valuation_properties h (s i), e⟩
  iff h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n, s, fun Ω _ c => (h Ω c).symm.trans (e Ω c)⟩
  zero := dense_implies_sparse_with_vanishing
  ne := sparse_with_nonzero_eval
  and := sparse_conjunction
  all := sparse_finite_conjunction
  ex := sparse_sum_elim
  multi_poly_index_map := sparse_precompose

end hilbert_function_degree_bounds.C.approximation_maps_construction
