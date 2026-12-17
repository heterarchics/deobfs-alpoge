import Proofs.primitive_recursive_approx
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace transcendence_main_conjectures.primitive_recursive_approximation
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms derivation_frame_existence.primcodable_structure.parametric_vanishing_property
open derivation_frame_existence.primcodable_structure (scaled_val_at_bound polynomial_data_structure independent_pair_structure local_solution_data_group_action_analytic_solution auxiliary_structure_for_height_bound to_matrix sigma_tendsto_at_top)

theorem nonzero_poly_nonvanishing {σ : Type} (A : MvPolynomial σ ℂ) : (¬ ∀ x, eval x A = 0) ↔ A ≠ 0 :=
  not_congr ⟨fun h => MvPolynomial.funext fun x => (h x).trans (map_zero _).symm, fun h x => by rw [h, map_zero]⟩

variable {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {n m C N s r u : Γ.α → ℕ} {κ : ∀ a, Fin (C a) → ℂ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ}
  {f : ∀ a, Option (Fin (r a)) → ℂ} (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure)
include K
theorem pair_of_primity_sequences (h : prime_ideal_with_homogeneous_conditions Γ n) (h' : prime_ideal_with_homogeneous_conditions Γ u) : prime_ideal_with_homogeneous_conditions Γ fun a => (n a).pair (u a) := (K.num.1 Γ n u h h').1 Nat.pair Primrec₂.natPair
theorem bounded_quantifier_primitive_recursive (hn : prime_ideal_with_homogeneous_conditions Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i, prime_ideal_with_homogeneous_conditions Δ i → formula_in_context Δ fun z => Φ (σ z) (i z)) : formula_in_context Γ fun a => ∀ i < n a, Φ a i := by
  refine pred_iff_subst (not_of_pred K (bounded_nat_existence_transfer K hn (Φ := fun a i => i + 1 ≤ n a ∧ ¬ Φ a i) fun Δ σ μ i hi => ?_))
    fun _ => ⟨fun H i l => by_contra fun z => H ⟨i, l.le, l, z⟩, fun H ⟨i, _, l, z⟩ => z (H i l)⟩
  have n₁ := natural_transform_pullback_morphism K μ hn
  have a1 := le K (succ_of_pred hi) n₁
  have a2 := not_of_pred K (h Δ σ μ i hi)
  exact (and_of_pred K a1 a2 :)
theorem pre_composition_primitive_recursive (he : vec_2 Γ e) : vec_2 Γ fun a => pre (e a) (n a) :=
  analytic_definable_of_substitution K (x := fun a => pre (e a) (n a)) fun Δ σ μ i hi => by
    have i' : prime_ideal_with_homogeneous_conditions Δ fun z => (i z).1 := (fin_val_definable_iff K (n := fun z => n (σ z))).1 hi
    have a := compose_finite_morphism_finite_family K (ι := fun _ => ℕ) μ he i'
    exact a
theorem primitive_recursive_primitive_recursive_approximation_2 (hC : prime_ideal_with_homogeneous_conditions Γ C) (hκ : vec_2 Γ κ) (he : vec_2 Γ e) (hu : prime_ideal_with_homogeneous_conditions Γ u) : vec_2 Γ fun a => scaled_y0 (N a) (κ a) (e a) (u a) := by
  have y := fin_is_finite_family K hC
  refine analytic_definable_of_substitution K (x := fun a => scaled_y0 (N a) (κ a) (e a) (u a)) fun Δ σ μ j hj => ?_
  have y₁ := index_family_pullback_morphism K μ y
  have j' : prime_ideal_with_homogeneous_conditions Δ fun z => (j z).1 := (fin_val_definable_iff K (n := fun z => N (σ z))).1 hj
  have u₁ := natural_transform_pullback_morphism K μ hu
  have w := pair_of_primity_sequences K u₁ j'
  refine bounded_sum_transfer K y₁ (Φ := fun z l => κ (σ z) l * e (σ z) (((u (σ z)).pair (j z)).pair l)) fun Θ θ μ' l hl => ?_
  have M := morphism_composition_predicate_morphism_family_closure K μ μ'
  have l' : prime_ideal_with_homogeneous_conditions Θ fun z => (l z).1 := (fin_val_definable_iff K (n := fun z => C (σ (θ z)))).1 hl
  have w₂ := natural_transform_pullback_morphism K μ' w
  have w₃ := pair_of_primity_sequences K w₂ l'
  have box_power := compose_finite_morphism_finite_family K M hκ hl
  have box_scalar_multiple := compose_finite_morphism_finite_family K (ι := fun _ => ℕ) M he w₃
  exact (bool_mul_definable K box_power box_scalar_multiple :)
theorem primitive_recursive_primitive_recursive_approximation_3 (hm : prime_ideal_with_homogeneous_conditions Γ m) (hC : prime_ideal_with_homogeneous_conditions Γ C) (hN : prime_ideal_with_homogeneous_conditions Γ N) (hs : prime_ideal_with_homogeneous_conditions Γ s) (hr : prime_ideal_with_homogeneous_conditions Γ r) (hκ : vec_2 Γ κ) (hξ : vec_2 Γ ξ) (hη : vec_2 Γ η) (hf : vec_2 Γ f) :
    formula_in_context Γ fun a => graded_data_structure (m a) (κ a) (ξ a) (η a) (f a) := by
  have Y_function_t_eq_three := fin_is_finite_family K hC
  have composite_factor := fin_is_finite_family K hN
  have yr := fin_is_finite_family K hr
  have ye := sum_is_type_fn K (fin_is_finite_family K hs) yr
  have a1 := not_of_pred K (poly_size_bound K (evaluate_finite_family K hf (definable_none_option K (Γ := Γ) (ι := fun a => Fin (r a)))))
  have a2 := analytic_property_primitive_recursive_approximation_2 K (sum_is_type_fn K Y_function_t_eq_three yr) ye hC (sum_elim_preserves_family K Y_function_t_eq_three hκ (family_restrict_to_inr K hη)) hη
  have a3 := analytic_property_primitive_recursive_approximation_3 K (sum_is_type_fn K Y_function_t_eq_three composite_factor) ye hC (sum_elim_preserves_family K Y_function_t_eq_three hκ hξ) hη
  have a_le_t_minus_invR_times_J_with_Q := analytic_property_primitive_recursive_approximation_3 K (sum_is_type_fn K Y_function_t_eq_three ye) (option_preserves_finite_family K yr) hC (sum_elim_preserves_family K Y_function_t_eq_three hκ hη) hf
  have iterated_double_bound_ackermann_five := pred_iff_subst (and_of_pred K a2 a3) fun _ => forall_and.symm
  have a := and_of_pred K (positive_n_implies K hr) (and_of_pred K (positive_n_implies K hm) (and_of_pred K a1 (and_of_pred K iterated_double_bound_ackermann_five a_le_t_minus_invR_times_J_with_Q)))
  exact a
theorem bounded_search_with_remainder {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (hn : prime_ideal_with_homogeneous_conditions Γ n) (he : vec_2 Γ e) : formula_in_context Γ fun a => ∃ b ≤ n a, R (n a) b ≠ 0 ∧ fiber_structure (R (n a) b - 1) b (n a) (pre (e a) (n a)) := by
  have y := fin_is_finite_family K hn
  have p := pre_composition_primitive_recursive K (n := n) he
  refine bounded_nat_existence_transfer K hn fun Δ σ μ b hb => ?_
  have y₁ := index_family_pullback_morphism K μ y
  have n₁ := natural_transform_pullback_morphism K μ hn
  have p₁ := element_family_pullback_morphism K μ p
  have v : prime_ideal_with_homogeneous_conditions Δ fun z => R (n (σ z)) (b z) := (K.num.1 Δ _ _ n₁ hb).1 R hR
  have w : prime_ideal_with_homogeneous_conditions Δ fun z => R (n (σ z)) (b z) - 1 := (K.num.1 Δ _ _ v (const_nat_is_pred 1)).1 _ Primrec.nat_sub
  have a1 := not_of_pred K (definable_index_eq K (ι := fun _ => ℕ) v (const_nat_is_pred 0))
  have a2 := analytic_finite_type_primitive_recursive_approximation_3 K y₁ w hb n₁ p₁
  exact (and_of_pred K a1 a2 :)
section
variable {ι : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι) (hn : prime_ideal_with_homogeneous_conditions Γ n) {y : ∀ a, ι a → ℂ} (hy : vec_2 Γ y)
include t hn hy
theorem nonzero_poly_root_exists (hr : prime_ideal_with_homogeneous_conditions Γ r) (hf : vec_2 Γ f) : formula_in_context Γ fun a => ∃ A ≠ 0, main_construction_polynomial_degree_height_tower (n a) (y a) A ∧ eval (fun i => f a (some i) / f a none) A = 0 := by
  have yr := fin_is_finite_family K hr
  have d := evaluate_finite_family K hf (definable_none_option K (Γ := Γ) (ι := fun a => Fin (r a)))
  have v : vec_2 Γ fun a (i : Fin (r a)) => f a (some i) / f a none :=
    analytic_definable_of_substitution K (x := fun a (i : Fin (r a)) => f a (some i) / f a none) fun Δ σ μ i hi => by
      have j := definable_some_option K hi
      have box_power := compose_finite_morphism_finite_family K μ hf j
      have box_scalar_multiple := function_pullback_morphism K μ d
      exact (quotient_preserves K box_power box_scalar_multiple :)
  refine pred_iff_subst (transfer_property_primitive_recursive_approximation K t yr hn hy (Φ := fun a A => (¬ ∀ x, eval x A = 0) ∧ eval (fun i => f a (some i) / f a none) A = 0) fun Δ σ μ A hA => ?_)
    fun _ => exists_congr fun A => ⟨fun h => ⟨(nonzero_poly_nonvanishing A).1 h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, (nonzero_poly_nonvanishing A).2 h.1, h.2.2⟩⟩
  have y₁ := index_family_pullback_morphism K μ yr
  have v₁ := element_family_pullback_morphism K μ v
  have a1 : formula_in_context Δ fun z => ∀ x, eval x (A z) = 0 :=
    decidable_forall_pi K y₁ (Φ := fun z x => eval x (A z) = 0) fun Θ θ μ' x hx => by
      have y₂ := index_family_pullback_morphism K μ' y₁
      have A₂ := mv_polynomial_family_pullback_morphism K μ' hA
      have b := definable_eval_complex K y₂ A₂ hx
      exact (poly_size_bound K b :)
  have a2 := poly_size_bound K (definable_eval_complex K y₁ hA v₁)
  exact (and_of_pred K (not_of_pred K a1) a2 :)
theorem ordering_witness_primitive_recursive (hm : prime_ideal_with_homogeneous_conditions Γ m) (hs : prime_ideal_with_homogeneous_conditions Γ s) (hr : prime_ideal_with_homogeneous_conditions Γ r) (hη : vec_2 Γ η) (hf : vec_2 Γ f) : formula_in_context Γ fun a => ∃ o, polynomially_bounded_transcendence_valuation_bounds (n a) (y a) (η a) (m a) (f a o) := by
  have yo := option_preserves_finite_family K (fin_is_finite_family K hr)
  refine embed_fin_z_into_fin_ten K yo (Φ := fun a o => polynomially_bounded_transcendence_valuation_bounds (n a) (y a) (η a) (m a) (f a o)) fun Δ σ μ o ho => ?_
  have t₁ := index_family_pullback_morphism K μ t
  have n₁ := natural_transform_pullback_morphism K μ hn
  have m₁ := natural_transform_pullback_morphism K μ hm
  have s₁ := natural_transform_pullback_morphism K μ hs
  have r₁ := natural_transform_pullback_morphism K μ hr
  have y₁ := element_family_pullback_morphism K μ hy
  have η₁ := element_family_pullback_morphism K μ hη
  have f₁ := compose_finite_morphism_finite_family K μ hf ho
  have a := evaluation_identity_extended K t₁ n₁ m₁ s₁ r₁ y₁ η₁ f₁
  exact a
theorem polynomial_separation_condition (hC : prime_ideal_with_homogeneous_conditions Γ C) (hN : prime_ideal_with_homogeneous_conditions Γ N) (hκ : vec_2 Γ κ) (he : vec_2 Γ e) (hξ : vec_2 Γ ξ) : formula_in_context Γ fun a => ∃ P, main_construction_polynomial_degree_height_tower (n a) (y a) P ∧
    ((eval (ξ a) P = 0 ∧ ∃ i ≤ n a, eval (scaled_y0 (N a) (κ a) (e a) i) P ≠ 0) ∨ eval (ξ a) P ≠ 0 ∧ ∀ i < (N a + 2) ^ (n a + 1), eval (scaled_y0 (N a) (κ a) (e a) i) P = 0) := by
  have composite_factor := fin_is_finite_family K hN
  have b : prime_ideal_with_homogeneous_conditions Γ fun a => (N a + 2) ^ (n a + 1) := (nat_pow_definable K (nat_add_definable K hN (const_nat_is_pred 2)) (succ_of_pred hn) :)
  refine transfer_property_primitive_recursive_approximation K t composite_factor hn hy fun Δ σ μ P hP => ?_
  have y₁ := index_family_pullback_morphism K μ composite_factor
  have n₁ := natural_transform_pullback_morphism K μ hn
  have b₁ := natural_transform_pullback_morphism K μ b
  have ξ₁ := element_family_pullback_morphism K μ hξ
  have a1 := poly_size_bound K (definable_eval_complex K y₁ hP ξ₁)
  have w : ∀ Θ θ, homogeneous_injective_system Δ Θ θ → ∀ i, prime_ideal_with_homogeneous_conditions Θ i → formula_in_context Θ fun z => eval (scaled_y0 (N (σ (θ z))) (κ (σ (θ z))) (e (σ (θ z))) (i z)) (P (θ z)) = 0 := fun Θ θ μ' i hi => by
    have M := morphism_composition_predicate_morphism_family_closure K μ μ'
    have y₂ := index_family_pullback_morphism K M composite_factor
    have C₂ := natural_transform_pullback_morphism K M hC
    have κ₂ := element_family_pullback_morphism K M hκ
    have e₂ := element_family_pullback_morphism K (ι := fun _ => ℕ) M he
    have P₂ := mv_polynomial_family_pullback_morphism K μ' hP
    have x := primitive_recursive_primitive_recursive_approximation_2 K (N := fun z => N (σ (θ z))) C₂ κ₂ e₂ hi
    have v := definable_eval_complex K y₂ P₂ x
    exact (poly_size_bound K v :)
  have a2 := bounded_nat_existence_transfer K n₁ (Φ := fun z i => eval (scaled_y0 (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) ≠ 0) fun Θ θ μ' i hi => not_of_pred K (w Θ θ μ' i hi)
  have a3 := bounded_quantifier_primitive_recursive K b₁ (Φ := fun z i => eval (scaled_y0 (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) = 0) w
  have a := prop_or_definable K (and_of_pred K a1 a2) (and_of_pred K (not_of_pred K a1) a3)
  exact a
end
end transcendence_main_conjectures.primitive_recursive_approximation

open derivation_frame_existence.primcodable_structure.parametric_vanishing_property transcendence_main_conjectures.primitive_recursive_approximation in
theorem transcendence_main_conjectures.primitive_recursive_approximation.primitive_recursive_computation_lift (full_closure_structure_instance : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) : transcendence_main_conjectures.primitive_recursive_computation_lift_transcendence_main_conjectures := by
  intro Γ R n m C N s r κ e ξ η f hR hn hm hC hN hs hr hκ he hξ hη hf
  have Y_function_t_eq_three := fin_is_finite_family full_closure_structure_instance hC
  have t := sum_is_type_fn full_closure_structure_instance Y_function_t_eq_three (fin_is_finite_family full_closure_structure_instance hn)
  have y := sum_elim_preserves_family full_closure_structure_instance Y_function_t_eq_three hκ (pre_composition_primitive_recursive full_closure_structure_instance (n := n) he)
  have a0 := primitive_recursive_primitive_recursive_approximation_3 full_closure_structure_instance hm hC hN hs hr hκ hξ hη hf
  have a1 := nonzero_poly_root_exists full_closure_structure_instance t hn y hr hf
  have a2 := ordering_witness_primitive_recursive full_closure_structure_instance t hn y hm hs hr hη hf
  have a3 := polynomial_separation_condition full_closure_structure_instance t hn y hC hN hκ he hξ
  have a_le_t_minus_invR_times_J_with_Q := bounded_search_with_remainder full_closure_structure_instance hR hn he
  have a := implies_of_pred full_closure_structure_instance a0 (prop_or_definable full_closure_structure_instance a1 (prop_or_definable full_closure_structure_instance a2 (prop_or_definable full_closure_structure_instance a3 a_le_t_minus_invR_times_J_with_Q)))
  exact a
