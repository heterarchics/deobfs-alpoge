import Proofs.bounded_degree_transcendence
import Proofs.primitive_recursive_approximation_2
import Proofs.packed_recurrence
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.reduction_mod_ideal_transfer
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms derivation_frame_existence.primcodable_structure.parametric_vanishing_property transcendence_main_conjectures.primitive_recursive_approximation
open derivation_frame_existence.primcodable_structure (scaled_val_at_bound polynomial_data_structure)
open derivation_frame_existence.primcodable_structure.quadratic_form_integral_limit (primrec_composition_preserves_relation pm)
def s_unit_equation_bound {s r : ℕ} (n : ℕ) (y : Fin n → ℂ) (u v : Fin s ⊕ Fin r → ℂ) : Prop :=
  (∃ a : Fin n → ℂ, (∀ l, polynomial_data_structure n y (a l)) ∧ ∀ o, scaled_val_at_bound n (Sum.elim a u) (v o) ∧ scaled_val_at_bound n (Sum.elim a v) (u o)) ∧ (u = v ∨ ∃ P, main_construction_polynomial_degree_height_tower n y P ∧ eval u P = 0 ∧ eval v P ≠ 0)
def galois_sum_bound {N s r : ℕ} (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) (i : ℕ) : Prop :=
  ¬ graded_data_structure m (mod_index C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, main_construction_polynomial_degree_height_tower n (pre e n) A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, polynomially_bounded_transcendence_valuation_bounds n (pre e n) (η i) m (f i o)) ∨
    ∃ j ≤ n, j ≠ i ∧ s_unit_equation_bound n (pre e n) (η i) (η j)
section
variable {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {n m C N s r i : Γ.α → ℕ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, ℕ → Fin (s a) ⊕ Fin (r a) → ℂ} {f : ∀ a, ℕ → Option (Fin (r a)) → ℂ} (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure)
include K
theorem relation_preserved_under_construction_algebraic_independence_predicate {y : ∀ a, Fin (n a) → ℂ} {u v : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} (hn : prime_ideal_with_homogeneous_conditions Γ n) (hs : prime_ideal_with_homogeneous_conditions Γ s) (hr : prime_ideal_with_homogeneous_conditions Γ r) (hy : vec_2 Γ y) (hu : vec_2 Γ u) (ratio_le_sum_cross : vec_2 Γ v) :
    formula_in_context Γ fun a => s_unit_equation_bound (n a) (y a) (u a) (v a) := by
  have implies_real_condition := fin_is_finite_family K hn
  have ye := sum_is_type_fn K (fin_is_finite_family K hs) (fin_is_finite_family K hr)
  have a1 := function_existence_transfer K implies_real_condition (Φ := fun a c => (∀ l, polynomial_data_structure (n a) (y a) (c l)) ∧ ∀ o, scaled_val_at_bound (n a) (Sum.elim c (u a)) (v a o) ∧ scaled_val_at_bound (n a) (Sum.elim c (v a)) (u a o)) fun Δ σ μ c hc => by
    have n₁ := natural_transform_pullback_morphism K μ hn
    have t₁ := index_family_pullback_morphism K μ implies_real_condition
    have t₂ := index_family_pullback_morphism K μ ye
    have y₁ := element_family_pullback_morphism K μ hy
    have u₁ := element_family_pullback_morphism K μ hu
    have v₁ := element_family_pullback_morphism K μ ratio_le_sum_cross
    have box_power := analytic_property_primitive_recursive_approximation_2 K t₁ t₁ n₁ y₁ hc
    have box_scalar_multiple := analytic_property_primitive_recursive_approximation_3 K (sum_is_type_fn K t₁ t₂) t₂ n₁ (sum_elim_preserves_family K t₁ hc u₁) v₁
    have card_le_two_pow_threshold := analytic_property_primitive_recursive_approximation_3 K (sum_is_type_fn K t₁ t₂) t₂ n₁ (sum_elim_preserves_family K t₁ hc v₁) u₁
    have b := and_of_pred K box_power (and_of_pred K box_scalar_multiple card_le_two_pow_threshold)
    exact pred_iff_subst b fun _ => and_congr_right' forall_and.symm
  have a2 := pointwise_eq_of_family_eq K ye hu ratio_le_sum_cross
  have a3 := transfer_property_primitive_recursive_approximation K implies_real_condition ye hn hy (Φ := fun a P => eval (u a) P = 0 ∧ eval (v a) P ≠ 0) fun Δ σ μ P hP => by
    have t₂ := index_family_pullback_morphism K μ ye
    have u₁ := element_family_pullback_morphism K μ hu
    have v₁ := element_family_pullback_morphism K μ ratio_le_sum_cross
    have b := and_of_pred K (poly_size_bound K (definable_eval_complex K t₂ hP u₁)) (not_of_pred K (poly_size_bound K (definable_eval_complex K t₂ hP v₁)))
    exact b
  have a := and_of_pred K a1 (prop_or_definable K a2 a3)
  exact a
theorem eval_compose_with_constructor (he : vec_2 Γ e) (hi : prime_ideal_with_homogeneous_conditions Γ i) : vec_2 Γ fun a => mod_index (C a) (e a) (i a) :=
  analytic_definable_of_substitution K (x := fun a => mod_index (C a) (e a) (i a)) fun Δ σ μ l hl => by
    have l' : prime_ideal_with_homogeneous_conditions Δ fun z => (l z).1 := (fin_val_definable_iff K (n := fun z => C (σ z))).1 hl
    have p := pair_of_primity_sequences K (natural_transform_pullback_morphism K μ hi) l'
    have a := compose_finite_morphism_finite_family K μ he p
    exact a
variable (hn : prime_ideal_with_homogeneous_conditions Γ n) (hm : prime_ideal_with_homogeneous_conditions Γ m) (hC : prime_ideal_with_homogeneous_conditions Γ C) (hN : prime_ideal_with_homogeneous_conditions Γ N) (hs : prime_ideal_with_homogeneous_conditions Γ s) (hr : prime_ideal_with_homogeneous_conditions Γ r) (he : vec_2 Γ e) (hξ : vec_2 Γ ξ) (hη : matrix_weighted_bound_property Γ η) (hf : matrix_weighted_bound_property Γ f)
include hn hm hC hN hs hr he hξ hη hf
theorem eval_with_extra_arg_preserves_predicate (hi : prime_ideal_with_homogeneous_conditions Γ i) : formula_in_context Γ fun a => galois_sum_bound (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) (i a) := by
  have t := fin_is_finite_family K hn
  have y := pre_composition_primitive_recursive K (n := n) he
  have u := analytic_eval_definable K hη hi
  have g := analytic_eval_definable K hf hi
  have a0 := not_of_pred K (primitive_recursive_primitive_recursive_approximation_3 K hm hC hN hs hr (eval_compose_with_constructor K he hi) hξ u g)
  have a1 := nonzero_poly_root_exists K t hn y hr g
  have a2 := ordering_witness_primitive_recursive K t hn y hm hs hr u g
  have a3 := bounded_nat_existence_transfer K hn (Φ := fun a j => j ≠ i a ∧ s_unit_equation_bound (n a) (pre (e a) (n a)) (η a (i a)) (η a j)) fun Δ σ μ j hj => by
    have i₁ := natural_transform_pullback_morphism K μ hi
    have y₁ := element_family_pullback_morphism K μ y
    have u₁ := element_family_pullback_morphism K μ u
    have η₁ := analytic_substitution K μ hη
    have v₁ := analytic_eval_definable K η₁ hj
    have box_power := not_of_pred K (definable_index_eq K hj i₁)
    have box_scalar_multiple := relation_preserved_under_construction_algebraic_independence_predicate K (natural_transform_pullback_morphism K μ hn) (natural_transform_pullback_morphism K μ hs) (natural_transform_pullback_morphism K μ hr) y₁ u₁ v₁
    have b := and_of_pred K box_power box_scalar_multiple
    exact b
  have a := prop_or_definable K a0 (prop_or_definable K a1 (prop_or_definable K a2 a3))
  exact a
theorem eval_base_case : formula_in_context Γ fun a => bad_index_condition (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) := by
  have a := bounded_nat_existence_transfer K hn (Φ := fun a i => galois_sum_bound (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) i) fun Δ σ μ i hi => by
    have e₁ := element_family_pullback_morphism K μ he
    have ξ₁ := element_family_pullback_morphism K μ hξ
    have η₁ := analytic_substitution K μ hη
    have f₁ := analytic_substitution K μ hf
    have b := eval_with_extra_arg_preserves_predicate K (natural_transform_pullback_morphism K μ hn) (natural_transform_pullback_morphism K μ hm) (natural_transform_pullback_morphism K μ hC) (natural_transform_pullback_morphism K μ hN) (natural_transform_pullback_morphism K μ hs) (natural_transform_pullback_morphism K μ hr) e₁ ξ₁ η₁ f₁ hi
    exact b
  exact a
end
def multivariate_predicate_unpacked (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  bad_index_condition n m C (arr_2 0 t ℕ) (arr_2 1 t (Fin N)) (Function.curry (arr_2 2 t (ℕ × (Fin s ⊕ Fin r)))) (Function.curry (arr_2 3 t (ℕ × Option (Fin r))))
def Sc (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  multivariate_predicate_unpacked c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem Sc_paired_eq_unpacked (m C N s r : ℕ) : Sc (m.pair (C.pair (N.pair (s.pair r)))) = multivariate_predicate_unpacked m C N s r := by
  simp only [Sc, Nat.unpair_pair]
theorem eval_multivariate_predicate (K : full_closure_structure) (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {n m C N s r : Γ.α → ℕ} (hn : prime_ideal_with_homogeneous_conditions Γ n) (hm : prime_ideal_with_homogeneous_conditions Γ m) (hC : prime_ideal_with_homogeneous_conditions Γ C) (hN : prime_ideal_with_homogeneous_conditions Γ N) (hs : prime_ideal_with_homogeneous_conditions Γ s) (hr : prime_ideal_with_homogeneous_conditions Γ r) :
    formula_in_context Γ fun a => multivariate_predicate_unpacked (m a) (C a) (N a) (s a) (r a) (Γ.arr a) (n a) := by
  have v2 : matrix_weighted_bound_property Γ fun a => Function.curry (arr_2 2 (Γ.arr a) (ℕ × (Fin (s a) ⊕ Fin (r a)))) := array_seq_extract K Γ 2 fun a => ℕ × (Fin (s a) ⊕ Fin (r a))
  have v3 : matrix_weighted_bound_property Γ fun a => Function.curry (arr_2 3 (Γ.arr a) (ℕ × Option (Fin (r a)))) := array_seq_extract K Γ 3 fun a => ℕ × Option (Fin (r a))
  have a := eval_base_case K hn hm hC hN hs hr (array_seq_extract K Γ 0 fun _ => ℕ) (array_seq_extract K Γ 1 fun a => Fin (N a)) v2 v3
  exact a
theorem eval_Sc_predicate (K : full_closure_structure) (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {c n : Γ.α → ℕ} (hc : prime_ideal_with_homogeneous_conditions Γ c) (hn : prime_ideal_with_homogeneous_conditions Γ n) : formula_in_context Γ fun a => Sc (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have primrec_snd_unpair : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := primrec_composition_preserves_relation primrec_snd_unpair hc
  have c2 := primrec_composition_preserves_relation primrec_snd_unpair c1
  have matrix_divisibility_implies_subspace_preservation := primrec_composition_preserves_relation primrec_snd_unpair c2
  have a := eval_multivariate_predicate K Γ hn (primrec_composition_preserves_relation u1 hc) (primrec_composition_preserves_relation u1 c1) (primrec_composition_preserves_relation u1 c2) (primrec_composition_preserves_relation u1 matrix_divisibility_implies_subspace_preservation) (primrec_composition_preserves_relation primrec_snd_unpair matrix_divisibility_implies_subspace_preservation)
  exact a
theorem main_result_full_closure (log : arithmetical_definability.construction_data_bounded_families_cusp_forms.godel_class_exists) (full_closure_structure_instance : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) (bounded_minimization_computable_bounded_minimization : arithmetical_definability.construction_data_bounded_families_cusp_forms.bounded_minimization_computable_godel_encoding_and_encodability) : transcendence_main_conjectures.existence_implies_bounded := by
  intro transition_matrix_entry
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : prime_ideal_with_homogeneous_conditions (((top L).index_reindexing_map fun _ => ℕ).index_reindexing_map fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := eval_Sc_predicate full_closure_structure_instance _ k (full_closure_structure_instance.mor ((top L).index_reindexing_map fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (full_closure_structure_instance.bdd ((top L).index_reindexing_map fun _ => ℕ) (fun _ => Unit) (full_closure_structure_instance.bprime_vanishes_on_shifted_rep _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (full_closure_structure_instance.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Sc z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, multivariate_predicate_unpacked m C N s r t n := fun m C N s r t => transition_matrix_entry m C N s r _ _ _ _
  obtain ⟨G, c, h⟩ := bounded_minimization_computable_bounded_minimization L (fun a M => ∃ b ≤ M, Sc a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r e ξ η v l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, kronecker_delta_index, period_matrix_col0, period_matrix_col1, third_moment_residual⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend has_injective_code.cd e 0 ∧ W 1 = Function.extend has_injective_code.cd ξ 0 ∧ W 2 = Function.extend has_injective_code.cd (Function.uncurry η) 0 ∧
      W 3 = Function.extend has_injective_code.cd (Function.uncurry v) 0 :=
    ⟨fun j => [Function.extend has_injective_code.cd e 0, Function.extend has_injective_code.cd ξ 0, Function.extend has_injective_code.cd (Function.uncurry η) 0, Function.extend has_injective_code.cd (Function.uncurry v) 0].getD j 0,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : Sc (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [Sc_paired_eq_unpacked, multivariate_predicate_unpacked, seq_extract_extend W 0 e kronecker_delta_index, seq_extract_extend W 1 ξ period_matrix_col0, seq_extract_extend W 2 _ period_matrix_col1, seq_extract_extend W 3 _ third_moment_residual, Function.curry_uncurry, Function.curry_uncurry] at q'
  exact ⟨b, lb, q'⟩
end transcendence_main_conjectures.reduction_mod_ideal_transfer
