module

public import Proofs.permutation_state_encoding
public import Proofs.bounded_approximation_arrays_5

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ monomial_to_poly km σ₁ degree_param_2 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : decision_tree_structure l} {vector_entries_in_subring : Val}
  {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev pack_struct_constructor (h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring) (D₀ monomial_to_poly z : ℕ) [Fact (2 ≤ z)] (P : approx_params) (p : parameter_tuple_circuit_complexity_encoding) (km σ₁ degree_param_2 : ℕ)
    {auxiliary_structure_hypotheses_transcendence_flatness_framework : Type} [Fintype auxiliary_structure_hypotheses_transcendence_flatness_framework] (f : (auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) → p_adic_condition) : augmented_filter_structure :=
  ⟨make_model_from_predicate h D₀ monomial_to_poly, auxiliary_structure_hypotheses_transcendence_flatness_framework, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, degree_param_2, f⟩

def state_type_bounded_approximation_arrays.graph_is_open {A : Type} (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (arg : C → A → bool_vec T × (Pl ⊕ U))
    (φ : C → (A → F) → p_adic_condition) (t₀ : A) : state_type_bounded_approximation_arrays C A Pl U → Bool → (Option A → boolean_formula l) → p_adic_condition
  | .inl c, false => fun a => lift_equiv (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then
      fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma state_type_bounded_approximation_arrays.pair_product_decomposition {A : Type} [Fintype A] (ε : bool_vec T' × bool_vec l ≃+ bool_vec T)
    (arg : C → A → bool_vec T × (Pl ⊕ U)) (φ : C → (A → F) → p_adic_condition) (t₀ : A)
    (a : state_type_bounded_approximation_arrays C A Pl U × bool_vec T' → Option A → boolean_formula l) :
    ∏ v, ∏ b, state_type_bounded_approximation_arrays.graph_is_open ε arg φ t₀ v.1 b (a v) =
      lift_equiv (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, state_type_bounded_approximation_arrays.graph_is_open, prod_ite_eq',
    mem_univ, if_true, ite_apply, Pi.one_apply, prod_const_one, mul_one, prod_mul_distrib, indicator_prod_eq_forall]
  rw [mul_comm]
  exact congrArg₂ _ (prop_to_field_indicator_iff ⟨fun h c t g => h g (c, t), fun h g matrix_entry_bound_conjTranspose => h matrix_entry_bound_conjTranspose.1 matrix_entry_bound_conjTranspose.2 g⟩) rfl

lemma variable_index_type_cardinality : card (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring) = vector_entries_in_subring.a + 3 := by
  simp [is_compatible_galois_descent_and_valuation_bounds, add_comm]

lemma main_symmetry_bound (h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring) (hm : 2 * 2 ^ l ≤ monomial_to_poly) (ha : vector_entries_in_subring.a + 3 ≤ z) {P : approx_params} {p : parameter_tuple_circuit_complexity_encoding}
    (hV : vector_entries_in_subring.base_change_data D₀ 0 P.i₀) (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (arg : C → @is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring → bool_vec T × (Pl ⊕ U))
    (rel : C → @circuit_element vector_entries_in_subring) {f : (bool_vec T → Pl → F) → p_adic_condition}
    (hf : ∀ x, f x = ∑ u : bool_vec T → U → F, ∏ g, ∏ c, @circuit_element.ev vector_entries_in_subring (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (state_type_bounded_approximation_arrays C (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring) Pl U)} {ρ : Equiv.Perm (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring)}
    (s1 : ∀ p, state_type_bounded_approximation_arrays.extract_pl_or_u arg (σ p) = state_type_bounded_approximation_arrays.extract_pl_or_u arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) →
      ∀ p q, state_type_bounded_approximation_arrays.extract_pl_or_u arg q = state_type_bounded_approximation_arrays.extract_pl_or_u arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (hypothesis_structure_nonzero_weights : (Empty → F) → Prop)
    {f' : (Pl × bool_vec T' → boolean_formula l) → p_adic_condition}
    (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    good_tuple_structure_polynomial_representation_and_determinant_solvers (pack_struct_constructor h D₀ monomial_to_poly z P p km σ₁ degree_param_2 f') 0 (card (state_type_bounded_approximation_arrays C (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring) Pl U × bool_vec T') * (vector_entries_in_subring.a + 6))
      hypothesis_structure_nonzero_weights (fun _ => f')
      fun _ (a : state_type_bounded_approximation_arrays C (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring) Pl U × bool_vec T' → Option (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring) → boolean_formula l) =>
        lift_equiv ((∀ p g, a (p, g) none = a (σ p, g + (state_type_bounded_approximation_arrays.identity_lift_in_equivalence_class ε arg p - state_type_bounded_approximation_arrays.identity_lift_in_equivalence_class ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (state_type_bounded_approximation_arrays.compose_power_map ρ p, g) (some r)) := by
  have hz' := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => state_type_bounded_approximation_arrays.approx_star v i,
    fun v b _ => state_type_bounded_approximation_arrays.graph_is_open ε arg (fun c => (rel c).ev) (.inl 0) v.1 b,
    by simp [growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms, variable_index_type_cardinality]; omega, by simp [growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]; omega,
    fun _ _ => (main_hypotheses_bundle_automorphic_transfer_framework_2.const _).mono (by simp [growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]) zero_le',
    fun _ _ => (main_hypotheses_bundle_automorphic_transfer_framework_2.const _).mono (by simp [growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]) zero_le',
    ?_, ?_, fun _ o => state_type_bounded_approximation_arrays.unique_preimage_under_encoding o, ?_⟩
  · rintro ⟨c | p, g⟩ (_ | _) κ
    · exact bounded_module_condition_bounded_approximation_arrays.eq h _ _
    · dsimp only [state_type_bounded_approximation_arrays.graph_is_open]
      split_ifs
      · exact bounded_module_condition_bounded_approximation_arrays.bounded_factorial_instance h hV hm (rel c.1) some _
      · exact bounded_module_condition_bounded_approximation_arrays.one_2
    all_goals exact bounded_module_condition_bounded_approximation_arrays.one_2
  · intro κ _
    refine (sum_le_card_nsmul _ _ (vector_entries_in_subring.a + 6) fun v _ => ?_).trans (by rw [card_univ, smul_eq_mul])
    unfold count_in_set
    refine (Nat.add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    simp only [Fintype.card_option, Fintype.card_bool, variable_index_type_cardinality]
    omega
  · intro κ x
    simp only [hf', hf]
    rw [Fintype.sum_congr _ _ fun u => (state_type_bounded_approximation_arrays.product_reindexing_identity_state_evaluation_encoding_3 ε arg x (fun c => (rel c).ev) (.inl 0) u).symm,
      state_type_bounded_approximation_arrays.sum_over_consistent_maps_decomposition ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, (rel c).ev fun r =>
        a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [prod_mul_distrib, indicator_prod_eq_forall, state_type_bounded_approximation_arrays.pair_product_decomposition, ← mul_assoc, prop_to_field_indicator_mul, mul_right_comm, prop_to_field_indicator_mul]
    exact congrArg (· * _) (prop_to_field_indicator_iff ⟨fun h => ⟨⟨h.sat, h.own⟩, h.var, h.fac⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩)

lemma config_space_card_bound_bounded_approximation_arrays {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hU : card U ≤ y) (hC : card C ≤ y) : card (state_type_bounded_approximation_arrays C A Pl U) ≤ 2 * card A * y := by
  simp only [state_type_bounded_approximation_arrays, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith [mul_le_mul_of_nonneg_right hC (Nat.zero_le (card A)),
    mul_le_mul_of_nonneg_right hA (Nat.zero_le y)]

theorem main_complexity_theorem_bounded_approximation_arrays (h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring) (hm : 2 * 2 ^ l ≤ monomial_to_poly) (ha : vector_entries_in_subring.a + 3 ≤ z) {P : approx_params} {p : parameter_tuple_circuit_complexity_encoding}
    (hV : vector_entries_in_subring.base_change_data D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D)
    (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (bool_vec T → Pl → F) → p_adic_condition} (hf : @expressible_by_small_shifted_circuit vector_entries_in_subring _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ T'))) :
    integer_matrix_properties (pack_struct_constructor h D₀ monomial_to_poly z P p km σ₁ degree_param_2 fun x : Pl × bool_vec T' → boolean_formula l =>
                               f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (vector_entries_in_subring.a + 3) (2 * (vector_entries_in_subring.a + 3) * y) T' B (B ^ 2) := by
  subst hB
  obtain ⟨U, C, _, _, arg, rel, hU, hC, hf⟩ := hf
  obtain ⟨σ, s1, s2⟩ := perm_preserves_value_equality (state_type_bounded_approximation_arrays.extract_pl_or_u (Pl := Pl) arg)
  obtain ⟨ρ, r2⟩ := perm_constant_on_fibers (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (by simp; omega)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  let en : Fin (vector_entries_in_subring.a + 3) ≃ @is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring := (Fintype.equivFinOfCardEq variable_index_type_cardinality).symm
  have hX : card (state_type_bounded_approximation_arrays C (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring) Pl U) ≤ 2 * (vector_entries_in_subring.a + 3) * y := by
    have := config_space_card_bound_bounded_approximation_arrays (A := @is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring) (by rw [variable_index_type_cardinality]; omega) hy hP hU hC
    rwa [variable_index_type_cardinality] at this
  let π' := fun b : Bool => Equiv.prodShear (cond b (state_type_bounded_approximation_arrays.compose_power_map ρ) σ)
    fun p => Equiv.addRight (cond b 0 (state_type_bounded_approximation_arrays.identity_lift_in_equivalence_class ε arg p - state_type_bounded_approximation_arrays.identity_lift_in_equivalence_class ε arg (σ p)))
  let cell : Bool → Fin z → Option (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring) := fun b j =>
    cond b (if hj : j.1 < vector_entries_in_subring.a + 3 then some (en ⟨j, hj⟩) else none) none
  have hXB : card (state_type_bounded_approximation_arrays C (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring) Pl U × bool_vec T') * (vector_entries_in_subring.a + 3) ≤
      2 * ((vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod, show card (bool_vec T') = 2 ^ T' by simp]
    nlinarith [Nat.mul_le_mul_right (2 ^ T') hX]
  refine ⟨_, inferInstance, ⟨(.inr none, 0)⟩, fun k => π' (β k),
    card D * card (state_type_bounded_approximation_arrays C (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring) Pl U × bool_vec T') * ((vector_entries_in_subring.a + 3 : ℕ) : ℝ) ^ 2, ?_,
    ⟨_, inferInstance, Equiv.refl _, hX, fun k => perm_membership_equiv_decomp.2 ⟨_,
      fun p => cond (β k) 0 (state_type_bounded_approximation_arrays.identity_lift_in_equivalence_class ε arg p - state_type_bounded_approximation_arrays.identity_lift_in_equivalence_class ε arg (σ p)),
      fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@is_compatible_galois_descent_and_valuation_bounds vector_entries_in_subring), inferInstance, inferInstance, fun k _ => cell (β k),
      fun k _ _ => cond (β k) (vector_entries_in_subring.a + 3) 1, nofun, _, by simp, main_data_structure_sieve_bilinear_intersection_axioms_2.identity_2 _, ?_,
      fun _ _ => with_gamma_bound.const _,
      fun k _ _ => by show cond _ _ _ ≤ _; cases β k <;> simp, fun ω _ => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_mul_of_pos_right _ (by omega)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul_left _ hXB))
  · refine ((main_symmetry_bound h hm ha hV ε arg rel hf s1 s2 r2 _ fun _ => rfl).mono le_rfl ?_).congr
      fun ω a => prop_to_field_indicator_iff ?_
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2 ≤ card D by omega))
      nlinarith
    refine ⟨fun H => ⟨fun p g => ?_, fun p g r => ?_⟩, fun ⟨H1, H2⟩ k ⟨p, g⟩ j hj => ?_⟩
    · obtain ⟨k, hk⟩ := hβ false
      simpa [perm_cond_apply, hk, cell, π'] using H k (p, g) ⟨0, by show 0 < z; omega⟩ (by simp [hk])
    · obtain ⟨k, hk⟩ := hβ true
      simpa [perm_cond_apply, hk, cell, π', en] using
        H k (p, g) ⟨(en.symm r).1, by show _ < z; have := (en.symm r).2; omega⟩ (by simp [hk])
    · cases hk : β k
      · simpa [perm_cond_apply, hk, cell, π'] using H1 p g
      · simp only [hk, cond_true] at hj
        simpa [perm_cond_apply, hk, cell, π', hj] using H2 p g _
  · have : ∀ k, cond (β k) (vector_entries_in_subring.a + 3) 1 ≤ vector_entries_in_subring.a + 3 := fun k => by
      cases β k <;> simp
    exact (sum_le_sum fun k _ => sum_le_sum fun o _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (this k)) 2).trans (by simp [mul_assoc])
  · have := Nat.cast_le (α := ℝ).2
      (pow_le_pow_left₀ zero_le' (Nat.mul_le_mul_left (card D) hXB) 2)
    push_cast at this ⊢
    nlinarith [this]
end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
