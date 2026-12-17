module

public import Proofs.witt_vector_fixed_points
public import Proofs.bounded_approximation_arrays
public import Proofs.discriminant_count_monotone
import Proofs.complexity_bound_reduction
import Proofs.involution_transition
import Proofs.bit_complexity_bound

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def core_decomposition_property {l} (𝓜 : decision_tree_structure l) (P : approx_params) (k σ₁ a I n : ℕ) {option_bool_fin_pair_type : Type} [Fintype option_bool_fin_pair_type] (f : (option_bool_fin_pair_type → boolean_formula l) → nnreal_weighted_index) : Prop :=
  ∃ (R X Λ C option_bool_fin_sum_type : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C) (_ : Fintype option_bool_fin_sum_type)
    (st : X → Λ → (R → F) → Option (Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool))) (op : X → C → (R → F) → (Λ → boolean_formula l) → nnreal_weighted_index)
    (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (V : (R → F) → (option_bool_fin_pair_type → boolean_formula l) → nnreal_weighted_index), main_structure_main_estimates_and_descent P k f approximation_step_frobenius_approximation_convergence V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card option_bool_fin_sum_type ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, computable_with_card_bound (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, computable_with_card_bound (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.solution_point_data Λ (op v c κ)) ∧
    (∀ κ, good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : option_bool_fin_sum_type → boolean_formula l, is_unit_of_is_unit_submodule (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → boolean_formula l, is_unit_of_is_unit_submodule (∀ i, truncation_cone_approximation (Sum.elim x fun t => y t.1) (st v i κ) (w i)) * ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop :=
  ∀ (vector_entries_in_subring V : Val) (D i₀ l s I : ℕ) (p : parameter_tuple_circuit_complexity_encoding), 0 < D → vector_entries_in_subring.Le V → vector_entries_in_subring.valid_encoding_structure_conditional_midpoint_protocol D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I → vector_entries_in_subring.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @exists_bounded_array V D j p l s ∧ @exists_group_bounded_array V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : decision_tree_structure l, card 𝓜.bool_prod_fin_succ2 ≤ card (@circuit_element vector_entries_in_subring) + a * I ∧ (∀ k, card (𝓜.height_bound_number_field k) ≤ vector_entries_in_subring.a + a) ∧
      (∀ k, @matrix_transform_vanishing V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (Pl : Type) [Fintype Pl] (P : approx_params), 1 ≤ y →
        card Pl ≤ y → n = (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ T' → (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.dual_pair_separation.D → P.i₀ = i₀ → P.dual_pair_separation.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.dual_pair_separation.s ≤ P.h →
        p.tendsto_cubic_bound P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (bool_vec T → Pl → F) → nnreal_weighted_index, @expressible_by_small_shifted_circuit vector_entries_in_subring _ _ y f → core_decomposition_property 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × bool_vec T' → boolean_formula l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma extend_flat {p : approx_params} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → nnreal_weighted_index}
    {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {V : (R → F) → X → nnreal_weighted_index} (H : main_structure_main_estimates_and_descent p k f approximation_step_frobenius_approximation_convergence V) (he : ∀ κ x, support_in_range 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.dual_pair_separation.Flat p.i₀ (p.i₀ + (k + k')) p.h) : main_structure_main_estimates_and_descent p (k + k') f approximation_step_frobenius_approximation_convergence V := by
  induction k' with
  | zero => exact H
  | succ n ih =>
    exact (ih ⟨hF.1, hF.2.1, fun j h1 h2 => hF.2.2 j h1 (by omega)⟩).entropy_weight hF fun κ x => (he κ x).mono le_rfl (by omega)

private lemma core_conjunction {l D₀ deg_lex_monomial_order z k k' km σ₁ degree_param_2 nR N K param_b_n_k_product s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : decision_tree_structure l} {vector_entries_in_subring : Val}
    {h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring} {option_bool_fin_pair_type D : Type} [Fintype option_bool_fin_pair_type] [Fintype D] {Γ : valuation_system_axioms (Fin z) z} {P : approx_params} {p : parameter_tuple_circuit_complexity_encoding}
    {f : (option_bool_fin_pair_type → boolean_formula l) → nnreal_weighted_index}
    (H : integer_matrix_properties ⟨make_model_from_predicate h D₀ deg_lex_monomial_order, option_bool_fin_pair_type, z, Γ, P, p, k, km, σ₁, degree_param_2, f⟩ 0 D nR N K param_b_n_k_product s (B / 2 ^ I) ((B' / 2 ^ I) ^ 2))
    (hF : P.dual_pair_separation.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n) (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)) (h5 : N + 4 * B' ≤ a * I * n)
    (reduction_coordinate_height_dichotomy : 2 * B' ≤ a * n) : core_decomposition_property 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, a1, -, ⟨R, Λ, _, _, cl, m, approximation_step_frobenius_approximation_convergence, V, a2, hR, ⟨C, _, st, op, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold⟩,
    a3, -, a_le_t_minus_invR_times_J_with_Q⟩, ackermann_bound_by_A⟩ := H
  dsimp only at *
  have c0 : Γ.weight_function_sieve_bilinear_intersection_axioms 0 = Γ.S + 1 := by simp [valuation_system_axioms.weight_function_sieve_bilinear_intersection_axioms]
  have matrix_divisibility_implies_subspace_preservation : Γ.weight_function_sieve_bilinear_intersection_axioms 0 ≤ 2 ^ (a * I) := by omega
  have four_element_fin_vector : z ^ (0 + 2) ≤ 2 ^ (a * I) := le_of_add_le_right h4
  have c1 : 2 ^ I * card X ≤ B := by
    rw [le_div_iff₀' (by positivity)] at a1
    exact_mod_cast a1
  have c2 : ∀ κ, good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → 2 ^ I * ∑ k, ∑ o, m k o κ ≤ B' := fun κ hκ =>
    cauchy_schwarz_bound_bounded_approximation_arrays (a_le_t_minus_invR_times_J_with_Q κ hκ) (by exact_mod_cast ackermann_bound_by_A)
  have he : ∀ κ x, support_in_range 0 (P.i₀ + k) (V κ x) := fun κ x => h_bound_le_threshold κ x ▸ support_in_range.growth_bound_finset_sum fun a _ =>
    (support_in_range.finprod_2 fun v _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (support_in_range.finprod_2 fun j _ => (bound_le_two_pow_threshold v j κ).2.1 _)).mul (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => extended_structure_prop_extended_scheme_height_properties.transition_step π (m · · κ) (st · · κ) v i,
    fun v j κ => extended_structure_prop_extended_scheme_height_properties.commutation_relation_construction π cl (m · · κ) (op · · κ) v j, approximation_step_frobenius_approximation_convergence, V, extend_flat hR he k' hF, a2.trans h1, le_trans ?_ h2,
    c1.trans h3, by simp; omega, by simp; omega, ?_, ?_, ?_, fun κ hκ => ⟨?_, ?_⟩,
    fun κ o => extended_structure_prop_extended_scheme_height_properties.transition_left_unique_lift _ _ _ (p_adic_quotient_comp κ o), fun κ t => extended_structure_prop_extended_scheme_height_properties.transition_right_unique_or_empty .., fun κ x => (h_bound_le_threshold κ x).trans ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    gcongr
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans c1
  · rintro v (i | i)
    exacts [(computable_with_exp_bound.map (card_le_two_pow_threshold v i) (Option.map (·.map Sum.inl))).witness_extension matrix_divisibility_implies_subspace_preservation matrix_divisibility_implies_subspace_preservation,
      (computable_with_exp_bound.map (a3 ..) (extended_structure_prop_extended_scheme_height_properties.bounded_step_output π option_bool_fin_pair_type v i)).witness_extension four_element_fin_vector matrix_divisibility_implies_subspace_preservation]
  · rintro v (i | i)
    exacts [(computable_with_exp_bound.map (complex_expression_le_bound v i) fun f (w : _ ⊕ _ → _) => f fun i => w (.inl i)).witness_extension matrix_divisibility_implies_subspace_preservation matrix_divisibility_implies_subspace_preservation,
      (computable_with_exp_bound.map (a3 ..) (extended_structure_prop_extended_scheme_height_properties.bounded_indicator_function cl (boolean_formula l) i)).witness_extension four_element_fin_vector matrix_divisibility_implies_subspace_preservation]
  · rintro v (i | i) κ
    · exact ((bound_le_two_pow_threshold v i κ).reindex_chain fun j => some (Sum.inl j)).1
    · simp only [extended_structure_prop_extended_scheme_height_properties.commutation_relation_construction, extended_structure_prop_extended_scheme_height_properties.bounded_indicator_function, Sum.elim_inr]
      split_ifs
      exacts [(bounded_module_condition_bounded_approximation_arrays.eq (D := D₀) (deg_lex_monomial_order := deg_lex_monomial_order) (i := 0) h ..).1, .inl rfl]
  · have ceiling_quotient_formula := (Nat.le_mul_of_pos_left _ (by positivity)).trans (c2 κ hκ)
    have degree_formula_local_embedding_approximation := extended_structure_prop_extended_scheme_height_properties.count_scaled π cl (m · · κ) (st · · κ) (op · · κ)
    have unit_shift_lemma := poly_struct_invariance κ hκ
    rw [← eq_card, ← eq_card]
    exact degree_formula_local_embedding_approximation.trans (by omega)
  · rw [← eq_card]
    refine (Nat.mul_le_mul_left _ (extended_structure_prop_extended_scheme_height_properties.right_branch_count_bound π (m · · κ) (st · · κ))).trans ?_
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 (c2 κ hκ)).trans reduction_coordinate_height_dichotomy
  · exact extended_structure_prop_extended_scheme_height_properties.gen_element_of_index_schanuel_main_existence π cl (m · · κ) (st · · κ) (op · · κ) x

private lemma finsupp_from_box {hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ} (hD : 4 ≤ card D)
    (h : specialization_data_local_embedding_approximation hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a) (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : decision_tree_structure l} {vector_entries_in_subring : Val} (hM : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring) {p : parameter_tuple_circuit_complexity_encoding} {P : approx_params}
    (hV : vector_entries_in_subring.valid_encoding_structure_conditional_midpoint_protocol P.dual_pair_separation.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : vector_entries_in_subring.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (make_model_from_predicate hM P.dual_pair_separation.D (2 * s)) p j) {T' T y n σ₁ : ℕ}
    (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ T') (hT : (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.dual_pair_separation.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.dual_pair_separation.s ≤ P.h)
    (hp : p.tendsto_cubic_bound P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (bool_vec T → Pl → F) → nnreal_weighted_index} (hφ : @expressible_by_small_shifted_circuit vector_entries_in_subring _ _ y φ) :
    core_decomposition_property 𝓜 P ((e + 1) * I) σ₁ a I n fun x : Pl × bool_vec T' → boolean_formula l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  obtain ⟨z, S⟩ : ∃ z, approximation_condition_weighted_triple_approximation c (card D) a I z := ⟨_, sequence_selector_def hI a1⟩
  have : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hs'⟩ := lemma_nat_inequality a3 (Nat.le_add_left ..) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have scale : ∀ {t u}, t ≤ 2 ^ (a * I) → u = t * n → u ≤ 2 ^ (a * I) * n := fun h e =>
    e.trans_le (Nat.mul_le_mul_right _ h)
  have index_three : 0 + c * I * B * z ≤ 2 ^ (a * I) * n := scale S.index (by rw [hB]; ring)
  have exponential_size_bound : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := scale S.cells (by rw [hB]; ring)
  have product_le_exponential : c * 2 ^ I * (z * σ₁) ≤ B :=
    calc c * 2 ^ I * (z * σ₁) = c * 2 ^ I * z * σ₁ := by ring
      _ ≤ n := (Nat.mul_le_mul_right _ S.count_below_r).trans hσ
      _ ≤ B := by rw [hB]; nlinarith
  have card_le_two_pow_threshold : card D * (B * z) ≤ 2 ^ (a * I) * n := scale S.tags (by rw [hB]; ring)
  have eval2_hom_from_base : (e + 1) * I = 0 + e * I + I := by ring
  obtain ⟨Γ, hΓ, H⟩ := h I (make_problem_instance hM P.dual_pair_separation.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _) _ _ _ _ s' B
    ⟨rfl, hF, hc, hp⟩ hg (eval2_hom_from_base.ge.trans' (Nat.le_add_right ..)) (S.load _ hα) hs' index_three exponential_size_bound product_le_exponential
    (main_complexity_bound_theorem hM (Nat.mul_le_mul_left 2 hs) (hα.trans S.arity) hV hD ε hy hP hφ (hn ▸ hB))
  have complex_expression_le_bound : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I) := le_trans (by gcongr) S.last
  rw [← Nat.cast_mul] at H
  rw [eval2_hom_from_base] at hF ⊢
  have hB' : B = card D * 2 * n := by rw [hB]; ring
  refine core_conjunction (h := hM) H hF index_three card_le_two_pow_threshold ?_ complex_expression_le_bound ?_ ?_
  all_goals
    rw [hB']
    generalize card D * 2 = d at a2
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans a2)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a2))
    linarith [Nat.mul_le_mul_left (d * n) hI, Nat.mul_le_mul_left (c * (d * n)) hI]
  · refine le_trans ?_ (Nat.mul_le_mul_right _ a2)
    rw [mul_assoc, add_mul, mul_assoc]
    omega

theorem index_type_constructor (hR : local_unit_adjustment) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (bool_vec k))
    (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, h⟩ := hR C
  refine ⟨n, k₀, fun k hk G _ fl β ld g1 g2 galois_factor_multiplicative analytic_zeta_polynomial_dependence_result => ?_⟩
  obtain ⟨D, _, c, f, e, hD, h⟩ := h k hk G fl β ld g1 g2 galois_factor_multiplicative analytic_zeta_polynomial_dependence_result
  obtain ⟨a, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ : ∃ a, (c + 3) * (2 * c + 2 * card D + 20) ≤ a ∧ (5 * c + 1) * (card D * 2) ≤ a ∧
      c + f + 1 ≤ a ∧ (e + 1) * (16 + 3 * card (bool_vec k) ^ 2) ≤ a ∧
      16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (bool_vec k))) ≤ a := by
    have key : ∀ t₁ t₂ t₃ t₄ t₅ : ℕ, ∃ a, t₁ ≤ a ∧ t₂ ≤ a ∧ t₃ ≤ a ∧ t₄ ≤ a ∧ t₅ ≤ a := fun t₁ t₂ t₃ t₄ t₅ =>
      ⟨t₁ + t₂ + t₃ + t₄ + t₅, by omega⟩
    exact key ..
  refine ⟨a, e + 1, by omega, by omega, fun vector_entries_in_subring V D₀ i₀ l s I p h_eventually_2 hle hV hs hI hα hg => ?_⟩
  obtain ⟨𝓜, hM, m1, double_poly_map, implication_chain_7, galois_division_valuation⟩ := exists_reduced_psi fl β ld h_eventually_2 hle hs hg
  refine ⟨𝓜, m1.trans (Nat.add_le_add_left ?_ _), fun k => (double_poly_map k).trans (Nat.add_le_add_left ackermann_bound_by_A _), implication_chain_7, ?_⟩
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ a_le_t_minus_invR_times_J_with_Q
  rintro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ h_divisor_2 rfl hF hc hp φ hφ
  exact finsupp_from_box hD h a1 a2 (by omega) hM
    (fun t => ⟨(hV t).1, (hV t).2.1, fun v => ((hV t).2.2 v).trans (Nat.cast_le.2 h_divisor_2)⟩) hs hI hα (galois_division_valuation _ h_divisor_2) ε hy hP
    hn hT hσ hF hc hp hφ

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
