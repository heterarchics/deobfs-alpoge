module

public import Proofs.bounded_approximation_arrays_5
public import Proofs.bounded_approximation_arrays_2
public import Proofs.discrepancy_monotonicity
import Proofs.bounded_approx_complexity
import Proofs.commutation_involution
import Proofs.bit_complexity_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def polynomial_method_existence {l} (𝓜 : decision_tree_structure l) (P : approx_params) (k σ₁ a I n : ℕ) {auxiliary_structure_hypotheses_transcendence_flatness_framework : Type} [Fintype auxiliary_structure_hypotheses_transcendence_flatness_framework]
    (f : (auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) → p_adic_condition) : Prop :=
  ∃ (R X Λ C structure_main_conditions : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C)
    (_ : Fintype structure_main_conditions)
    (st : X → Λ → (R → F) → Option (Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)))
    (op : X → C → (R → F) → (Λ → boolean_formula l) → p_adic_condition)
    (scaled_ker_projection : R → Option (ℕ × Bool)) (V : (R → F) → (auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) → p_adic_condition), main_data_structure_sieve_bilinear_intersection_axioms_2 P k f scaled_ker_projection V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card structure_main_conditions ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, computable_with_card_bound (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, computable_with_card_bound (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.shift_le_x Λ (op v c κ)) ∧
    (∀ κ, good_function_structure_probabilistic_independence_bounds σ₁ scaled_ker_projection κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : structure_main_conditions → boolean_formula l,
      lift_equiv (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → boolean_formula l, lift_equiv (∀ i, truncation_cone_approximation (Sum.elim x fun t => y t.1) (st v i κ) (w i)) *
        ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop :=
  ∀ (vector_entries_in_subring V : Val) (D i₀ l s I : ℕ) (p : parameter_tuple_circuit_complexity_encoding), 0 < D → vector_entries_in_subring.Le V → vector_entries_in_subring.base_change_data D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I →
      vector_entries_in_subring.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @exists_bounded_array V D j p l s ∧ @exists_group_bounded_array V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : decision_tree_structure l, card 𝓜.decomposition_data_weight_decomposition_proximity ≤ card (@circuit_element vector_entries_in_subring) + a * I ∧ (∀ k, card (𝓜.is_compatible_galois_descent_and_valuation_bounds k) ≤ vector_entries_in_subring.a + a) ∧
      (∀ k, @matrix_transform_vanishing V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (Pl : Type) [Fintype Pl] (P : approx_params),
        1 ≤ y →
        card Pl ≤ y → n = (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ T' → (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.period_domain_seminorm_axiom_bundle.D → P.i₀ = i₀ → P.period_domain_seminorm_axiom_bundle.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.period_domain_seminorm_axiom_bundle.s ≤ P.h →
        p.parameter_constraints_modular_lift_approximations P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (bool_vec T → Pl → F) → p_adic_condition, @expressible_by_small_shifted_circuit vector_entries_in_subring _ _ y f → polynomial_method_existence 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × bool_vec T' → boolean_formula l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma valuation_extension_lemma_bounded_approximation_arrays {p : approx_params} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → p_adic_condition}
    {scaled_ker_projection : R → Option (ℕ × Bool)} {V : (R → F) → X → p_adic_condition} (H : main_data_structure_sieve_bilinear_intersection_axioms_2 p k f scaled_ker_projection V)
    (he : ∀ κ x, central_idempotent_structure 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.period_domain_seminorm_axiom_bundle.Flat p.i₀ (p.i₀ + (k + k')) p.h) : main_data_structure_sieve_bilinear_intersection_axioms_2 p (k + k') f scaled_ker_projection V := by
  induction k' with
  | zero => exact H
  | succ k' ih =>
    exact (ih (hF.sub_2 le_rfl (by omega) (by omega))).entropy_weight (hF.sub_2 le_rfl (by omega) (by omega))
      fun κ x => (he κ x).mono le_rfl (by omega)

private lemma core_existence_from_parameters {l D₀ monomial_to_poly z k k' km σ₁ degree_param_2 nR N K param_b_n_k_product s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : decision_tree_structure l}
    {vector_entries_in_subring : Val}
    {h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring} {auxiliary_structure_hypotheses_transcendence_flatness_framework D : Type} [Fintype auxiliary_structure_hypotheses_transcendence_flatness_framework] [Fintype D] {Γ : growth_data_sorting_network_permutation_bounds (Fin z) z} {P : approx_params}
    {p : parameter_tuple_circuit_complexity_encoding}
    {f : (auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) → p_adic_condition}
    (H : integer_matrix_properties ⟨make_model_from_predicate h D₀ monomial_to_poly, auxiliary_structure_hypotheses_transcendence_flatness_framework, z, Γ, P, p, k, km, σ₁, degree_param_2, f⟩ 0 D nR N K param_b_n_k_product s (B / 2 ^ I)
      ((B' / 2 ^ I) ^ 2))
    (hF : P.period_domain_seminorm_axiom_bundle.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n)
    (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I))
    (h5 : N + 4 * B' ≤ a * I * n)
    (reduction_coordinate_height_dichotomy : 2 * B' ≤ a * n) : polynomial_method_existence 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, hX, -, ⟨R, Λ, _, _, cl, m, scaled_ker_projection, V, hR, h_sigma_7,
    ⟨C, _, st, op, hΛ, hC, hst, base_result_concludes_main_package, h_extra_24, hN, h_exists_u_2, hV⟩, hm, -, hΨ⟩, h_main_package⟩ := H
  have log_height_upper_bound_height_bounds_and_monotonicity : Γ.weight_function_sieve_bilinear_intersection_axioms 0 = Γ.S + 1 := by simp [growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]
  rw [log_height_upper_bound_height_bounds_and_monotonicity] at hΛ hC
  rw [le_div_iff₀ (by positivity)] at hX
  have hX2 : 2 ^ I * card X ≤ B := by exact_mod_cast (by linarith : (2 ^ I * card X : ℝ) ≤ B)
  have hs0 : Γ.weight_function_sieve_bilinear_intersection_axioms 0 ≤ 2 ^ (a * I) := by omega
  have hz2 : z ^ 2 ≤ 2 ^ (a * I) := by omega
  have he : ∀ κ x, central_idempotent_structure 0 (P.i₀ + k) (V κ x) := fun κ x => by
    rw [hV]
    exact central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun a _ => (central_idempotent_structure.height_prod_le fun v _ => (is_sign_type_value.lift_equiv _).term_soudpy.mul
      (central_idempotent_structure.height_prod_le fun j _ => (show bounded_module_condition_bounded_approximation_arrays 𝓜 D₀ monomial_to_poly _ _ _ from h_extra_24 v j κ).2.1 _)).mul (is_sign_type_value.lift_equiv _).term_soudpy
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance,
      inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => transition_step_involution.transition_step π (m · · κ) (st · · κ) v i,
    fun v c κ => transition_step_involution.commutation_relation_construction π cl (m · · κ) (op · · κ) v c, scaled_ker_projection, V, valuation_extension_lemma_bounded_approximation_arrays h_sigma_7 he k' hF,
    hR.trans h1,
    by simpa using (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hX2))).trans h2, hX2.trans h3,
    by simp; omega, by simp; omega, ?_, ?_, ?_, ?_, fun κ o => transition_step_involution.lift_unique_preimage_to_sum _ _ _ (h_exists_u_2 κ o),
    fun κ t => transition_step_involution.step_unique_or_absent _ _ _ t, fun κ x => (hV κ x).trans (transition_step_involution.tensor_table_evaluate ..)⟩
  · rintro v (i | i)
    exacts [((hst v i).map fun o => o.map (·.map Sum.inl)).extend_to_power_of_two hs0 hs0,
      ((hm i.1 _).map (transition_step_involution.step_function_transition_step_involution π auxiliary_structure_hypotheses_transcendence_flatness_framework v i)).extend_to_power_of_two hz2 hs0]
  · rintro v (j | i)
    exacts [((base_result_concludes_main_package v j).map fun g (w : Λ ⊕ D × Bool × Fin z → boolean_formula l) => g (w ∘ Sum.inl)).extend_to_power_of_two hs0 hs0,
        ((hm i.1 _).map (transition_step_involution.bounded_indicator_function cl (boolean_formula l) i)).extend_to_power_of_two hz2 hs0]
  · rintro v (j | i) κ
    exacts [(bounded_module_condition_bounded_approximation_arrays.project_all (show bounded_module_condition_bounded_approximation_arrays 𝓜 D₀ monomial_to_poly _ _ _ from h_extra_24 v j κ)
      fun i => some (Sum.inl i : Λ ⊕ D × Bool × Fin z)).1, by
      show transition_step_involution.bounded_indicator_function cl (boolean_formula l) i _ = 1 ∨ 𝓜.shift_le_x _ (transition_step_involution.bounded_indicator_function cl (boolean_formula l) i _)
      unfold transition_step_involution.bounded_indicator_function; split_ifs
      exacts [(bounded_module_condition_bounded_approximation_arrays.eq (D := 0) (monomial_to_poly := 0) (i := 0) h _ _).1, .inl rfl]]
  · intro κ hκ
    have hl := cauchy_schwarz_m_bound (hΨ κ hκ) h_main_package
    have c1 := transition_step_involution.B_bound (z := z) π cl (m · · κ) (st · · κ) (op · · κ)
    have c2 := transition_step_involution.nested_some_count_bound (z := z) π (m · · κ) (st · · κ)
    rw [eq_card, eq_card] at c1
    rw [eq_card] at c2
    refine ⟨(c1.trans (Nat.add_le_add (hN κ hκ) (Nat.mul_le_mul_left 4
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hl)))).trans h5, ?_⟩
    convert (Nat.mul_le_mul_left (2 ^ I) c2).trans
      (by rw [mul_left_comm]; omega : 2 ^ I * (2 * ∑ k, ∑ o, m k o κ) ≤ a * n)

private lemma finsupp_from_box {hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ}
    (hD : 4 ≤ card D)
    (h : weight_data_structure_analytic_structural_axioms hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a)
    (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : decision_tree_structure l} {vector_entries_in_subring : Val} (hM : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring) {p : parameter_tuple_circuit_complexity_encoding} {P : approx_params}
    (hV : vector_entries_in_subring.base_change_data P.period_domain_seminorm_axiom_bundle.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : vector_entries_in_subring.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (make_model_from_predicate hM P.period_domain_seminorm_axiom_bundle.D (2 * s)) p j)
    {T' T y n σ₁ : ℕ}
    (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ T') (hT : (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T')
    (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.period_domain_seminorm_axiom_bundle.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.period_domain_seminorm_axiom_bundle.s ≤ P.h)
    (hp : p.parameter_constraints_modular_lift_approximations P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (bool_vec T → Pl → F) → p_adic_condition}
    (hφ : @expressible_by_small_shifted_circuit vector_entries_in_subring _ _ y φ) :
    polynomial_method_existence 𝓜 P ((e + 1) * I) σ₁ a I n
      fun x : Pl × bool_vec T' → boolean_formula l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  have S := sequence_selector_def (d := card D) hI a1
  generalize 2 ^ ((c + 3) * I) = z at S
  haveI : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hY⟩ := jacobian_u_bound_exp (α := vector_entries_in_subring.a + 3) a3 (by omega) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have f1 : c * I * B * z ≤ 2 ^ (a * I) * n := by rw [hB]; linarith [Nat.mul_le_mul_right n S.index]
  have f2 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.cells]
  have l_fixes_vector_c : c * 2 ^ I * (z * σ₁) ≤ B := by
    rw [hB]; linarith [Nat.mul_le_mul_right σ₁ S.count_below_r, Nat.mul_le_mul_right (2 * n) hD]
  have bracket_mul_vec_commute_phi : card D * (B * z) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.tags]
  have main_implication_one_holds_number_theoretic_transfer : (5 * c + 1) * B ≤ a * n := by rw [hB]; linarith [Nat.mul_le_mul_right n a2]
  obtain ⟨Γ, hΓ, H⟩ := h I (pack_struct_constructor hM P.period_domain_seminorm_axiom_bundle.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _)
    _ _ _ _ _ _
    ⟨rfl, hF, hc, hp⟩ hg (show 0 + e * I ≤ (e + 1) * I by rw [Nat.succ_mul]; omega) (S.load _ hα) hY
    ((zero_add _).trans_le f1) f2 l_fixes_vector_c (main_complexity_theorem_bounded_approximation_arrays hM (by omega) (hα.trans S.arity) hV hD ε hy hP hφ
      (by rw [hB, hn]))
  rw [← Nat.cast_mul] at H
  have key : B + c * I * B + 4 * (c * B) ≤ (5 * c + 1) * B * I := by
    obtain ⟨I', rfl⟩ : ∃ I', I = I' + 1 := ⟨I - 1, by omega⟩
    linarith [Nat.zero_le (c * I' * B), Nat.zero_le (I' * B)]
  rw [show (e + 1) * I = 0 + e * I + I by ring] at hF ⊢
  exact core_existence_from_parameters (h := hM) (z := z) (k' := I) (B' := c * B) H hF ((zero_add _).trans_le f1) bracket_mul_vec_commute_phi
    (by linarith [Nat.zero_le (c * B)])
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hΓ _) _) _).trans S.last)
    (key.trans (by linarith [Nat.mul_le_mul_right I main_implication_one_holds_number_theoretic_transfer])) (by linarith [Nat.zero_le (c * B)])

theorem index_type_constructor (hR : main_existence_bounded_approximation_arrays) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G]
    (fl : G → Equiv.Perm (bool_vec k)) (β ld : ℕ),
    0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, hk⟩ := hR C
  refine ⟨n, k₀, fun k hk₀ G _ fl β ld hG h_gap_strict hβ h_log_nonneg_24 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, hS⟩ := hk k hk₀ G fl β ld hG h_gap_strict hβ h_log_nonneg_24
  refine ⟨(c + 3) * (2 * c + 2 * card D + 20) + (5 * c + 1) * (card D * 2) + (c + f) +
      (e + 1) * (16 + 3 * card (bool_vec k) ^ 2) +
      (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (bool_vec k)))),
    e + 1, Nat.one_le_iff_ne_zero.2 (by positivity), by omega, ?_⟩
  intro vector_entries_in_subring V D₀ i₀ l s I p h_eventually_4 hle v_continuous_on hs hI hα hg
  obtain ⟨𝓜, hM, h1, h2, h3, h4⟩ := exists_bounded_assignment fl β ld h_eventually_4 hle hs hg
  refine ⟨𝓜, h1.trans (Nat.add_le_add_left ?_ _), fun k => (h2 k).trans (by omega), h3, ?_⟩
  · rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (by omega)
  intro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ h_divisor hi hF hc hp φ hφ
  subst hi
  exact finsupp_from_box hD hS (by omega) (by omega) (by omega) hM
    (fun t => ⟨(v_continuous_on t).1, (v_continuous_on t).2.1, fun v => ((v_continuous_on t).2.2 v).trans (by exact_mod_cast h_divisor)⟩)
    hs hI hα
    (h4 _ h_divisor) ε hy hP hn hT hσ hF hc hp hφ

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
