module

public import Proofs.injective_pair_sequences

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.valuation_subring_data_reduced_basis_valuation
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def main_arithmetic_geometry_results (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → fin_function_fin_equiv_combinatorics (fun t => c o (some t)) < B

lemma main_arithmetic_geometry_results.compose_choice {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : main_arithmetic_geometry_results B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : injective_on_some Ψ) : main_arithmetic_geometry_results B (compose_choice Ψ c) := fun p e => by
  obtain ⟨o, ho⟩ := lookup_success_implies_existence e
  rw [lookup_returns_input hΨ c ho] at e ⊢
  exact h o e

lemma card_invariant_under_equiv_solver_encoding_properties (σ : J ≃ J) (p : J → Prop) : count_ones (fun s => p (σ s)) = count_ones p :=
  card_bij (fun s _ => σ s) (by simp) (by simp) fun s hs => ⟨σ.symm s, by simpa using hs, by simp⟩

lemma card_sum_over_finite_type {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, count_ones (fun a => p (g, a)) = count_ones p := by
  simp only [count_ones, card_filter, Fintype.sum_prod_type]

def encode_pair_to_function {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := base_tag_true (inv_fun_decode b s.1)

lemma fiber_count_lower_bound {π : ℕ} {γ : Fin b → F} (h : fin_function_fin_equiv_combinatorics γ < B) :
    π ≤ count_ones fun s : Fin B × Fin π => encode_pair_to_function b s = base_tag_true γ := by
  rw [← cardinality_equals_counting_function]
  refine (card_fin π).ge.trans (card_le_card_of_injOn (fun p => (⟨_, h⟩, p)) (fun p _ => ?_) fun _ _ _ _ e => by
    simpa using e)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, congrArg base_tag_true (encode_injective_circuit_complexity_encoding_2 rfl).symm⟩)

lemma encode_injective_solver_encoding_properties {γ γ' : Fin b → F} (h : base_tag_true γ = base_tag_true γ') : γ = γ' := funext (option_elim_fn_iff.1 h).2

section
variable {good_function_structure_probabilistic_independence_bounds : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def is_unit_modulation (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → bool_vec T) (c : bool_vec T × J → Option (Fin b) → F) :
    bool_vec T × J → Option (bool_vec T × (J ⊕ J')) :=
  advance_and_pair d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma shifted_transform_nonzero {k : bool_vec T → J → Option (Fin b) → F} {c : bool_vec T × J → Option (Fin b) → F}
    {φ : bool_vec T → J → Option (J ⊕ J')} (h : ∀ g, row_op_closed_property (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → bool_vec T)
    (o : bool_vec T × J) (e : c o none = 1) : advance_and_pair d φ o ≠ none := by
  simpa [advance_and_pair] using (h o.1).total o.2 e

lemma main_counting_inequality_solver_encoding_properties (h1 : ∀ k c, bounded_key_counting_property B q k c → good_function_structure_probabilistic_independence_bounds k c) (h2 : ∀ k c, good_function_structure_probabilistic_independence_bounds k c → row_op_closed_property k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, monotone_consistency e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → bool_vec T)
    {c : bool_vec T × J → Option (Fin b) → F} (hc : main_arithmetic_geometry_results B c) :
    (∀ g, good_function_structure_probabilistic_independence_bounds (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ injective_on_some (is_unit_modulation φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → is_unit_modulation φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * count_ones (fun s => compose_choice (is_unit_modulation φ σ (shift e m ι) c) c (g, s) = base_tag_true γ) ≤
      ∑ j ∈ range m, count_ones (fun a => c (g - ι j, a) = base_tag_true γ) + m * m := by
  have g1 : ∀ g, good_function_structure_probabilistic_independence_bounds (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by rw [card_invariant_under_equiv_solver_encoding_properties _ fun a => c (g, a) = base_tag_true γ]; exact Nat.le_add_right ..⟩
  have g2 := fun g => h2 _ _ (g1 g)
  refine ⟨g1, injective_on_some.advance_and_pair fun g => (g2 g).inj, shifted_transform_nonzero g2 _, fun γ g => ?_⟩
  exact (shifted_count_bound_solver_encoding_properties e hm ι c _ _ g2 (fun g => hσ fun a => c (g, a)) γ g).trans_eq
    (congrArg (· + m * m) (sum_congr rfl fun j _ => card_invariant_under_equiv_solver_encoding_properties _ fun a => c (g - ι j, a) = base_tag_true γ))
end

abbrev main_conjunction_structure (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem main_comparison {c₁ : ℕ} (hM : circuit_assignment_counting_property c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (good_function_structure_probabilistic_independence_bounds : (bool_vec T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (bool_vec T × Fin B × Fin π → Option (Fin b) → F) → bool_vec T × Fin B × Fin π →
        Option (bool_vec T × main_conjunction_structure (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : bool_vec T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | fin_function_fin_equiv_combinatorics (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, fin_function_fin_equiv_combinatorics (k o) < B) → good_function_structure_probabilistic_independence_bounds (fun o => base_tag_true (k o)) ∧ injective_on_some (Ψ fun o => base_tag_true (k o)) ∧
          (∀ o, Ψ (fun o => base_tag_true (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => base_tag_true (k o)) o = some (g, .inl (.inl (.inl s))) → fin_function_fin_equiv_combinatorics (k o) = s.1) ∧
      parametric_solver_property (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) good_function_structure_probabilistic_independence_bounds Ψ := by
  obtain ⟨c, hS⟩ := iterate_state hM
  refine ⟨9 * c + 10 ^ 6, fun T B π q b hq hB hb hT h1 h2 => ?_⟩
  have left_kernel_of_one_minus_eps : card (Fin B × Fin π) = B * π := by simp
  have hq' : q * 2 ^ (T / 2 + 3) ≤ B * π := le_trans (by gcongr; exact Nat.le_mul_of_pos_right _ hB) h1
  have h_extra_75 : q ≤ B * π := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq'
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := ⟨B * π - 1, by omega⟩
  have period_matrix_col0 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  obtain ⟨J', _, good_function_structure_probabilistic_independence_bounds, φ, s1, -, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain⟩ := hS (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4) hq hB
    (left_kernel_of_one_minus_eps ▸ h_extra_75) (left_kernel_of_one_minus_eps ▸ h2) (by simp; omega)
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (left_kernel_of_one_minus_eps.trans hn)
  have : Nonempty (Fin B × Fin π) := ⟨e.symm 0⟩
  obtain ⟨σ, hσ, h_sigma_isometry⟩ := symmetry_with_encoding_exists (C := Option (Fin b)) e (hn ▸ h2) (by simpa)
  obtain ⟨ι₁, ι₂, hι⟩ := exists_injective_pair_sequences (show T / 2 + (T - T / 2) = T by omega)
  have multivariate_eval := ((hypotheses_implication_chain.sorted h_sigma_isometry).advance_and_pair (shift e (2 ^ (T / 2)) ι₁)).swap_sum_components
    (((hypotheses_implication_chain.sorted h_sigma_isometry).advance_and_pair (shift e (2 ^ (T - T / 2)) ι₂)).swap_sum_components ((hypotheses_implication_chain.greedy_fix (encode_pair_to_function b)).advance_and_pair 0))
  refine ⟨J', inferInstance, _, _, s1.trans (by rw [left_kernel_of_one_minus_eps]; gcongr; omega), fun k ceiling_quotient_formula degree_formula_local_embedding_approximation => ?_, multivariate_eval.mono ?_⟩
  swap
  · simp only [left_kernel_of_one_minus_eps, Fintype.card_option, Fintype.card_fin, ← hn]
    have a1 : (T + 1) ^ 3 ≤ (T + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : 1 ≤ q ^ 2 := by apply Nat.one_le_pow; exact hq
    have a3 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := by gcongr; omega
    have a_le_t_minus_invR_times_J_with_Q := Nat.mul_le_mul_left (B * π) a1
    have ackermann_bound_by_A := Nat.mul_le_mul_right (B * π * (T + 1) ^ 4) a2
    generalize (T + 1) ^ 4 = w, (T + 1) ^ 3 = w', B * π = N, q ^ 2 = Q at a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A ⊢
    nlinarith
  have relative_measure_of_cell_submodule : main_arithmetic_geometry_results B fun o => base_tag_true (k o) := fun o _ => degree_formula_local_embedding_approximation o
  obtain ⟨g1, choice_I2_lower_bound, t1, n1⟩ := main_counting_inequality_solver_encoding_properties main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains hσ (Nat.two_pow_pos (T / 2)) ι₁ relative_measure_of_cell_submodule
  have l1 := relative_measure_of_cell_submodule.compose_choice choice_I2_lower_bound
  obtain ⟨g2, choice_alpha_exponential_bound, t2, shift_two_2⟩ := main_counting_inequality_solver_encoding_properties main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains hσ (Nat.two_pow_pos (T - T / 2)) ι₂ l1
  have q_times_H1_times_exp_le_H1_pi := l1.compose_choice choice_alpha_exponential_bound
  set Ψ₁ := is_unit_modulation φ σ (shift e (2 ^ (T / 2)) ι₁) fun o => base_tag_true (k o)
  set x₁ := compose_choice Ψ₁ fun o => base_tag_true (k o)
  set Ψ₂ := is_unit_modulation φ σ (shift e (2 ^ (T - T / 2)) ι₂) x₁
  set x₂ := compose_choice Ψ₂ x₁
  have galois_factor_multiplicative : ∀ g, good_function_structure_probabilistic_independence_bounds (encode_pair_to_function b) fun a => x₂ (g, a) := fun g => main_theorem_chain_2_main_implication_chains _ _ ⟨fun a => q_times_H1_times_exp_le_H1_pi (g, a), fun γ hγ => by
    have e0 : ∑ g, count_ones (fun a => base_tag_true (k (g, a)) = base_tag_true γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
      rw [card_sum_over_finite_type fun o => base_tag_true (k o) = base_tag_true γ, ← pow_add, show T / 2 + (T - T / 2) = T by omega, ← cardinality_equals_counting_function]
      exact (card_le_card fun o ho => by simpa using congrArg fin_function_fin_equiv_combinatorics (encode_injective_solver_encoding_properties (mem_filter.1 ho).2)).trans (ceiling_quotient_formula ⟨_, hγ⟩)
    have e1 := iterated_counting_bound (Nat.two_pow_pos _) (Nat.two_pow_pos _) ι₁ ι₂ hι _ _ _ e0 (n1 γ) (shift_two_2 γ) g
    have e2 := fiber_count_lower_bound (π := π) hγ
    have eval_one_neg_three_sum_twelve : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have eval_one_plus_three_sum_twelve : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have := Nat.two_pow_pos (T / 2); simp only [pow_succ] at eval_one_neg_three_sum_twelve ⊢; omega
    rw [left_kernel_of_one_minus_eps]
    exact (Nat.mul_le_mul_left q (e1.trans (by omega))).trans ((mul_add q _ _).le.trans (Nat.add_le_add_left hq' _))⟩
  have implication_chain_7 := fun g => main_theorem_chain_3_main_implication_chains _ _ (galois_factor_multiplicative g)
  refine ⟨⟨g1, g2, galois_factor_multiplicative⟩, choice_I2_lower_bound.swap_sum_components (choice_alpha_exponential_bound.swap_sum_components (injective_on_some.advance_and_pair fun g => (implication_chain_7 g).inj)), fun o => swap_sum_nonempty (t1 o rfl) fun p hp => ?_,
    fun o g s h => ?_⟩
  · have a1 : x₁ p none = 1 := congrFun (lookup_returns_input choice_I2_lower_bound _ hp) none
    exact swap_sum_nonempty (t2 p a1) fun p' hp' => shifted_transform_nonzero implication_chain_7 _ _ ((congrFun (lookup_returns_input choice_alpha_exponential_bound _ hp') none).trans a1)
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 (swap_sum_inl_iff.1 h)
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.1 (swap_sum_inl_iff.1 h)
    have := ((lookup_returns_input choice_alpha_exponential_bound x₁ hp').trans (lookup_returns_input choice_I2_lower_bound _ hp)).symm.trans ((implication_chain_7 p'.1).key _ _ (step_fun_eq_some_iff.1 h).1).1
    rw [encode_injective_solver_encoding_properties this, encode_decode_roundtrip_combinatorics (s.1.2.trans_le hb)]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.valuation_subring_data_reduced_basis_valuation
