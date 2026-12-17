module

public import Proofs.power_bound_arithmetic_lemmas
public import Proofs.circuit_complexity_encoding_10
import Proofs.circuit_complexity_encoding_6

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
set_option maxRecDepth 8000
variable {l a n index_degree : ℕ} {𝓜 : decision_tree_structure l} (e : ∀ k, 𝓜.height_bound_number_field k ↪ Fin a) (cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F)
abbrev index_type_sum_product (index_degree l a n : ℕ) := Fin index_degree ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def constructed_extension_data (perm_cond_hyp : Fin index_degree → F) (sh : Fin a × Fin l → F) (u : Fin a → polynomial_function l) : valuation_and_derivative_properties :=
  ∏ k, if perm_cond_hyp = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def index_type_2 {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma option_embedding_sum_equiv {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0)
    (t : J → Option A)
    (v : J → V) : index_type_2 (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  have e1 : ∀ j : Option J, j.elim 0 (fun j => c (t j)) = c (j.bind t) := by
    rintro (_ | j) <;> simp [hc]
  constructor
  · intro h
    refine ⟨fun i => if hi : ∃ j, t j = some i then v hi.choose else 0,
      fun i hi => dif_neg fun ⟨j, hj⟩ => hi j hj, fun j => ?_⟩
    cases main_theorem_conjugation_vanishing : t j with
    | none => simpa using h (some j) none (by simp [main_theorem_conjugation_vanishing, hc])
    | some i =>
      have hi : ∃ j, t j = some i := ⟨j, main_theorem_conjugation_vanishing⟩
      simp only [Option.elim_some, dif_pos hi]
      exact h (some j) (some hi.choose) (by simp [main_theorem_conjugation_vanishing, hi.choose_spec])
  · rintro ⟨w, -, hw⟩ j j' h
    have e2 : ∀ j : Option J, j.elim 0 v = (j.bind t).elim 0 w := by
      rintro (_ | j) <;> simp [hw]
    simp only [e1, c.injective.eq_iff] at h
    rw [e2, e2, h]

variable {index_type_c submodule_for_index : Type} [Fintype index_type_c] [Fintype submodule_for_index]
def set_indicator_representation (combine_tori : index_type_c → index_type_sum_product index_degree l a n → F) (eval_composed_with_w_nonzero : submodule_for_index → Fin n → F) (w : submodule_for_index → polynomial_function l) : valuation_and_derivative_properties :=
  ∑ u : index_type_c × Fin a → polynomial_function l, of_submodule (index_type_2 (Sum.elim (fun j k => combine_tori j.1 (.inr (.inr (j.2, k)))) eval_composed_with_w_nonzero)
      (Sum.elim u w)) *
    ∏ j, constructed_extension_data e cd (fun k => combine_tori j (.inl k)) (fun k => combine_tori j (.inr (.inl k))) fun r => u (j, r)

private lemma card_bound_circuit_complexity_encoding [Val] {ι : Type} {s : ℕ} (h : ∀ k, matrix_transform_vanishing s (𝓜.base k)) (perm_cond_hyp : Fin index_degree → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → bool_vec l → ι) :
    expressible_by_small_circuit (card 𝓜.bool_prod_fin_succ2 + (card 𝓜.bool_prod_fin_succ2 * (5 * index_degree + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.bool_prod_fin_succ2 * (10 * s)))))
    fun x =>
      constructed_extension_data e cd (fun k => x (perm_cond_hyp k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have h_transcendence_cone := expressible_with_equality_constraint.function_from_p fun k => constant_function_circuit_complexity_encoding perm_cond_hyp (cd k)
  have args := expressible_with_equality_constraint.iInf_mem_x fun r => shift_composition_circuit_complexity_encoding (ι := ι ⊕ 𝓜.bool_prod_fin_succ2)
    (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := product_measure_bound fun k => support_restriction_preserves_condition _ _ _
    (fun z : (ι ⊕ 𝓜.bool_prod_fin_succ2) ⊕ Fin a × bool_vec l → F => z (.inl (.inr k))) (depends_on_single_coord.block_to_move _)
    (reindex_preserves_measure (h k) fun valuation_subalgebra_mul_closed : 𝓜.height_bound_number_field k × bool_vec l => .inr (e k valuation_subalgebra_mul_closed.1, valuation_subalgebra_mul_closed.2))
  refine (h_transcendence_cone.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [constructed_extension_data]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : (fun i => x (perm_cond_hyp i)) = cd k <;> simp [hk]

private lemma power_bound_circuit_complexity_encoding [Val] {ι : Type} {s q : ℕ} (h : ∀ k, matrix_transform_vanishing s (𝓜.base k)) (perm_cond_hyp : Fin index_degree → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → bool_vec l → ι) (h2 : card 𝓜.bool_prod_fin_succ2 + index_degree ≤ q) (h3 : a + 999 ≤ q)
    (h_g3_fixed : 1000 ≤ q) (h4 : l ≤ q) (reduction_coordinate_height_dichotomy : 2 ^ l ≤ s) : expressible_by_small_circuit (s * q ^ 25) fun x =>
      constructed_extension_data e cd (fun k => x (perm_cond_hyp k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  refine degree_monotone_circuit_complexity_encoding (card_bound_circuit_complexity_encoding e cd h perm_cond_hyp sh u) ?_
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow reduction_coordinate_height_dichotomy
  have hK : card 𝓜.bool_prod_fin_succ2 ≤ s * q ^ 1 := by nlinarith
  have diophantine_approximation_property_holds_integral_extension_auto : 5 * index_degree + 1 ≤ q ^ 2 := by nlinarith
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  generalize 2 ^ l = t at *
  refine le_of_le_pow_mono (add_le_mul_pow_add_succ hK (add_le_mul_pow_add_succ (mul_le_mul_pow_add hK diophantine_approximation_property_holds_integral_extension_auto) (add_le_mul_pow_add_succ (mul_comm_le_mul_pow_add (le_mul_pow_zero reduction_coordinate_height_dichotomy) (le_one_pow (by omega)))
    (add_le_mul_pow_add_succ (mul_comm_le_mul_pow_add (mul_le_mul_pow_add (mul_le_mul_pow_add (mul_comm_le_mul_pow_add (add_le_mul_pow_add_succ (le_mul_pow_zero reduction_coordinate_height_dichotomy) (le_mul_pow_zero reduction_coordinate_height_dichotomy)) (le_one_pow h_g3_fixed)) hl) (pow_le_pow_mul_circuit_complexity_encoding 2 hl)) (le_one_pow (by omega)))
      (mul_comm_le_mul_pow_add (mul_comm_le_mul_pow_add (le_mul_pow_zero le_rfl) (le_one_pow (by omega))) (le_one_pow (by omega))))))) (by omega)

private lemma multilinear_expansion_bound [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, matrix_transform_vanishing s (𝓜.base k))
    (combine_tori : index_type_c → index_type_sum_product index_degree l a n → ι) (eval_composed_with_w_nonzero : submodule_for_index → Fin n → ι) (w : submodule_for_index → bool_vec l → ι) (hi : card index_type_c ≤ N)
    (ho : card submodule_for_index ≤ N) (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2)
    (h2 : card 𝓜.bool_prod_fin_succ2 + index_degree ≤ q) (h3 : a + 999 ≤ q) (h_g3_fixed : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l)
    (reduction_coordinate_height_dichotomy : 2 ^ l ≤ s) : expressible_by_small_circuit (N * (s * q ^ 50)) fun x =>
      set_indicator_representation e cd (fun j k => x (combine_tori j k)) (fun j k => x (eval_composed_with_w_nonzero j k)) fun j k => x (w j k) := by
  have cons := tag_value_consistency_decidable_in_bounded_steps (ι ⊕ (index_type_c × Fin a) × bool_vec l) (Option (index_type_c × Fin a ⊕ submodule_for_index)) (Fin n) (bool_vec l) σ
    (fun y j => j.elim 0 (Sum.elim (fun iterated_ratio_product k => y (.inl (combine_tori iterated_ratio_product.1 (.inr (.inr (iterated_ratio_product.2, k))))))
      fun o k => y (.inl (eval_composed_with_w_nonzero o k))))
    (fun y j => j.elim 0 (Sum.elim (fun iterated_ratio_product p => y (.inr (iterated_ratio_product, p))) fun o p => y (.inl (w o p))))
    (by simp; nlinarith [Nat.mul_le_mul_right a hi])
    (by rintro (_ | (_ | _)) k <;> first | exact depends_on_single_coord.const 0 | exact depends_on_single_coord.block_to_move _)
    (by rintro (_ | (_ | _)) p <;> first | exact depends_on_single_coord.const 0 | exact depends_on_single_coord.block_to_move _)
  have ops := product_measure_bound fun j : index_type_c => power_bound_circuit_complexity_encoding e cd (ι := ι ⊕ (index_type_c × Fin a) × bool_vec l) h
    (fun k => .inl (combine_tori j (.inl k))) (fun k => .inl (combine_tori j (.inr (.inl k))))
    (fun r p => .inr ((j, r), p)) h2 h3 h_g3_fixed h4 reduction_coordinate_height_dichotomy
  refine (measurable_sum_elim (expressible_by_small_circuit.mul cons ops)).mono ?_ fun x => by
    rw [set_indicator_representation, ← sum_curry_pair_type (A := index_type_c × Fin a) (B := bool_vec l)]; rfl
  have e1 : card index_type_c * a + card submodule_for_index + 1 ≤ N * (a + 2) := by nlinarith [Nat.mul_le_mul_right a hi]
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow reduction_coordinate_height_dichotomy
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  calc _ ≤ N * a * 2 ^ l + (1000 * (N * (a + 2)) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 +
        N * (s * q ^ 25)) := by gcongr
    _ = N * (a * 2 ^ l + 1000 * (a + 2) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 + s * q ^ 25) := by ring
    _ ≤ N * (s * q ^ 50) := Nat.mul_le_mul_left _ (by
      generalize 2 ^ l = t at *
      exact le_of_le_pow_mono (add_le_mul_pow_add_succ (add_le_mul_pow_add_succ (mul_comm_le_mul_pow_add (le_mul_pow_zero reduction_coordinate_height_dichotomy) (le_one_pow (by omega))) (mul_le_mul_pow_add (mul_comm_le_mul_pow_add (add_le_mul_pow_add_succ (add_le_mul_pow_add_succ (le_mul_pow_zero (by omega))
        (le_mul_pow_zero reduction_coordinate_height_dichotomy)) (le_mul_pow_zero hs1)) (mul_le_pow_sum (le_one_pow h_g3_fixed) (le_one_pow (by omega)))) (pow_le_pow_mul_circuit_complexity_encoding 2 hσ')))
        (mul_le_mul_pow_add (le_mul_pow_zero le_rfl) le_rfl)) (by omega))

private lemma value_classification (hc : cd.Injective) (perm_cond_hyp sh u) :
    constructed_extension_data e cd perm_cond_hyp sh u = 1 ∨ ∃ k x, constructed_extension_data e cd perm_cond_hyp sh u = 𝓜.base k x := by
  unfold constructed_extension_data
  by_cases h : ∃ k, perm_cond_hyp = cd k
  · obtain ⟨k, hk⟩ := h
    exact .inr ⟨k, _, (Fintype.prod_eq_single k fun k' hk' =>
      if_neg fun h' => hk' (hc (h'.symm.trans hk))).trans (if_pos hk)⟩
  · exact .inl (prod_eq_one fun k _ => if_neg fun h' => h ⟨k, h'⟩)

private lemma interval_bound {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, support_in_range lo hi (𝓜.base k x))
    (combine_tori : index_type_c → index_type_sum_product index_degree l a n → F)
    (eval_composed_with_w_nonzero : submodule_for_index → Fin n → F) (w : submodule_for_index → polynomial_function l) : support_in_range lo hi (set_indicator_representation e cd combine_tori eval_composed_with_w_nonzero w) := by
  have hs : ∀ perm_cond_hyp sh u, support_in_range lo hi (constructed_extension_data e cd perm_cond_hyp sh u) := fun perm_cond_hyp sh u => by
    rcases value_classification e cd hc perm_cond_hyp sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [is_sign_type_value.stab_one.bounded_complexity_in_range, h k x]
  unfold set_indicator_representation
  exact support_in_range.marginalize fun u _ => (is_sign_type_value.of_submodule _).bounded_complexity_in_range.mul (support_in_range.prod_finite fun j _ => hs _ _ _)

private lemma degree_bound_circuit_complexity_encoding {D deg_lex_monomial_order : ℕ} (hc : cd.Injective) (h : ∀ k x, norm_from_origin D (𝓜.base k x) ≤ 2 ^ deg_lex_monomial_order)
    (combine_tori : index_type_c → index_type_sum_product index_degree l a n → F) (eval_composed_with_w_nonzero : submodule_for_index → Fin n → F) (w : submodule_for_index → polynomial_function l) :
    norm_from_origin D (set_indicator_representation e cd combine_tori eval_composed_with_w_nonzero w) ≤ 2 ^ (card index_type_c * (a * 2 ^ l + deg_lex_monomial_order)) := by
  have hs : ∀ perm_cond_hyp sh u, norm_from_origin D (constructed_extension_data e cd perm_cond_hyp sh u) ≤ 2 ^ deg_lex_monomial_order := fun perm_cond_hyp sh u => by
    rcases value_classification e cd hc perm_cond_hyp sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [by rw [weighted_norm_one]; exact one_le_pow₀ one_le_two, h k x]
  unfold set_indicator_representation
  refine (norm_finset_sum_le_circuit_complexity_encoding _ _).trans
    ((sum_le_card_nsmul _ _ (2 ^ (card index_type_c * deg_lex_monomial_order)) fun u _ => ?_).trans ?_)
  · refine norm_mul_le_circuit_complexity_encoding.trans ((mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_3 _ _) (unit_norm_leq_one _)).trans ?_)
    refine (norm_finset_prod_le_circuit_complexity_encoding _ _).trans
      ((prod_le_prod₀ (fun j _ => norm_nonneg_normed_cone_structure_3 _ _) fun j _ => hs _ _ _).trans ?_)
    rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · rw [card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_add]
    apply le_of_eq
    congr 1
    ring

private lemma set_indicator_evaluates_to_one_at_origin (h0 : ∀ k, cd k ≠ 0) :
    set_indicator_representation e cd (0 : index_type_c → index_type_sum_product index_degree l a n → F) (0 : submodule_for_index → Fin n → F) 0 = 1 := by
  rw [set_indicator_representation, Fintype.sum_eq_single 0 fun u hu => by
    rw [negative_eq_zero, zero_mul]; exact fun h => hu (funext fun j => h (some (.inl j)) none rfl),
    positive_eq_one, one_mul]
  · exact prod_eq_one fun j _ => prod_eq_one fun k _ => if_neg fun h => h0 k h.symm
  · intro j j' _
    rcases j with _ | (_ | _) <;> rcases j' with _ | (_ | _) <;> rfl

variable (J M γ : ℕ)
abbrev sigma_index_type := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev sigma_pair_index_type := Σ p : sigma_index_type J M, Fin (2 ^ p.1.1 * 1)
abbrev node_data_type (index_degree l a : ℕ) := sigma_index_type J M × Bool × Fin (2 ^ J * γ + 1) × index_type_sum_product index_degree l a J
end
noncomputable section
variable {l a index_degree : ℕ} {𝓜 : decision_tree_structure l} (e : ∀ k, 𝓜.height_bound_number_field k ↪ Fin (a + 1)) (cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F)
  (J M γ : ℕ)
def product_over_sigma_def (x : node_data_type J M γ index_degree l (a + 1) ⊕ sigma_pair_index_type J M × bool_vec l → F) : valuation_and_derivative_properties :=
  ∏ p : sigma_index_type J M, set_indicator_representation e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_pow_two_times_t (h : J ≤ M) (t : ℕ) : ∑ p : sigma_index_type J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  rw [Fintype.sum_sigma]
  have hj : ∀ j : Fin (J + 1), 2 ^ (M - j) * (2 ^ (j : ℕ) * t) = 2 ^ M * t := fun j => by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by have := j.2; omega)]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hj]
  ring
lemma card_index_set_circuit_complexity_encoding (h : J ≤ M) : card (sigma_pair_index_type J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [sum_pow_two_times_t h 1, mul_one]
lemma card_bound_with_params (h : J ≤ M) :
    card (node_data_type J M γ index_degree l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (index_degree + a * (l + J)) := by
  have hP : card (sigma_index_type J M) ≤ (J + 1) * 2 ^ M :=
    (Fintype.card_le_of_injective (fun p => (⟨p, ⟨0, by positivity⟩⟩ : sigma_pair_index_type J M))
      fun p p' e => congrArg Sigma.fst e).trans (card_index_set_circuit_complexity_encoding h).le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum]
  exact (Nat.mul_le_mul_right _ hP).trans (le_of_eq (by ring))
lemma zero_eq_one_circuit_complexity_encoding (h0 : ∀ k, cd k ≠ 0) : product_over_sigma_def e cd J M γ 0 = 1 := by
  unfold product_over_sigma_def
  exact prod_eq_one fun p _ => set_indicator_evaluates_to_one_at_origin e cd h0
theorem main_bound_theorem_circuit_complexity_encoding [Val] {s q : ℕ} (h : ∀ k, matrix_transform_vanishing s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ)
    (h1 : 2 ^ J * γ ≤ 2 ^ l) (h2 : card 𝓜.bool_prod_fin_succ2 + index_degree ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q)
    (h5 : J ≤ l) (reduction_coordinate_height_dichotomy : 2 ^ l ≤ s) :
    expressible_by_small_circuit ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (product_over_sigma_def e cd J M γ) := by
  refine (expressible_by_small_circuit.prod_complexity fun p : sigma_index_type J M => multilinear_expansion_bound e cd (N := 2 ^ p.1.1 * γ) (σ := l + q) h _ _ _ (by simp)
    (by simp only [Fintype.card_fin, mul_one]; exact Nat.le_mul_of_pos_right _ hγ)
    (Nat.mul_pos (Nat.two_pow_pos _) hγ) ?_ (by nlinarith) h2 (by omega) (by omega) h4
    (h5.trans Nat.lt_two_pow_self.le) reduction_coordinate_height_dichotomy).mono ?_ fun x => rfl
  · have hp : 2 ^ p.1.1 * γ ≤ 2 ^ l :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2))).trans h1
    rw [pow_add]
    exact Nat.mul_le_mul hp (by have := Nat.lt_two_pow_self (n := q); omega)
  · apply le_of_eq
    simp only [mul_assoc]
    rw [sum_pow_two_times_t hM]
    ring
theorem degree_and_range_bound {D deg_lex_monomial_order lo hi : ℕ} (hc : cd.Injective)
    (h : ∀ k x, norm_from_origin D (𝓜.base k x) ≤ 2 ^ deg_lex_monomial_order ∧ support_in_range lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) :
    norm_from_origin D (product_over_sigma_def e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + deg_lex_monomial_order)) ∧
      support_in_range lo hi (product_over_sigma_def e cd J M γ x) := by
  unfold product_over_sigma_def
  refine ⟨(norm_finset_prod_le_circuit_complexity_encoding _ _).trans ?_, support_in_range.prod_finite fun p _ => interval_bound e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => norm_nonneg_normed_cone_structure_3 _ _)
    fun p _ => degree_bound_circuit_complexity_encoding e cd hc (fun k x => (h k x).1) _ _ _).trans ?_
  rw [prod_pow_eq_pow_sum]
  apply le_of_eq
  congr 1
  simp only [Fintype.card_fin, mul_assoc]
  rw [sum_pow_two_times_t hM]
  ring

end
end entropy_decomposition_determinant.circuit_complexity_encoding
