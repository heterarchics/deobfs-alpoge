module

public import Proofs.parametric_solver_property

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.surjective_valuation_structure
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {J : Type} [Fintype J] {b : ℕ}

def circuit_assignment_counting_property (c : ℕ) : Prop := ∀ (J kappa_abs_sum Kv : Type) [Fintype J] [Fintype kappa_abs_sum] [Fintype Kv] (q : ℕ), 0 < q →
  ∃ μ : (Bool × J × Option kappa_abs_sum → F) → J → Option J,
    (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
    (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
      ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
    (∀ k (γ : kappa_abs_sum → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
      q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
    expressible_by_small_circuit (c * q ^ 2 * card J * (card kappa_abs_sum + card Kv + 1)) fun x : Bool × J × Option kappa_abs_sum ⊕ J ⊕ Bool × J × Kv → F =>
      ite_one_zero ((∀ a, x (.inr (.inl a)) = ite_one_zero (μ (fun p => x (.inl p)) a ≠ none)) ∧
        ∀ s v, x (.inr (.inr (true, s, v))) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (μ fun p => x (.inl p))
          (fun a => x (.inr (.inr (false, a, v)))) (some s))

def base_tag_true (γ : Fin b → F) (t : Option (Fin b)) : F := t.elim 1 γ

lemma option_elim_fn_iff {r : Option (Fin b) → F} {γ : Fin b → F} : r = base_tag_true γ ↔ r none = 1 ∧ ∀ t, r (some t) = γ t := by
  simp [funext_iff, Option.forall, base_tag_true]

def count_ones (p : J → Prop) : ℕ := #{a | p a}
lemma cardinality_equals_counting_function (p : J → Prop) [DecidablePred p] : #{a | p a} = count_ones p := by unfold count_ones; congr

lemma counting_inequality_with_partial_map {R : Type} (c k : J → R) (μ : J → Option J) (hμ : ∀ a s, μ a = some s → c a = k s) (r : R) :
    count_ones (fun a => c a = r ∧ μ a = none) + count_ones (k · = r) ≤ count_ones (c · = r) + count_ones fun s => k s = r ∧ ∀ a, μ a ≠ some s := by
  have h1 := card_filter_add_card_filter_not (s := ({a | c a = r} : Finset J)) fun a => μ a = none
  have h2 := card_filter_add_card_filter_not (s := ({s | k s = r} : Finset J)) fun s => ∀ a, μ a ≠ some s
  have h3 : #{s | k s = r ∧ ¬ ∀ a, μ a ≠ some s} ≤ #{a | c a = r ∧ ¬ μ a = none} := by
    refine card_le_card_of_surjOn (fun a => (μ a).getD a) fun s hs => ?_
    obtain ⟨e, n⟩ := (mem_filter.1 hs).2
    obtain ⟨a, ha⟩ := not_forall.1 n
    have ha := not_not.1 ha
    exact ⟨a, by simp [hμ a s ha, e, ha], by simp [ha]⟩
  simp only [filter_filter, cardinality_equals_counting_function] at h1 h2 h3
  omega

lemma bounded_key_counting_bound {B q m : ℕ} (S : J → Prop) (key : J → Fin b → F) (h1 : ∀ a, S a → fin_function_fin_equiv_combinatorics (key a) < B)
    (h2 : ∀ γ, fin_function_fin_equiv_combinatorics γ < B → q * count_ones (fun a => S a ∧ key a = γ) ≤ m) : q * count_ones S ≤ B * m := by
  rw [count_ones, card_eq_sum_card_fiberwise (f := key) (t := {γ | fin_function_fin_equiv_combinatorics γ < B}) fun a ha => by
    simpa using h1 a (by simpa using ha), mul_sum]
  simp only [filter_filter, cardinality_equals_counting_function]
  refine (sum_le_card_nsmul _ _ m fun γ hγ => h2 γ (mem_filter.1 hγ).2).trans (Nat.mul_le_mul_right _ ?_)
  exact (card_le_card_of_injOn fin_function_fin_equiv_combinatorics (fun γ hγ => by simpa using hγ) encode_injective_combinatorics.injOn).trans (card_range B).le

lemma exists_large_divisor_approximation {N B q : ℕ} (hq : 0 < q) (hB : 0 < B) (hN : q ≤ N) : ∃ a ≤ N, N ≤ 2 ^ (Nat.log 2 q + 1) * a ∧
    q * a ≤ 3 * (B * N) ∧ ∀ n ≤ N, q * n ≤ B * (2 * N) → n ≤ a := by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two q
  have h2 := Nat.div_mul_le_self (B * (2 * N)) q
  have h3 := Nat.lt_mul_div_succ (B * (2 * N)) hq
  have h4 := Nat.le_mul_of_pos_left N hB
  refine ⟨min N (B * (2 * N) / q + 1), min_le_left .., ?_, ?_, fun n h h' => le_min h ?_⟩
  · rcases min_choice N (B * (2 * N) / q + 1) with e | e <;> rw [e]
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact le_trans (by nlinarith) (h3.le.trans (Nat.mul_le_mul_right _ h1.le))
  · nlinarith [Nat.mul_le_mul_left q (min_le_right N (B * (2 * N) / q + 1))]
  · exact ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])).trans (Nat.le_succ _)

structure row_op_closed_property {J' : Type} (k c : J → Option (Fin b) → F) (φ : J → Option (J ⊕ J')) : Prop where
  inj : injective_on_some φ
  total : ∀ a, c a none = 1 → φ a ≠ none
  key : ∀ a s, φ a = some (.inl s) → c a = k s ∧ c a none = 1

def bounded_key_counting_property (B q : ℕ) (k c : J → Option (Fin b) → F) : Prop := (∀ a, c a none = 1 → fin_function_fin_equiv_combinatorics (fun t => c a (some t)) < B) ∧
  ∀ γ, fin_function_fin_equiv_combinatorics γ < B → q * count_ones (c · = base_tag_true γ) ≤ q * count_ones (k · = base_tag_true γ) + card J

def encoding_simulation_property {J' : Type} (Kv : Type) (s : ℕ) (good_function_structure_probabilistic_independence_bounds : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
    (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')) : Prop :=
  expressible_by_small_circuit s fun x : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
    ite_one_zero (good_function_structure_probabilistic_independence_bounds (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) ∧ ∀ p r, x (.inl (.inr p, r)) =
      to_mv_poly_unit (φ (fun a t => x (.inr (a, t))) fun a t => x (.inl (.inl a, .inl t))) (fun a => x (.inl (.inl a, r))) p)

def merge_map {J' : Type} (μ : J → Option J) (l : J → F) (ν : J → J') (a : J) : Option (J ⊕ J') :=
  (μ a).elim (if l a = 1 then some (.inr (ν a)) else none) fun s => some (.inl s)

section
variable {J' : Type} {μ : J → Option J} {l : J → F} {ν : J → J'} {a : J}
lemma merge_map_inl_iff {s : J} : merge_map μ l ν a = some (.inl s) ↔ μ a = some s := by
  unfold merge_map
  cases μ a <;> simp
lemma merge_map_inr_iff (h : l a = 1 → μ a = none) {j : J'} : merge_map μ l ν a = some (.inr j) ↔ l a = 1 ∧ ν a = j := by
  unfold merge_map
  cases e : μ a <;> simp_all
lemma merge_map_inl_evaluation_identity (v : J → F) (s : J) : to_mv_poly_unit (merge_map μ l ν) v (.inl s) = to_mv_poly_unit μ v s := count_congruence fun _ => merge_map_inl_iff
lemma merge_map_inr_evaluation (h : ∀ a, l a = 1 → μ a = none) (v : J → F) (j : J') :
    to_mv_poly_unit (merge_map μ l ν) v (.inr j) = ∑ a, ite_one_zero (l a = 1 ∧ ν a = j) * v a := by
  simp only [select_as_sum, merge_map_inr_iff (h _)]
end

theorem tower_step_to_data {c₁ : ℕ} (hM : circuit_assignment_counting_property c₁) : ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (b B q T w : ℕ), 0 < q →
    0 < B → q ≤ card J → card J ≤ 2 ^ T → card Kv + b + T + 1 ≤ w →
    ∃ (J' : Type) (_ : Fintype J') (good_function_structure_probabilistic_independence_bounds : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
      (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * card J ∧ card J' ≤ c * q * card J ∧
      (∀ k c, bounded_key_counting_property B q k c → good_function_structure_probabilistic_independence_bounds k c) ∧ (∀ k c, good_function_structure_probabilistic_independence_bounds k c → row_op_closed_property k c (φ k c)) ∧
      encoding_simulation_property Kv (c * q ^ 2 * card J * w) good_function_structure_probabilistic_independence_bounds φ := by
  obtain ⟨c₂, hC⟩ := congruence_bound
  refine ⟨2 * c₁ + 20 * c₂ + 4, fun J Kv _ _ b B q T w hq hB h_extra_55 left_kernel_of_one_minus_eps hw => ?_⟩
  obtain ⟨μ, μ1, μ2, h_mu_bound, hm_result⟩ := hM J (Fin b) (Option (Fin b) ⊕ Kv) q hq
  obtain ⟨a, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := exists_large_divisor_approximation hq hB h_extra_55
  obtain ⟨J', _, ν, nu_nonzero_parabolic, h_intro_assumption_3, h_sq_bound_5⟩ := hC J (Option (Fin b) ⊕ Kv) _ a T a2 (a1.trans left_kernel_of_one_minus_eps)
  have hl : Nat.log 2 q < q := Nat.log_lt_self 2 hq.ne'
  let μ' := fun (k c : J → Option (Fin b) → F) => μ fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)
  let l := fun (k c : J → Option (Fin b) → F) (a : J) => (ite_one_zero (c a none = 1 ∧ μ' k c a = none) : F)
  have v_le_bound_expr : ∀ k c a s, μ' k c a = some s → c a = k s ∧ c a none = 1 := fun k c a s e =>
    have := μ2 _ _ _ e
    ⟨funext fun t => t.rec (this.1.trans this.2.1.symm) this.2.2, this.1⟩
  have l_ne_one : ∀ k c a, l k c a = 1 → μ' k c a = none := fun k c a e => (bool_to_field_eq_one_iff_circuit_complexity_encoding_3.1 e).2
  refine ⟨J', inferInstance, fun k c => wt (l k c) ≤ a, fun k c => merge_map (μ' k c) (l k c) (ν (l k c)), ?_, ?_,
    fun k c ⟨h1, h2⟩ => ?_, fun k c h => ⟨?_, fun a e => ?_, fun a s e => v_le_bound_expr _ _ _ _ (merge_map_inl_iff.1 e)⟩, ?_⟩
  · calc q * card J' ≤ q * (c₂ * (Nat.log 2 q + 1 + 1) * a) := by gcongr
      _ = c₂ * (Nat.log 2 q + 1 + 1) * (q * a) := by ring
      _ ≤ c₂ * (2 * (Nat.log 2 q + 1)) * (3 * (B * card J)) := by gcongr; omega
      _ = 6 * c₂ * (Nat.log 2 q + 1) * B * card J := by ring
      _ ≤ _ := by gcongr; omega
  · calc card J' ≤ c₂ * (2 * q) * card J := nu_nonzero_parabolic.trans (by gcongr; omega)
      _ = 2 * c₂ * q * card J := by ring
      _ ≤ _ := by gcongr; omega
  · refine a_le_t_minus_invR_times_J_with_Q _ (card_le_univ _) ?_
    rw [wt, cardinality_equals_counting_function]
    refine bounded_key_counting_bound _ (fun a t => c a (some t)) (fun a e => h1 a (bool_to_field_eq_one_iff_circuit_complexity_encoding_3.1 e).1) fun γ hγ => ?_
    have e1 := Nat.mul_le_mul_left q (counting_inequality_with_partial_map c k (μ' k c) (fun a s e => (v_le_bound_expr _ _ _ _ e).1) (base_tag_true γ))
    have e2 := h2 γ hγ
    have eval_rename_sum_inr_eq_aeval_map := h_mu_bound (fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)) γ
    simp only [cardinality_equals_counting_function, Bool.cond_true, Bool.cond_false, ← and_assoc, ← option_elim_fn_iff] at eval_rename_sum_inr_eq_aeval_map
    have bounded_rational_projection_with_lifting_main_implication_chains : (fun a => l k c a = 1 ∧ (fun t => c a (some t)) = γ) = fun a => c a = base_tag_true γ ∧ μ' k c a = none := by
      ext a; simp only [l, bool_to_field_eq_one_iff_circuit_complexity_encoding_3, option_elim_fn_iff, funext_iff (g := γ)]; tauto
    rw [bounded_rational_projection_with_lifting_main_implication_chains]
    simp only [μ', mul_add] at e1 ⊢
    omega
  · rintro a a' (s | j) e e'
    · exact μ1 _ _ _ _ (merge_map_inl_iff.1 e) (merge_map_inl_iff.1 e')
    · obtain ⟨e1, e2⟩ := (merge_map_inr_iff (l_ne_one k c a)).1 e
      obtain ⟨eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains⟩ := (merge_map_inr_iff (l_ne_one k c a')).1 e'
      exact h_intro_assumption_3 _ h e1 eval_rename_sum_inr_eq_aeval_map (e2.trans bounded_rational_projection_with_lifting_main_implication_chains.symm)
  · unfold merge_map
    cases e' : μ' k c a <;> simp [l, e, e']
  have n1 := hm_result.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun p => .inl (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) (Sum.elim (fun a => .inr (false, a))
      fun p => .inl (.inl (cond p.1 (.inr (.inl p.2.1)) (.inl p.2.1), p.2.2))))) fun _ => depends_on_single_coord.block_to_move _
  have shift_two := h_sq_bound_5.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun a => .inr (true, a)) fun p => .inl (.inl (p.1.map id .inr, p.2)))) fun _ => depends_on_single_coord.block_to_move _
  have degree_triple := measurable_forall (ι := ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J) fun a : J =>
    measurable_ternary_op (depends_on_single_coord.block_to_move (.inr (true, a))) (depends_on_single_coord.block_to_move (.inl (.inl (.inl a, .inl none)))) (depends_on_single_coord.block_to_move (.inr (false, a)))
      fun u v m => u = ite_one_zero (v = 1 ∧ m ≠ 1)
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and n1 (measurable_and degree_triple shift_two)) (fun x i => cond i.1
    (l (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2)
    (ite_one_zero (μ' (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2 ≠ none))) fun x u => ?_) ?_
  · have e : (fun p : Bool × J × Option (Fin b) => x (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) =
        fun p => cond p.1 (x (.inr (p.2.1, p.2.2))) (x (.inl (.inl p.2.1, .inl p.2.2))) :=
      funext fun ⟨s, _⟩ => by cases s <;> rfl
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Sum.map_inl, Sum.map_inr, id, e,
      Sum.forall (α := J) (β := J'), merge_map_inl_evaluation_identity, merge_map_inr_evaluation (l_ne_one _ _)]
    set k := fun a t => x (.inr (a, t))
    set c := fun a t => x (.inl (.inl a, .inl t))
    change ((∀ a, u (false, a) = ite_one_zero (μ' k c a ≠ none)) ∧ ∀ s v, _ = to_mv_poly_unit (μ' k c) _ s) ∧
      (∀ a, u (true, a) = ite_one_zero (c a none = 1 ∧ _)) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨e1, e2⟩, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains⟩
      have main_implication_chain_main_implication_chains_2 : (fun a => u (true, a)) = l k c := funext fun a => by
        rw [eval_rename_sum_inr_eq_aeval_map, e1]; simp only [l, ne_eq, bool_to_field_eq_one_iff_circuit_complexity_encoding_3, not_not]
      simp only [congrFun main_implication_chain_main_implication_chains_2] at bounded_rational_projection_with_lifting_main_implication_chains
      exact ⟨funext fun ⟨s, a⟩ => s.rec (e1 a) (congrFun main_implication_chain_main_implication_chains_2 a), bounded_rational_projection_with_lifting_main_implication_chains.1, e2, bounded_rational_projection_with_lifting_main_implication_chains.2⟩
    · rintro ⟨rfl, e1, e2, eval_rename_sum_inr_eq_aeval_map⟩
      exact ⟨⟨fun _ => rfl, e2⟩, fun a => by simp only [l, Bool.cond_true, Bool.cond_false, ne_eq, bool_to_field_eq_one_iff_circuit_complexity_encoding_3, not_not],
        e1, eval_rename_sum_inr_eq_aeval_map⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    have h1 : 2 ^ (Nat.log 2 q + 1) ≤ 2 * q := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')
    have h2 : Nat.log 2 q ≤ T := (Nat.log_mono_right (h_extra_55.trans left_kernel_of_one_minus_eps)).trans_eq (Nat.log_pow one_lt_two T)
    have h3 : card J * 1 ≤ card J * (q ^ 2 * w) := Nat.mul_le_mul_left _ (Nat.mul_pos (by positivity) (by omega))
    have h4 : c₁ * q ^ 2 * card J * (b + (b + 1 + card Kv) + 1) ≤ c₁ * q ^ 2 * card J * (2 * w) := by gcongr; omega
    have h5 : c₂ * (Nat.log 2 q + 1 + 1) * (2 ^ (Nat.log 2 q + 1) * a) * (b + 1 + card Kv + T + (Nat.log 2 q + 1) + 1) ≤
        c₂ * (2 * q) * (2 * q * card J) * (3 * w) := by gcongr <;> omega
    nlinarith [Nat.zero_le (c₂ * q ^ 2 * card J * w)]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.surjective_valuation_structure
