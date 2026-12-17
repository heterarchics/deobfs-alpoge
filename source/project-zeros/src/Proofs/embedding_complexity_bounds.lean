module
public import Proofs.binary_expansion_specification
public import Proofs.circuit_complexity_encoding_10

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev weight_support_and_adic_conditions := Fin 3 ⊕ Bool
abbrev fail {is_norm_on_R2 : Type} : weight_support_and_adic_conditions ⊕ is_norm_on_R2 := .inl (.inr true)

variable {J z κ : ℕ} {closed_ball_in_X is_norm_on_R2 : Type} [Fintype closed_ball_in_X] [Fintype is_norm_on_R2]

def bool_injection (st : term_index_type J z) (f : weight_support_and_adic_conditions) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def field_element_from_index (nm : term_index_type J z ↪ (is_norm_on_R2 → F)) (st : term_index_type J z) : weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F := Sum.elim (fun f => of_submodule (bool_injection st f)) (nm st)

lemma injective_sign_type_construction_3 (nm : term_index_type J z ↪ (is_norm_on_R2 → F)) : (field_element_from_index nm).Injective := fun _ _ h =>
  nm.injective (funext fun k => congrFun h (.inr k))
lemma embedding_map_inl_characterization (nm : term_index_type J z ↪ (is_norm_on_R2 → F)) (st : term_index_type J z) (f : weight_support_and_adic_conditions) : field_element_from_index nm st (.inl f) = 1 ↔ bool_injection st f := @indicator_prop_eq_one_iff Val.sub_base_case _

def count_ones (c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F) (f : weight_support_and_adic_conditions) : ℕ := #{b | c b (.inl f) = 1}
def lower_bound_complexity_degree_bounds (κ m : ℕ) (s : optional_bool) (f : weight_support_and_adic_conditions) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def upper_bound_complexity_degree_bounds (κ m : ℕ) (s : optional_bool) (f : weight_support_and_adic_conditions) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def count_in_range (κ : ℕ) (s : optional_bool) (c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F) : Prop :=
  ∀ f, lower_bound_complexity_degree_bounds κ (card closed_ball_in_X) s f ≤ count_ones c f ∧ count_ones c f ≤ upper_bound_complexity_degree_bounds κ (card closed_ball_in_X) s f

lemma count_in_range.fail_count_le_2kappa {c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F} (h : count_in_range κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma count_ones_le_card (c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F) (f : weight_support_and_adic_conditions) : count_ones c f ≤ card closed_ball_in_X := card_le_univ _

lemma condition_equivalence_via_embedding (nm : term_index_type J z ↪ (is_norm_on_R2 → F)) (s : optional_bool) (st : closed_ball_in_X → term_index_type J z) :
    count_in_range κ s (fun b => field_element_from_index nm (st b)) ↔ valid_row_add_condition κ s st := by
  have hc (f : weight_support_and_adic_conditions) : count_ones (fun b => field_element_from_index nm (st b)) f = #{b | bool_injection (st b) f} := by simp only [count_ones, embedding_map_inl_characterization]
  have ht : (∀ b, st b ≠ .inr none) ↔ #{b | st b = .inr none} = 0 := by simp [card_eq_zero, filter_eq_empty_iff]
  have hg : (∀ b j, st b ≠ .inl j) ↔ card closed_ball_in_X ≤ #{b | ∀ j, st b ≠ .inl j} := by
    rw [← card_univ, (card_filter_le _ _).ge_iff_eq, card_filter_eq_iff]; simp
  have hfl : #{b | ∀ j, st b ≠ .inl j} ≤ card closed_ball_in_X := card_le_univ _
  have hn : #{b | st b = .inr none} ≤ card closed_ball_in_X := card_le_univ _
  have hd (c : Fin 3) : Q_to_B st c ≤ card closed_ball_in_X := card_le_univ _
  have hu : #{b | st b = .inr none} = 0 → Q_to_B st 2 = 0 → #{b | ∀ j, st b ≠ .inl j} ≤ Q_to_B st 0 + Q_to_B st 1 := by
    intro h1 h2
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies] at h1
    simp only [Q_to_B, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_exists] at h2
    simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
    rcases hs : st b with j | _ | ⟨c, k⟩
    · exact absurd hs (hb j)
    · exact (h1 hs).elim
    · fin_cases c
      · exact .inl ⟨k, rfl⟩
      · exact .inr ⟨k, rfl⟩
      · exact (h2 k hs).elim
  have e0 (c : Fin 3) : #{b | bool_injection (st b) (.inl c)} = Q_to_B st c := by
    unfold Q_to_B; congr 1; ext; simp [bool_injection]
  have e1 : #{b | bool_injection (st b) (.inr false)} = #{b | st b = .inr none} := by
    congr 1; ext; simp [bool_injection]
  have e2 : #{b | bool_injection (st b) (.inr true)} = #{b | ∀ j, st b ≠ .inl j} := by
    congr 1; ext; simp [bool_injection]
  rcases s with _ | _ | _ <;>
    simp only [count_in_range, valid_row_add_condition, lower_bound_complexity_degree_bounds, upper_bound_complexity_degree_bounds, hc, e0, e1, e2, Sum.forall, Fin.forall_fin_succ, Bool.forall_bool, ht, hg,
      Option.elim, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  all_goals have := hd 0; have := hd 1; have := hd 2; omega

lemma sum_reindexing_via_embedding_complexity_degree_bounds (nm : term_index_type J z ↪ (is_norm_on_R2 → F)) (s : optional_bool) (T : closed_ball_in_X → (weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F) → valuation_and_derivative_properties)
    (hT : ∀ b c, (¬ ∃ st, field_element_from_index nm st = c) → T b c = 0) :
    ∑ c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F, of_submodule (count_in_range κ s c) * ∏ b, T b (c b) =
      ∑ st : closed_ball_in_X → term_index_type J z, of_submodule (valid_row_add_condition κ s st) * ∏ b, T b (field_element_from_index nm (st b)) := by
  symm
  refine Fintype.sum_of_injective (fun st b => field_element_from_index nm (st b))
    (fun _ _ h => funext fun b => injective_sign_type_construction_3 nm (congrFun h b)) _ _ (fun c hc => ?_) fun st => by rw [condition_equivalence_via_embedding]
  obtain ⟨b, hb⟩ : ∃ b, ¬ ∃ st, field_element_from_index nm st = c b := by
    by_contra! h
    exact hc ⟨fun b => (h b).choose, funext fun b => (h b).choose_spec⟩
  rw [prod_eq_zero (mem_univ b) (hT b _ hb), mul_zero]

variable [Val] {ι : Type} [Nonempty ι]

lemma counting_level_sets_affine {w : ℕ} {act : (ι → F) → closed_ball_in_X → F} (ha : ∀ j, depends_on_single_coord (act · j)) (hw : card closed_ball_in_X < 2 ^ (w + 1))
    (lo hi : ℕ) : expressible_by_small_circuit (40 * (card closed_ball_in_X + 1) * (w + 1)) fun x =>
      of_submodule (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hl : lo ≤ card closed_ball_in_X
  · have hn (j : closed_ball_in_X) : depends_on_single_coord fun x => act x j + 1 := by
      obtain ⟨i, φ, h⟩ := ha j
      exact ⟨i, fun a => φ a + 1, fun x => congrArg (· + 1) (h x)⟩
    have h1 := count_nonzero_bound hn hw (n := card closed_ball_in_X - lo) (by omega)
    have h2 := count_nonzero_bound ha hw (n := min hi (card closed_ball_in_X)) (by omega)
    refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (conjunction_measure_additive h1 h2) (le_of_eq (by ring))) fun x => prop_to_field_indicator_iff ?_
    have ceiling_quotient_formula : product_bound_theta_110 (fun b => act x b = 1) (card closed_ball_in_X) = #{b | act x b = 1} := by
      rw [count_predicate_full_range]; congr
    have degree_formula_local_embedding_approximation : product_bound_theta_110 (fun b => act x b + 1 = 1) (card closed_ball_in_X) = #{b | ¬ act x b = 1} := by
      rw [count_predicate_full_range]; congr 1; ext b; simp only [mem_filter, mem_univ, true_and]
      rcases binary_field_element_circuit_complexity_encoding_3 (act x b) with h | h <;> rw [h] <;> decide
    have := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    rw [card_univ] at this
    omega
  · have hk : depends_on_single_coord fun _ : ι → F => (0 : F) := ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
    refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_ternary_op hk hk hk fun _ _ _ => False) (Nat.one_le_iff_ne_zero.2 (by positivity)))
      fun x => prop_to_field_indicator_iff ?_
    have : #{b | act x b = 1} ≤ card closed_ball_in_X := card_le_univ _
    simp only [iff_false]
    omega

lemma counting_condition_satisfaction {w : ℕ} {c : (ι → F) → closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F} (hc : ∀ j k, depends_on_single_coord (c · j k)) (hw : card closed_ball_in_X < 2 ^ (w + 1))
    (s : optional_bool) : expressible_by_small_circuit (200 * (card closed_ball_in_X + 1) * (w + 1)) fun x => of_submodule (count_in_range κ s (c x)) :=
  degree_monotone_circuit_complexity_encoding (universal_quantifier_measure_bound fun f => counting_level_sets_affine (act := fun x b => c x b (.inl f)) (fun b => hc b (.inl f)) hw
    (lower_bound_complexity_degree_bounds κ (card closed_ball_in_X) s f) (upper_bound_complexity_degree_bounds κ (card closed_ball_in_X) s f))
    (le_of_eq (by simp only [weight_support_and_adic_conditions, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; ring))

omit [Val] [Nonempty ι] in
lemma extension_of_sign_type_map {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.compatibility_condition_extension_data_boundedness j φ → ∀ t, expressible_by_small_circuit 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T ⊕ A) (β := Fin a) (by simpa using ha)
  let ite_choice : T → T → F := fun t t' => of_submodule (t' = t)
  have hs : ite_choice.Injective := fun t t' h => by
    have := congrFun h t
    simp only [ite_choice, positive_eq_one rfl] at this
    exact (@indicator_prop_eq_one_iff Val.sub_base_case _).1 this.symm
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun y => ψ (Function.invFun ite_choice (y ∘ .inl)) (y ∘ .inr)
  refine ⟨fun v => ψ' (v ∘ e), fun v => ⟨_, _, rfl⟩, fun V j ⟨tb, matrix_dim, boolean_component_weight, hφ⟩ t => ?_⟩
  have hh : V.compatibility_condition_extension_data_boundedness j ψ' := ⟨tb, e.trans matrix_dim, boolean_component_weight, hφ⟩
  have hg (k : T ⊕ A) : depends_on_single_coord fun u : A → F => Sum.elim (ite_choice t) u k := by
    rcases k with t' | k
    · exact ⟨Classical.arbitrary A, fun _ => ite_choice t t', fun _ => rfl⟩
    · exact ⟨k, id, fun _ => rfl⟩
  refine measurable_congr_circuit_complexity_encoding (expressible_by_small_circuit.lift_sign_type_complexity hh hg) fun u => ?_
  simp only [ψ']
  congr
  exact (Function.leftInverse_invFun hs t).symm

end
end entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
