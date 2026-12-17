module

public import Proofs.binary_expansion_data
public import Proofs.poly_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord normed_field_to_absolute_value_eq_norm inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev weight_support_and_adic_conditions := Fin 3 ⊕ Bool
abbrev fail {solution_structure_valuation_derivation_core : Type} : weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core := .inl (.inr true)

variable {J z κ : ℕ} {closed_ball_in_X solution_structure_valuation_derivation_core : Type} [Fintype closed_ball_in_X] [Fintype solution_structure_valuation_derivation_core]

def bool_injection (st : term_index_type J z) (f : weight_support_and_adic_conditions) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def field_element_from_index (nm : term_index_type J z ↪ (solution_structure_valuation_derivation_core → F)) (st : term_index_type J z) : weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F := Sum.elim (fun f => ite_one_zero (bool_injection st f)) (nm st)

lemma encode_state_injective (nm : term_index_type J z ↪ (solution_structure_valuation_derivation_core → F)) : (field_element_from_index nm).Injective := fun a b h =>
  nm.injective (funext fun i => congrFun h (.inr i))
lemma encode_state_inl_eq_one_iff (nm : term_index_type J z ↪ (solution_structure_valuation_derivation_core → F)) (st : term_index_type J z) (f : weight_support_and_adic_conditions) : field_element_from_index nm st (.inl f) = 1 ↔ bool_injection st f :=
  @bool_to_field_eq_one_iff_circuit_complexity_encoding_3 Val.valuation_trivial _

def count_ones (c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F) (f : weight_support_and_adic_conditions) : ℕ := #{b | c b (.inl f) = 1}
def lower_bound_complexity_degree_bounds (κ m : ℕ) (s : optional_bool) (f : weight_support_and_adic_conditions) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def upper_bound_complexity_degree_bounds (κ m : ℕ) (s : optional_bool) (f : weight_support_and_adic_conditions) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def count_in_range (κ : ℕ) (s : optional_bool) (c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F) : Prop :=
  ∀ f, lower_bound_complexity_degree_bounds κ (card closed_ball_in_X) s f ≤ count_ones c f ∧ count_ones c f ≤ upper_bound_complexity_degree_bounds κ (card closed_ball_in_X) s f

lemma count_in_range.fail_count_le_2kappa {c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F} (h : count_in_range κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma count_ones_le_card (c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F) (f : weight_support_and_adic_conditions) : count_ones c f ≤ card closed_ball_in_X := card_le_univ _

lemma count_in_range_iff (nm : term_index_type J z ↪ (solution_structure_valuation_derivation_core → F)) (s : optional_bool) (st : closed_ball_in_X → term_index_type J z) :
    count_in_range κ s (fun b => field_element_from_index nm (st b)) ↔ valid_row_add_condition κ s st := by
  have e1 : ∀ c, count_ones (fun b => field_element_from_index nm (st b)) (.inl c) = Q_to_B st c := fun c => by
    simp only [count_ones, Q_to_B, encode_state_inl_eq_one_iff]; convert rfl; rfl
  have e2 : count_ones (fun b => field_element_from_index nm (st b)) (.inr false) ≤ 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [count_ones, encode_state_inl_eq_one_iff, bool_injection]
  have ratio_bilinear_derivation_difference : card closed_ball_in_X ≤ count_ones (fun b => field_element_from_index nm (st b)) (.inr true) ↔ ∀ b j, st b ≠ .inl j := by
    rw [(count_ones_le_card _ _).ge_iff_eq, count_ones, ← card_univ, card_filter_eq_iff]
    simp [encode_state_inl_eq_one_iff, bool_injection]
  have bounded_rational_projection_from_linear_map : (∀ b, st b ≠ .inr none) → Q_to_B st 2 = 0 →
      count_ones (fun b => field_element_from_index nm (st b)) (.inr true) ≤ Q_to_B st 0 + Q_to_B st 1 := fun h h2 => by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [Q_to_B, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_exists] at h2
    simp only [encode_state_inl_eq_one_iff, mem_filter, mem_univ, true_and, bool_injection, Sum.elim_inr, cond, mem_union] at hb ⊢
    rcases e : st b with j | _ | ⟨c, k⟩
    · exact absurd e (hb j)
    · exact absurd e (h b)
    · fin_cases c
      exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, absurd e (h2 k)]
  have l := count_ones_le_card fun b => field_element_from_index nm (st b)
  have relative_measure_of_cell_submodule := l (.inl 0); have l1 := l (.inl 1); have height_2_decomposition := l (.inl 2)
  have height_2_forces_zero := l (.inr true); have decompose_height4_element := l (.inr false)
  rw [e1] at relative_measure_of_cell_submodule l1 height_2_decomposition
  rcases s with _ | _ | _ <;>
    simp only [count_in_range, valid_row_add_condition, lower_bound_complexity_degree_bounds, upper_bound_complexity_degree_bounds, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, Option.elim, cond,
      Sum.elim_inl, Sum.elim_inr, e1, e2, ratio_bilinear_derivation_difference, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      IsEmpty.forall_iff, zero_le, true_and, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · refine ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, ?_⟩⟩
    have := bounded_rational_projection_from_linear_map h.1 h.2.1
    omega
  · exact ⟨fun h => ⟨h.2.2.1, by omega⟩, fun h => ⟨by omega, decompose_height4_element, h.1, height_2_forces_zero⟩⟩
  · exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, height_2_forces_zero⟩⟩

lemma sum_reindex_complexity_degree_bounds (nm : term_index_type J z ↪ (solution_structure_valuation_derivation_core → F)) (s : optional_bool) (T : closed_ball_in_X → (weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F) → nnreal_weighted_index)
    (hT : ∀ b c, (¬ ∃ st, field_element_from_index nm st = c) → T b c = 0) :
    ∑ c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F, ite_one_zero (count_in_range κ s c) * ∏ b, T b (c b) =
      ∑ st : closed_ball_in_X → term_index_type J z, ite_one_zero (valid_row_add_condition κ s st) * ∏ b, T b (field_element_from_index nm (st b)) := by
  refine (Fintype.sum_of_injective (fun (st : closed_ball_in_X → term_index_type J z) b => field_element_from_index nm (st b))
    (fun a b h => funext fun i => encode_state_injective nm (congrFun h i)) _ _ (fun c hc => ?_) fun st => ?_).symm
  · by_contra kernel_nonzero_3
    have : ∀ b, ∃ st, field_element_from_index nm st = c b := fun b => by
      by_contra h
      exact kernel_nonzero_3 (by rw [prod_eq_zero (mem_univ b) (hT b _ h), mul_zero])
    choose st hst using this
    exact hc ⟨st, funext hst⟩
  · rw [prop_to_field_indicator_iff (count_in_range_iff nm s st)]

variable [Val] {ι : Type} [Nonempty ι]

lemma exists_sparse_set {w : ℕ} {act : (ι → F) → closed_ball_in_X → F} (ha : ∀ j, depends_on_single_coord (act · j)) (hw : card closed_ball_in_X < 2 ^ (w + 1))
    (lo hi : ℕ) : expressible_by_small_circuit (40 * (card closed_ball_in_X + 1) * (w + 1)) fun x =>
      ite_one_zero (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hlo : lo ≤ card closed_ball_in_X
  · refine (measurable_and (encode_counting_constraint (n := card closed_ball_in_X - lo) (fun j => (ha j).map (· + 1)) hw (by omega))
      (encode_counting_constraint (n := min hi (card closed_ball_in_X)) ha hw (by omega))).mono (le_of_eq (by ring)) fun x => prop_to_field_indicator_iff ?_
    have h1 := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    have h2 : #{b | act x b + 1 = 1} = #{b | ¬ act x b = 1} := by
      congr 1; ext b; rcases field_element_is_zero_or_one (act x b) with h | h <;> simp [h]
    have h3 : ∀ a : closed_ball_in_X → F, residue_ball_center (a · = 1) (card closed_ball_in_X) = #{b | a b = 1} := fun a => by rw [full_count_equals_card]; convert rfl
    rw [h3, h3, h2]
    rw [card_univ] at h1
    omega
  · refine (measurable_ternary_op (depends_on_single_coord.const 0) (depends_on_single_coord.const 0) (depends_on_single_coord.const 0) fun _ _ _ => False).mono
      (Nat.mul_pos (by omega) (by omega)) fun x => prop_to_field_indicator_iff ⟨False.elim, fun h => ?_⟩
    exact hlo (h.1.trans (card_le_univ _))

lemma exists_count_in_range {w : ℕ} {c : (ι → F) → closed_ball_in_X → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F} (hc : ∀ j k, depends_on_single_coord (c · j k)) (hw : card closed_ball_in_X < 2 ^ (w + 1))
    (s : optional_bool) : expressible_by_small_circuit (200 * (card closed_ball_in_X + 1) * (w + 1)) fun x => ite_one_zero (count_in_range κ s (c x)) :=
  degree_monotone_circuit_complexity_encoding (measurable_forall fun f : weight_support_and_adic_conditions => exists_sparse_set (fun j => hc j (.inl f)) hw _ _) (le_of_eq (by simp; ring))

omit [Val] [Nonempty ι] in
lemma exists_sign_type_lift_with_monotonicity {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.compatibility_condition_extension_data_boundedness j φ → ∀ t, expressible_by_small_circuit 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ : Nonempty (T ⊕ A ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let pick_element : T → T → F := fun t => Pi.single t 1
  have hs : pick_element.Injective := fun t t' h => by
    by_contra kernel_nonzero_3
    simpa [pick_element, kernel_nonzero_3] using congrFun h t
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun v => ψ (Function.invFun pick_element fun t => v (.inl t)) fun k => v (.inr k)
  refine ⟨fun v => ψ' fun k => v (e k), fun v => ⟨_, _, rfl⟩, fun V j ⟨t₀, e', h1, h2⟩ t => ?_⟩
  have hV : V.compatibility_condition_extension_data_boundedness j ψ' := ⟨t₀, e.trans e', h1, h2⟩
  refine measurable_congr_circuit_complexity_encoding (expressible_by_small_circuit.local_factor_poly hV (g := fun u => Sum.elim (pick_element t) u) ?_) fun u => ?_
  · rintro (k | k); exacts [depends_on_single_coord.const _, depends_on_single_coord.block_to_move _]
  · simp only [ψ', Sum.elim_inl, Sum.elim_inr]
    rw [Function.leftInverse_invFun hs t]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
