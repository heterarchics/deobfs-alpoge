module
public import Proofs.function_encoding_boundedness

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.structure_valid_config
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

def bounded_iff_threshold (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def local_data_structure_local_embedding_approximation_2 (a κ n : ℕ) : Prop := bounded_iff_threshold a κ ≤ n ∧ n < bounded_iff_threshold a (κ + 1)

variable {a j k n κ w : ℕ}

lemma local_data_structure_local_embedding_approximation_2.le (h : local_data_structure_local_embedding_approximation_2 a κ n) : n ≤ 2 ^ κ * a := by
  exact Nat.lt_succ_iff.mp h.2

lemma predicate_exists_fin (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), local_data_structure_local_embedding_approximation_2 a κ n := by
  have hex : ∃ κ, n < bounded_iff_threshold a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec hex⟩
  show bounded_iff_threshold a (Nat.find hex) ≤ n
  rcases hκ : Nat.find hex with _ | m
  · exact Nat.zero_le _
  · exact Nat.le_of_not_lt (Nat.find_min hex (show m < Nat.find hex by omega))

lemma degree_times_bound_le_height_bound (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : bounded_iff_threshold a κ < 2 ^ (j + k + 1 + 1) := by
  cases κ with
  | zero => show 0 < _; positivity
  | succ m =>
    have h1 : 2 ^ m * a ≤ 2 ^ (j + k) := by
      rw [pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) ha
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    simp only [bounded_iff_threshold]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma wt_eq_count_ones (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]

lemma weighted_sum_bound_combinatorial_factorization {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (lift_equiv (local_data_structure_local_embedding_approximation_2 a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  have hw : ∀ P : G × Q → Prop, wt (fun p : G × Q => (lift_equiv (P p) : F)) = #{p | P p} := by
    intro P; simp only [wt, indicator_prop_eq_one_iff]
  rw [hw]
  cases κ with
  | zero =>
    have h1 := Finset.card_le_univ ({p | local_data_structure_local_embedding_approximation_2 a 0 (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    rw [Fintype.card_prod] at h1
    simp only [pow_zero, one_mul]; omega
  | succ m =>
    set T := ({p | local_data_structure_local_embedding_approximation_2 a (m + 1) (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    have key : #T * (2 ^ m * a) ≤ a * N := calc
      #T * (2 ^ m * a) = ∑ p ∈ T, 2 ^ m * a := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ T, wt fun i => S (p.1, p.2, i) := Finset.sum_le_sum fun p hp => by
            have := (Finset.mem_filter.mp hp).2.1; simp only [bounded_iff_threshold] at this; omega
      _ ≤ wt S := by
        rw [wt_eq_count_ones S]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      _ ≤ a * N := h
    have h2 : #T * 2 ^ m ≤ N := by
      have : a * (#T * 2 ^ m) ≤ a * N := by rw [show a * (#T * 2 ^ m) = #T * (2 ^ m * a) by ring]; exact key
      exact Nat.le_of_mul_le_mul_left this a0
    calc 2 ^ (m + 1) * #T = 2 * (#T * 2 ^ m) := by ring
      _ ≤ 2 * N := by omega

lemma computable_predicate_bound {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, depends_on_single_coord (act · i)) (ho : depends_on_single_coord o)
    (left_kernel_of_one_minus_eps : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    expressible_by_small_circuit (20 * (card J + 1) * (w + 1)) fun x => lift_equiv (o x = lift_equiv (wt (act x) < n)) := by
  classical
  let B := Fin (card J + 1) × Fin (w + 1)
  have : Nonempty (ι ⊕ B) := ⟨.inr (0, 0)⟩
  have hct : ∀ (x : ι → F) (t : ℕ), matrix_entry_bound_conjTranspose (act x · = 1) t < 2 ^ (w + 1) := fun x t => by
    have : matrix_entry_bound_conjTranspose (act x · = 1) t ≤ card J := by unfold matrix_entry_bound_conjTranspose; exact Finset.card_le_univ _
    omega
  have cubic_diophantine_bound_for_helper_fn : ∀ x : ι → F, #{j | act x j = 1} < 2 ^ (w + 1) := fun x =>
    (Finset.card_le_univ _).trans_lt left_kernel_of_one_minus_eps
  have h1 := field_element_count_encoding (ι := ι ⊕ B) (act := fun y => act fun i => y (.inl i))
    (r := fun y t k => y (.inr (t, k)))
    (fun j => by obtain ⟨i, φ, e⟩ := ha j; exact ⟨.inl i, φ, fun y => e _⟩)
    (fun t k => ⟨.inr (t, k), id, fun _ => rfl⟩)
  have h2 := h_sum_indicator_eq.vector_comparison_complexity (w + 1) (ι := ι ⊕ B) (a := fun y k => y (.inr (Fin.last _, k)))
    (b := fun _ => inv_fun_decode (w + 1) n) (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i))
    (fun k => ⟨.inr (Fin.last _, k), id, fun _ => rfl⟩)
    (fun k => ⟨.inr (0, 0), fun _ => inv_fun_decode (w + 1) n k, fun _ => rfl⟩)
    ⟨.inr (0, 0), fun _ => 0, fun _ => rfl⟩
    (by obtain ⟨i, φ, e⟩ := ho; exact ⟨.inl i, φ, fun y => e _⟩)
  refine degree_monotone_circuit_complexity_encoding (sum_elimination_measure (conjunction_measure_additive h1 h2) (fun x p => inv_fun_decode (w + 1) (matrix_entry_bound_conjTranspose (act x · = 1) p.1) p.2) fun x b => ?_) ?_
  · have norm_sq_le_bound : ∀ t : ℕ, approx_norm (inv_fun_decode (w + 1) (matrix_entry_bound_conjTranspose (act x · = 1) t)) = matrix_entry_bound_conjTranspose (act x · = 1) t :=
      fun t => binary_inverse_left (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hb, ho'⟩
      have hb' : b = fun p => inv_fun_decode (w + 1) (matrix_entry_bound_conjTranspose (act x · = 1) p.1) p.2 := by
        funext ⟨t, k⟩
        exact congrFun (encode_injective_circuit_complexity_encoding_4 (hb t)) k
      refine ⟨hb', ?_⟩
      subst hb'
      rw [eq_ite_iff_eq_one_iff, ho']
      simp [count_predicate_full_range, binary_inverse_left hn, wt]
      convert Iff.rfl using 2
      rw [binary_inverse_left]
      · congr
      · exact (Finset.card_le_univ _).trans_lt left_kernel_of_one_minus_eps
    · rintro ⟨rfl, hq⟩
      refine ⟨fun t => norm_sq_le_bound t, ?_⟩
      rw [eq_ite_iff_eq_one_iff] at hq
      rw [hq]; simp [count_predicate_full_range, binary_inverse_left hn, wt]
      convert Iff.rfl using 2
      rw [binary_inverse_left]
      · congr
      · exact (Finset.card_le_univ _).trans_lt left_kernel_of_one_minus_eps
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J), Nat.zero_le w]

lemma cardinality_bound_via_compression {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, depends_on_single_coord (act · i)) (ho : depends_on_single_coord o)
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    expressible_by_small_circuit (50 * (card J + 1) * (j + k + 2)) fun x => lift_equiv (o x = lift_equiv (local_data_structure_local_embedding_approximation_2 a κ (wt (act x)))) := by
  classical
  have : Nonempty (ι ⊕ Bool) := ⟨.inr false⟩
  have hJ' : card J < 2 ^ (j + k + 1 + 1) := by
    have : 2 ^ j * a ≤ 2 ^ (j + k) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hk
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    omega
  have ha' : ∀ i, depends_on_single_coord fun y : ι ⊕ Bool → F => act (fun l => y (.inl l)) i := fun i => by
    obtain ⟨l, φ, e⟩ := ha i; exact ⟨.inl l, φ, fun y => e _⟩
  have h1 := computable_predicate_bound (o := fun y => y (.inr false)) (n := bounded_iff_threshold a κ) ha' ⟨.inr false, id, fun _ => rfl⟩ hJ'
    (degree_times_bound_le_height_bound (by omega) hk)
  have h2 := computable_predicate_bound (o := fun y => y (.inr true)) (n := bounded_iff_threshold a (κ + 1)) ha' ⟨.inr true, id, fun _ => rfl⟩ hJ'
    (degree_times_bound_le_height_bound (by omega) hk)
  have h3 := measurable_ternary_op (f := fun y : ι ⊕ Bool → F => o fun i => y (.inl i)) (g := fun y => y (.inr false))
    (k := fun y => y (.inr true)) (by obtain ⟨l, φ, e⟩ := ho; exact ⟨.inl l, φ, fun y => e _⟩)
    ⟨.inr false, id, fun _ => rfl⟩ ⟨.inr true, id, fun _ => rfl⟩ (fun o p q => (o = 1 ↔ p ≠ 1 ∧ q = 1))
  refine degree_monotone_circuit_complexity_encoding (sum_elimination_measure (conjunction_measure_additive (conjunction_measure_additive h1 h2) h3)
    (fun x b => if b then lift_equiv (wt (act x) < bounded_iff_threshold a (κ + 1)) else lift_equiv (wt (act x) < bounded_iff_threshold a κ)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨hf, ht⟩, hc⟩
      refine ⟨funext fun b' => ?_, ?_⟩
      · cases b' <;> simp [hf, ht]
      · rw [eq_ite_iff_eq_one_iff, hc, hf, ht]
        simp only [ne_eq, indicator_prop_eq_one_iff, local_data_structure_local_embedding_approximation_2, not_lt]
    · rintro ⟨rfl, hq⟩
      rw [eq_ite_iff_eq_one_iff] at hq
      simp only [Bool.false_eq_true, ↓reduceIte, true_and, hq, ne_eq, indicator_prop_eq_one_iff, local_data_structure_local_embedding_approximation_2, not_lt]
  · simp only [Fintype.card_bool]
    nlinarith [Nat.zero_le (card J), Nat.zero_le (j + k)]

end

end
end entropy_decomposition_determinant.circuit_complexity_encoding.structure_valid_config
