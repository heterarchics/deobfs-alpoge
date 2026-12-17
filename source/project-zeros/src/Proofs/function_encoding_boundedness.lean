module

public import Proofs.low_complexity_decomposition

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
variable [Val]
variable {ι κ : Type} {s s' : ℕ}


lemma composition_of_bounded_functions {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, depends_on_single_coord (g · k))
    (Φ : (K → F) → valuation_and_derivative_properties) (hΦ : ∀ x, is_sign_type_value (Φ x) := by tactic_2) :
    expressible_by_small_circuit (8 * 2 ^ card K) fun x => Φ (g x) := by
  exact (bounded_function_complexity K Φ hΦ).comp hg
lemma equality_indicator_bound {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, depends_on_single_coord (f · k))
    (hg : ∀ k, depends_on_single_coord (g · k)) :
    expressible_by_small_circuit (card K) fun x => of_submodule (f x = g x) := by
  exact (universal_quantifier_measure_bound fun k => measurable_ternary_op (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp)
    fun x => prop_to_field_indicator_iff funext_iff.symm
lemma encode_cons_decompose {n} (c : Fin (n + 1) → F) : fin_function_fin_equiv_combinatorics c = (c 0).val + 2 * fin_function_fin_equiv_combinatorics fun i => c i.succ := by
  simp only [encode_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
lemma encode_injective_circuit_complexity_encoding_4 {n k} {a : Fin n → F} (h : fin_function_fin_equiv_combinatorics a = k) : a = inv_fun_decode n k := by
  subst h; exact encoding_injective_combinatorics (binary_inverse_left (encoding_bounded_by_power a)).symm

lemma sum_encoding_bound_circuit_complexity_encoding [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, depends_on_single_coord (a · j i)) (ho : ∀ i, depends_on_single_coord (o · i)) :
    expressible_by_small_circuit (300 * (card J + 1) * (w + 1)) fun x => of_submodule (fin_function_fin_equiv_combinatorics (o x) = ∑ j, fin_function_fin_equiv_combinatorics (a x j)) := by
  suffices H : ∀ (S : Finset J) {ι : Type} [Nonempty ι] {a : (ι → F) → J → Fin w → F}
      {o : (ι → F) → Fin w → F}, (∀ j i, depends_on_single_coord (a · j i)) → (∀ i, depends_on_single_coord (o · i)) →
      expressible_by_small_circuit (300 * (#S + 1) * (w + 1)) fun x => of_submodule (fin_function_fin_equiv_combinatorics (o x) = ∑ j ∈ S, fin_function_fin_equiv_combinatorics (a x j)) by
    simpa using H univ ha ho
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine (field_element_equality_decoding w (a := o) (b := o) (c := o) (ci := fun _ => 0) ho ho ho (depends_on_single_coord.const _)).mono
      (by simp; omega) fun x => prop_to_field_indicator_iff ?_
    simp
  | @insert j S hj ih =>
    intro ι _ a o ha ho
    refine degree_monotone_circuit_complexity_encoding (sum_elimination_measure (B := Fin w) (conjunction_measure_additive (ih (a := fun y => a fun i => y (.inl i))
      (o := fun y i => y (.inr i)) (fun j i => (ha j i).reindex_2 _) fun i => depends_on_single_coord.block_to_move _)
      (field_element_equality_decoding w (a := fun y => a (fun i => y (.inl i)) j) (b := fun y i => y (.inr i))
        (c := fun y => o fun i => y (.inl i)) (ci := fun _ => 0) (fun i => (ha j i).reindex_2 _)
        (fun i => depends_on_single_coord.block_to_move _) (fun i => (ho i).reindex_2 _) (depends_on_single_coord.const _)))
      (fun x => inv_fun_decode w (∑ j ∈ S, fin_function_fin_equiv_combinatorics (a x j))) fun x b => ?_) (by simp [hj]; nlinarith)
    simp only [Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, add_zero, Finset.sum_insert hj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨encode_injective_circuit_complexity_encoding_4 h1, by rw [← h1]; exact h2⟩
    · rintro ⟨rfl, h2⟩
      have : ∑ j ∈ S, fin_function_fin_equiv_combinatorics (a x j) < 2 ^ w := by have := encoding_bounded_by_power (o x); omega
      rw [binary_inverse_left this]; exact ⟨rfl, h2⟩

def box_expand {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma encode_pad_preserves {n w} (h : n ≤ w) (a : Fin n → F) : fin_function_fin_equiv_combinatorics (box_expand w a) = fin_function_fin_equiv_combinatorics a := by
  let g : ℕ → ℕ := fun j => if h : j < n then (a ⟨j, h⟩).val * 2 ^ j else 0
  have e1 : fin_function_fin_equiv_combinatorics (box_expand w a) = ∑ j ∈ range w, g j := by
    rw [encode_eq_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [box_expand, g]; split_ifs <;> simp
  have e2 : fin_function_fin_equiv_combinatorics a = ∑ j ∈ range n, g j := by
    rw [encode_eq_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
  rw [e1, e2]
  exact (Finset.sum_subset (range_mono h) fun j _ hj =>
    by simp only [g, dif_neg (by simpa using hj : ¬ j < n)]).symm
lemma pad_preserves_bounded [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, depends_on_single_coord (a · i)) (i) :
    depends_on_single_coord fun x => box_expand w (a x) i := by
  unfold box_expand; exact depends_on_single_coord.if_else_measurable (fun _ => h _) fun _ => depends_on_single_coord.const 0

lemma group_encoding_reduction {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (boolean_component_weight : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : expressible_by_small_circuit s fun x : ι ⊕ G × Fin w → F =>
      of_submodule (∀ g, fin_function_fin_equiv_combinatorics (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : expressible_by_small_circuit s' fun x : ι ⊕ G × Fin w → F =>
      of_submodule (p (fun i => x (.inl i)) fun g => fin_function_fin_equiv_combinatorics fun i => x (.inr (g, i)))) :
    expressible_by_small_circuit (card G * w + (s + s')) fun x => of_submodule (p x (v x)) := by
  have hv' : ∀ x g, fin_function_fin_equiv_combinatorics (inv_fun_decode w (v x g)) = v x g := fun x g => binary_inverse_left (boolean_component_weight x g)
  refine degree_monotone_circuit_complexity_encoding (sum_elimination_measure (conjunction_measure_additive h h') (fun x q => inv_fun_decode w (v x q.1) q.2) fun x b => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (encode_injective_circuit_complexity_encoding_4 (hb q.1)) q.2,
    by rintro rfl g; exact hv' x g⟩).trans (and_congr_right ?_)
  rintro rfl; simp [hv']

lemma function_composition_bound [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, depends_on_single_coord (a · j k)) (ho : ∀ j k, depends_on_single_coord (o · j k))
    (hg : ∀ j k, depends_on_single_coord (g · j k)) :
    expressible_by_small_circuit (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => of_submodule (∀ j, o x j = g x (a x j)) := by
  refine (tag_value_consistency_decidable_in_bounded_steps ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id)
    (fun x => Sum.elim (o x) (g x)) (by simpa using h)
    (by rintro (j | y) k; exacts [ha j k, depends_on_single_coord.const _])
    (by rintro (j | y) k; exacts [ho j k, hg y k])).mono (by simp)
    fun x => prop_to_field_indicator_iff ⟨fun H j => H (.inl j) (.inr (a x j)) rfl, ?_⟩
  rintro H (j | y) (j' | y') e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e ⊢
  · rw [H, H, e]
  · rw [H, e]
  · rw [H, e]
  · rw [e]

lemma count_nonzero_bound {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F}
    (ha : ∀ j, depends_on_single_coord (act · j)) (left_kernel_of_one_minus_eps : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    expressible_by_small_circuit (20 * (card J + 1) * (w + 1)) fun x => of_submodule (product_bound_theta_110 (act x · = 1) (card J) ≤ n) := by
  haveI : Nonempty (ι ⊕ Fin (card J + 1) × Fin (w + 1)) := ⟨.inr (0, 0)⟩
  have hct : ∀ x t, product_bound_theta_110 (act x · = 1) t < 2 ^ (w + 1) := fun x t =>
    (card_le_univ _).trans_lt left_kernel_of_one_minus_eps
  refine degree_monotone_circuit_complexity_encoding (sum_elimination_measure (conjunction_measure_additive (field_element_count_encoding (act := fun y => act fun i => y (.inl i))
      (r := fun y t k => y (.inr (t, k))) (fun j => (ha j).reindex_2 _) fun t k => depends_on_single_coord.block_to_move _)
    (h_sum_indicator_eq.vector_comparison_complexity (w + 1) (a := fun y k => y (.inr (Fin.last _, k)))
      (b := fun _ => inv_fun_decode (w + 1) n) (ci := fun _ => 1) (co := fun _ => 1) (fun k => depends_on_single_coord.block_to_move _)
      (fun k => depends_on_single_coord.const _) (depends_on_single_coord.const _) (depends_on_single_coord.const _)))
    (fun x q => inv_fun_decode (w + 1) (product_bound_theta_110 (act x · = 1) q.1) q.2) fun x b => ?_) ?_
  · have hv' : ∀ t, fin_function_fin_equiv_combinatorics (inv_fun_decode (w + 1) (product_bound_theta_110 (act x · = 1) t)) = product_bound_theta_110 (act x · = 1) t :=
      fun t => binary_inverse_left (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (encode_injective_circuit_complexity_encoding_4 (hb q.1)) q.2,
      by rintro rfl t; exact hv' t⟩).trans (and_congr_right ?_)
    rintro rfl
    simp [hv', binary_inverse_left hn, ← le_iff_lt_or_eq]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J * w)]

lemma four_argument_predicate_bound {ι : Type} {a b c e : (ι → F) → F} (ha : depends_on_single_coord a) (hb : depends_on_single_coord b) (hc : depends_on_single_coord c) (he : depends_on_single_coord e)
    (p : F → F → F → F → Prop) : expressible_by_small_circuit 128 fun x => of_submodule (p (a x) (b x) (c x) (e x)) := by
  exact (composition_of_bounded_functions (K := Bool × Bool) (g := fun x k => match k with
    | (false, false) => a x | (false, true) => b x | (true, false) => c x | (true, true) => e x)
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun y =>
      of_submodule (p (y (false, false)) (y (false, true)) (y (true, false)) (y (true, true)))).mono
    (by simp) fun x => rfl
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma extend_congr_on_support (h : ∀ j, S j → v j = v' j) : nth_element S v = nth_element S v' := by
  funext i; unfold nth_element; split_ifs with hi
  · exact h _ hi.choose_spec.1
  · rfl
lemma sectional_currying {K : Type} (v : J → K → F) (i k) : nth_element S v i k = nth_element S (v · k) i := by
  unfold nth_element; split_ifs <;> rfl
lemma indicator_prop_eq_one_iff {p : Prop} : (of_submodule p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [of_submodule, hp]
end
lemma extend_injective_iff_circuit_complexity_encoding_3 {α β : Type} (s : α ↪ β) (f g : α → F) :
    (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔ ∀ a, f a = g a := by
  simp only [← funext_iff]; exact (Function.extend_injective s.injective 0).eq_iff
lemma extend_compose_factorization {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    depends_on_single_coord fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := by
  unfold Function.extend; exact depends_on_single_coord.if_else_measurable (fun _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.const 0

lemma sum_elim_shift_preserves_bound {D : Type} {Φ : (D ⊕ ι → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit s Φ) (d : D → F) :
    expressible_by_small_circuit (s + 2) fun x => Φ (Sum.elim d x) := by
  haveI : Nonempty (ι ⊕ Unit) := ⟨.inr ()⟩
  refine (measurable_sum_elim (B := Unit) ((measurable_ternary_op (depends_on_single_coord.block_to_move (.inr ())) (depends_on_single_coord.block_to_move (.inr ())) (depends_on_single_coord.block_to_move (.inr ()))
    fun a _ _ => a = 0).mul (h.comp (g := fun y : ι ⊕ Unit → F => Sum.elim d fun i => y (.inl i))
      (by rintro (j | i); exacts [depends_on_single_coord.const _, depends_on_single_coord.block_to_move _])))).mono
    (by rw [Fintype.card_unit]; omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit F) _ (fun c => of_submodule (c = 0) * Φ (Sum.elim d x))
    fun _ => rfl).trans (by simp)

lemma polynomial_dominated_by_exponential (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt (2 * a) one_lt_two).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨N + κ + 2, fun b hb => ?_⟩
  have h1 : ((b : ℝ) ^ (2 * a) / 2 ^ b) < 1 := hN b (by omega)
  rw [div_lt_one (by positivity)] at h1
  have h3 : κ * b + 2 ≤ b ^ 2 := by nlinarith [Nat.mul_le_mul_right b (show κ + 2 ≤ b by omega)]
  calc (κ * b + 2) ^ a ≤ (b ^ 2) ^ a := Nat.pow_le_pow_left h3 a
    _ = b ^ (2 * a) := by rw [← pow_mul]
    _ ≤ 2 ^ b := by exact_mod_cast h1.le

lemma ite_complexity_bound_circuit_complexity_encoding {Φ Ψ : (ι → F) → valuation_and_derivative_properties} {b : (ι → F) → F} (hb : depends_on_single_coord b) (h : expressible_by_small_circuit s Φ) (h' : expressible_by_small_circuit s' Ψ) :
    expressible_by_small_circuit (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x := by
  refine ((support_restriction_preserves_condition _ _ _ _ hb h).mul (support_restriction_preserves_condition _ _ _ _ (hb.map (· + 1)) h')).mono le_rfl fun x => ?_
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (b x) with e | e <;>
    simp [e, show (1 + 1 : F) ≠ 1 by decide]

lemma ite_indicator_decomposition (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then of_submodule p else of_submodule q : valuation_and_derivative_properties) = of_submodule ((c → p) ∧ (¬ c → q)) := by
  by_cases hc : c <;> simp [hc]
lemma bounded_functional_complexity {A : ℕ} {Φ : (ι → F) → valuation_and_derivative_properties} (h : depends_on_finitely_many_coords A Φ) (hΦ : ∀ x, is_sign_type_value (Φ x) := by tactic_2) :
    expressible_by_small_circuit (8 * 2 ^ A) Φ := by
  obtain ⟨S, hS, h_approx_16⟩ := h
  refine degree_monotone_circuit_complexity_encoding (s := 8 * 2 ^ Fintype.card S) (measurable_congr_circuit_complexity_encoding (composition_of_bounded_functions (K := S)
    (g := fun (x : ι → F) k => x k) (fun k => depends_on_single_coord.block_to_move _)
    (fun y => Φ fun i => if h : i ∈ S then y ⟨i, h⟩ else 0) fun y => hΦ _)
      fun x => h_approx_16 x (fun i => if h : i ∈ S then x i else 0) fun i hi => by rw [dif_pos hi]) ?_
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right two_pos (by simpa using hS))
lemma sum_extend_embedding_reindex {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → valuation_and_derivative_properties) :
    ∑ y, of_submodule (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) := by
  refine (Fintype.sum_of_injective (fun y => Function.extend e y 0) (fun y z h => ?_) _ _
    (fun y hy => ?_) fun y => ?_).symm
  · ext a; simpa [e.injective.extend_apply] using congrFun h (e a)
  · by_contra kernel_nonzero_2
    refine hy ⟨fun a => y (e a), funext fun p => ?_⟩
    by_cases hp : ∃ a, e a = p
    · obtain ⟨a, rfl⟩ := hp; exact e.injective.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hp).trans (prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul kernel_nonzero_2) p hp).symm
  · have hz : ∀ p, (¬ ∃ a, e a = p) → Function.extend e y 0 p = 0 :=
      fun p hp => Function.extend_apply' _ _ _ hp
    rw [positive_eq_one hz, one_mul]

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def is_pow_of_succ (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_sum_elim_split {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → valuation_and_derivative_properties) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  exact sum_split_sum_type_circuit_complexity_encoding_2 f
lemma binary_field_element_circuit_complexity_encoding_3 (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

end
end entropy_decomposition_determinant.circuit_complexity_encoding
