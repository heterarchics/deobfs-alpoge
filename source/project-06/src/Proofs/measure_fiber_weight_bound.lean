module

public import Proofs.combined_choice_construction

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace combined_choice_construction
open bounded_approximation_arrays
variable [Val] {ι J J' R coproduct_type P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma measure_conjunction_bound {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, expressible_by_small_circuit (s j) fun x => is_unit_of_is_unit_submodule (p j x)) :
    expressible_by_small_circuit (∑ j, s j) fun x => is_unit_of_is_unit_submodule (∀ j, p j x) := measurable_congr_circuit_complexity_encoding (expressible_by_small_circuit.finite_product_polynomials h) fun _ => (prod_ite_eq_ite_all _).symm

lemma measure_product_bound_combined_choice_construction {s : J → ℕ} {Θ : J → (bool_vec T → ι → F) → nnreal_weighted_index} (h : ∀ j, expressible_by_small_shifted_circuit (s j) (Θ j)) :
    expressible_by_small_shifted_circuit (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, expressible_by_small_shifted_circuit (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact complexity_monotone_extension (frobenius_power_apply.loc (constant_one_is_low_complexity (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih => exact complexity_monotone_extension (frobenius_power_apply.mul (h j) ih) (by simp [hj]) fun _ => prod_insert hj
  exact key univ

lemma measure_iff_exists_one_bound [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, depends_on_single_coord (a · j)) (ho : depends_on_single_coord o) :
    expressible_by_small_circuit (5 * card J + 1) fun x => is_unit_of_is_unit_submodule (o x = 1 ↔ ∃ j, a x j = 1) := by
  let e := (Fintype.equivFin J).symm
  refine measurable_congr_circuit_complexity_encoding (circuit_complexity_encoding.h_sum_indicator_eq.lexicographic_order_comparison (card J) (a := fun _ => 0) (fun _ => depends_on_single_coord.const _) (fun i => ha (e i)) (depends_on_single_coord.const 0) ho)
    fun x => prop_to_field_indicator_iff (iff_congr Iff.rfl ?_)
  have z : fin_function_fin_equiv_combinatorics (0 : Fin (card J) → F) = 0 := by simp [encode_eq_sum]
  simp only [zero_ne_one, and_false, or_false, z, pos_iff_ne_zero]
  rw [← z, encode_injective_combinatorics.ne_iff, Function.ne_iff, e.surjective.exists]
  exact exists_congr fun i => by rcases field_element_is_zero_or_one (a x (e i)) with h | h <;> simp [h]

lemma encoding_weight_threshold_comparison [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, depends_on_single_coord (a · j)) (ho : depends_on_single_coord o)
    (left_kernel_of_one_minus_eps : card J < 2 ^ w) : expressible_by_small_circuit (1006 * (card J + w + 1)) fun x => is_unit_of_is_unit_submodule (o x = 1 ↔ σ < wt (a x)) := by
  have le : ∀ x, wt (a x) ≤ card J := fun x => card_le_univ _
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (B := Fin w) (measurable_and (poly_eq_check (fun j => (ha j).multi_poly_index_map Sum.inl) fun i => depends_on_single_coord.block_to_move (.inr i))
    (circuit_complexity_encoding.h_sum_indicator_eq.lexicographic_order_comparison w (fun i => depends_on_single_coord.const (inv_fun_decode w (min σ (card J)) i)) (fun i => depends_on_single_coord.block_to_move (.inr i)) (depends_on_single_coord.const 0)
      (ho.multi_poly_index_map Sum.inl))) (fun x => inv_fun_decode w (wt (a x))) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false,
    encode_decode_roundtrip_combinatorics ((min_le_right σ _).trans_lt left_kernel_of_one_minus_eps)]
  have e : fin_function_fin_equiv_combinatorics u = wt (a x) ↔ u = inv_fun_decode w (wt (a x)) := ⟨encode_injective_circuit_complexity_encoding_2, fun h => h ▸ encode_decode_roundtrip_combinatorics ((le x).trans_lt left_kernel_of_one_minus_eps)⟩
  rw [← e]
  refine and_congr_right fun h => iff_congr Iff.rfl ?_
  have h' : fin_function_fin_equiv_combinatorics u = wt (a x) := h
  have := le x
  change min σ (card J) < fin_function_fin_equiv_combinatorics u ↔ σ < wt (a x)
  omega

def slice_u (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev approximation_structure_probabilistic_independence_bounds (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // approximation_step_frobenius_approximation_convergence r = some j}

variable {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)}
lemma fiber_weight_equals_sum (κ : R → F) (j) : complexity_card_filter approximation_step_frobenius_approximation_convergence κ j = wt fun r : approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence j => κ r := by
  rw [complexity_card_filter, wt]
  exact (card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext)
    fun r h => by simpa [and_comm] using h).symm
lemma fiber_card_sum_bounded : ∑ j : Fin k × Bool, card (approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence (slice_u i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ (rfl : r = r')
  have e := Option.some.inj (h.symm.trans h')
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : j = j' := Prod.ext (Fin.ext (Nat.add_left_cancel e1)) e2
  rfl
lemma label_range_dichotomy (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, complexity_card_filter approximation_step_frobenius_approximation_convergence κ j = 0) ∨ ∃ i : Fin k × Bool, slice_u i₀ i = j := by
  by_cases h : ∃ r, approximation_step_frobenius_approximation_convergence r = some j
  · obtain ⟨r, h⟩ := h
    have := hl r j h
    exact .inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (by simp only [slice_u]; omega) rfl⟩
  · exact .inl fun κ => card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ q => h ⟨r, q.1⟩)
lemma negation_iff_shifted_weight_exceeds (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ good_function_structure_probabilistic_independence_bounds σ approximation_step_frobenius_approximation_convergence κ ↔ ∃ i : Fin k × Bool, σ < complexity_card_filter approximation_step_frobenius_approximation_convergence κ (slice_u i₀ i) := by
  simp only [good_function_structure_probabilistic_independence_bounds, not_forall, not_le]
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨i, h⟩ => ⟨_, h⟩⟩
  obtain e | ⟨i, rfl⟩ := label_range_dichotomy hl j
  exacts [absurd h (by simp [e]), ⟨i, h⟩]
lemma sum_bound_restriction_to_shifted (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, complexity_card_filter approximation_step_frobenius_approximation_convergence (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, complexity_card_filter approximation_step_frobenius_approximation_convergence (κ q) (slice_u i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  obtain e | ⟨i, rfl⟩ := label_range_dichotomy hl j
  exacts [by simp [e], h i]

lemma counting_non_satisfying_bound {σ₁ N : ℕ} (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, complexity_card_filter approximation_step_frobenius_approximation_convergence (κ q) j ≤ σ) : count_ones (fun q => ¬ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence (κ q)) ≤ N := by
  refine Nat.le_of_mul_le_mul_left (c := σ₁ + 1) ?_ σ₁.succ_pos
  calc (σ₁ + 1) * count_ones (fun q => ¬ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence (κ q))
      ≤ ∑ q, ∑ i : Fin k × Bool, complexity_card_filter approximation_step_frobenius_approximation_convergence (κ q) (slice_u i₀ i) := by
        rw [count_ones, card_filter, mul_sum]
        refine sum_le_sum fun q _ => ?_
        split_ifs with a
        · simp
        · obtain ⟨i, hi⟩ := (negation_iff_shifted_weight_exceeds hl _).1 a
          exact (mul_one _).le.trans (hi.succ_le.trans
            (single_le_sum (f := fun i => complexity_card_filter approximation_step_frobenius_approximation_convergence (κ q) (slice_u i₀ i)) (fun _ _ => zero_le) (mem_univ i)))
    _ ≤ ∑ i : Fin k × Bool, σ := by rw [sum_comm]; exact sum_le_sum fun i _ => hκ _
    _ ≤ (σ₁ + 1) * N := by simp; nlinarith

lemma encoding_negated_weight_condition [Nonempty ι] (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, depends_on_single_coord (κ · r)) (ho : depends_on_single_coord o) :
    expressible_by_small_circuit (3000 * (card R + (k + 1) * (w + 1))) fun x => is_unit_of_is_unit_submodule (o x = 1 ↔ ¬ good_function_structure_probabilistic_independence_bounds σ approximation_step_frobenius_approximation_convergence (κ x)) := by
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (B := Fin k × Bool) (measurable_and (measure_conjunction_bound fun i => encoding_weight_threshold_comparison (σ := σ)
    (fun r : approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence (slice_u i₀ i) => (hκ r).multi_poly_index_map Sum.inl) (depends_on_single_coord.block_to_move (.inr i)) ((Fintype.card_subtype_le _).trans_lt hR))
    (measure_iff_exists_one_bound (fun i => depends_on_single_coord.block_to_move (.inr i)) (ho.multi_poly_index_map Sum.inl))) (fun x i => is_unit_of_is_unit_submodule (σ < complexity_card_filter approximation_step_frobenius_approximation_convergence (κ x) (slice_u i₀ i)))
    fun x u => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← fiber_weight_equals_sum, funext_iff, eq_one_iff_prop, negation_iff_shifted_weight_exceeds hl]
    exact and_congr_right fun h => by simp only [h]
  · have := fiber_card_sum_bounded (approximation_step_frobenius_approximation_convergence := approximation_step_frobenius_approximation_convergence) (k := k) (i₀ := i₀)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith [Nat.zero_le (k * w)]

lemma encoding_universal_sum_bound {Q : Type} [Fintype Q] (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, depends_on_single_coord (κ · q r)) :
    expressible_by_small_shifted_circuit (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : bool_vec T → ι → F =>
      is_unit_of_is_unit_submodule (∀ j, ∑ q : bool_vec T × Q, complexity_card_filter approximation_step_frobenius_approximation_convergence (κ (x q.1) q.2) j ≤ σ) := by
  refine complexity_monotone_extension (measure_product_bound_combined_choice_construction fun i : Fin k × Bool => poly_count_leq (J := Q × approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence (slice_u i₀ i))
    (fun p => hκ p.1 p.2) σ ?_) ?_ fun x => ?_
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans hQ
  · have := Nat.mul_le_mul_left (card Q) (fiber_card_sum_bounded (approximation_step_frobenius_approximation_convergence := approximation_step_frobenius_approximation_convergence) (k := k) (i₀ := i₀))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith
  · rw [prod_ite_eq_ite_all, sum_bound_restriction_to_shifted hl]
    simp only [fiber_weight_equals_sum, wt, card_filter, Fintype.sum_prod_type]

def sign_to_pair (e : coproduct_type ≃ Fin w) (n : ℕ) (t : coproduct_type) : F := inv_fun_decode w n (e t)
lemma encode_nat_iff (e : coproduct_type ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : coproduct_type → F) :
    t = sign_to_pair e n ↔ fin_function_fin_equiv_combinatorics (fun i => t (e.symm i)) = n := by
  refine ⟨fun q => by simpa [q, sign_to_pair] using encode_decode_roundtrip_combinatorics h, fun q => funext fun i => ?_⟩
  simpa [sign_to_pair] using congrFun (encode_injective_circuit_complexity_encoding_2 q) (e i)
lemma encode_nat_injective (e : coproduct_type ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, sign_to_pair e a = sign_to_pair e b → a = b :=
  fun a ha b hb q => ((encode_nat_iff e (ha.trans_le h) _).1 rfl).symm.trans ((encode_nat_iff e (hb.trans_le h) _).1 q)

lemma encoding_pair_comparison [Nonempty ι] [Fintype coproduct_type] (e : coproduct_type ≃ Fin w) (left_kernel_of_one_minus_eps : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ coproduct_type → F} {c' : (ι → F) → J' → Bool ⊕ coproduct_type → F} (hc : ∀ j t, depends_on_single_coord (c · j t))
    (hc' : ∀ j t, depends_on_single_coord (c' · j t)) :
    expressible_by_small_circuit (10 * (card J + card J' + 1) * (w + 1)) fun x => is_unit_of_is_unit_submodule (choice_fn_consistency (sign_to_pair e) (c x) (c' x)) := by
  have lt : ∀ (S : J → Prop) t, norm_ratio_bound_special S t < 2 ^ w := fun S t => (card_le_univ _).trans_lt left_kernel_of_one_minus_eps
  have v : ∀ t, depends_on_single_coord fun x : ι ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
  refine (encode_group_function_constraint (G := Fin (card J + 1)) (v := fun x g => norm_ratio_bound_special (c x · (.inl true) = 1) g) (fun x g => lt _ _)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        fin_function_fin_equiv_combinatorics (fun i => c x j (.inr (e.symm i))) = n (Fintype.equivFin J j).castSucc) ∧
      ∀ j, (c' x j (.inl false) = 1 ∧ (fun t => c' x j (.inr t)) = sign_to_pair e (equiv_fin_index_combined_choice_construction j)) ∧
        (c' x j (.inl true) = 1 ↔ equiv_fin_index_combined_choice_construction j < n (.last _)))
    (indexed_counting_witness (fun j => (hc j _).multi_poly_index_map Sum.inl) fun t i => v (t, i))
    (measurable_congr_circuit_complexity_encoding (measurable_and
      (measurable_forall fun j => measurable_and (measurable_ternary_op ((hc j (.inl false)).multi_poly_index_map Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 0)
        (agreement_indicator_degree_bound (fun i => (hc j (.inr (e.symm i))).multi_poly_index_map Sum.inl) fun i => v ((Fintype.equivFin J j).castSucc, i)))
      (measurable_forall fun j => measurable_and
        (measurable_and (measurable_ternary_op ((hc' j (.inl false)).multi_poly_index_map Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 1)
          (agreement_indicator_degree_bound (fun t => (hc' j (.inr t)).multi_poly_index_map Sum.inl) fun t => .const (sign_to_pair e (equiv_fin_index_combined_choice_construction j) t)))
        (circuit_complexity_encoding.h_sum_indicator_eq.lexicographic_order_comparison w (fun i => .const (inv_fun_decode w (equiv_fin_index_combined_choice_construction j) i)) (fun i => v (.last _, i)) (.const 0)
          ((hc' j (.inl true)).multi_poly_index_map Sum.inl)))) fun x => ?_)).mono ?_ fun x => prop_to_field_indicator_iff ?_
  · simp only [encode_injective_combinatorics.eq_iff, zero_ne_one, and_false, or_false, encode_decode_roundtrip_combinatorics ((equiv_fin_index_bounded _).trans_le hJ')]
  · simp only [Fintype.card_fin, Fintype.card_congr e]
    nlinarith [Nat.zero_le (card J * w), Nat.zero_le (card J' * w)]
  · have e1 : ∀ (S : J → Prop) j, norm_ratio_bound_special S (Fintype.equivFin J j).castSucc = rank_in_subset S j := fun _ _ => rfl
    have e2 : ∀ S : J → Prop, norm_ratio_bound_special S (Fin.last (card J)) = count_ones S := full_count_equals_card
    have valuation_lt_of_unit_mul : ∀ (S : J → Prop) j, rank_in_subset S j < 2 ^ w := fun S j => lt S (Fintype.equivFin J j)
    simp only [e1, e2, ← fun S j => encode_nat_iff e (valuation_lt_of_unit_mul S j) fun t => c x j (.inr t)]
    simp only [choice_fn_consistency, funext_iff, combined_choice_fn_on_J, combined_choice_fn_on_Jprime, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond, indicator_eq_one,
      and_true, eq_one_iff_prop]
    exact and_congr Iff.rfl (forall_congr' fun j => by tauto)

variable [Fintype P] [Fintype W₀] {auxiliary_structure_analytic_functions_and_graded_rings : (P ⊕ W₀ → F) → nnreal_weighted_index} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma encoding_triple_predicate [Nonempty ι] (h : expressible_by_small_circuit_val s auxiliary_structure_analytic_functions_and_graded_rings) (ha : depends_on_single_coord a) (hp : ∀ i, depends_on_single_coord (p · i)) (hy : ∀ i, depends_on_single_coord (y · i)) :
    expressible_by_small_circuit (10 * card W₀ + 10 * s) fun x => indicator_one_or_sum_elim auxiliary_structure_analytic_functions_and_graded_rings (a x) (p x) (y x) :=
  complexity_if_then_else_circuit_complexity_encoding ha (agreement_indicator_degree_bound hy fun _ => .const 0) ((expressible_by_small_circuit.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
lemma scaled_sum_expressible_by_small_circuit [Nonempty ι] (h : expressible_by_small_circuit_val s auxiliary_structure_analytic_functions_and_graded_rings) (ha : depends_on_single_coord a) (hp : ∀ i, depends_on_single_coord (p · i)) (hy : ∀ i, depends_on_single_coord (y · i)) :
    expressible_by_small_circuit (10 * s + 10 * (card P + card W₀)) fun x => indicator_one_else_zero_pair auxiliary_structure_analytic_functions_and_graded_rings (a x) (p x) (y x) :=
  complexity_if_then_else_circuit_complexity_encoding ha ((expressible_by_small_circuit.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
    (measurable_and (agreement_indicator_degree_bound hp fun _ => .const 0) (agreement_indicator_degree_bound hy fun _ => .const 0))

end combined_choice_construction
end
end entropy_decomposition_determinant.circuit_complexity_encoding
