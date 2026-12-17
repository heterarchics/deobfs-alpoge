module
public import Proofs.circuit_complexity_encoding_10

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def bounded_approximation_property (D j s : ℕ) (f : (ι → polynomial_function l) → valuation_and_derivative_properties) : Prop :=
  matrix_transform_vanishing s f ∧ ∀ a, support_in_range j (j + 1) (f a) ∧ norm_from_origin D (f a) ≤ 2 ^ (2 * s)

def is_projection (g : (ι → polynomial_function l) → polynomial_function l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma is_projection.block_to_move (i : ι) : is_projection fun x : ι → polynomial_function l => x i :=
  ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma is_projection.opt (o : Option κ) (r : κ → ι) : is_projection fun x : ι → polynomial_function l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

private lemma prod_denominator_bound {D s : ℕ} {J : Type} [Fintype J] {f : J → valuation_and_derivative_properties} (h : ∀ c, norm_from_origin D (f c) ≤ 2 ^ (2 * s)) :
    norm_from_origin D (∏ c, f c) ≤ 2 ^ (2 * (card J * s)) :=
  (norm_finset_prod_le_circuit_complexity_encoding _ _).trans <| (prod_le_prod₀ (fun c _ => norm_nonneg_normed_cone_structure_3 _ _) fun c _ => h c).trans <| by
    rw [prod_const, card_univ, ← pow_mul]; ring_nf; rfl

private lemma sum_denominator_bound {D k m : ℕ} {B : Type} [Fintype B] {f : B → valuation_and_derivative_properties} (hc : card B ≤ 2 ^ k)
    (h : ∀ b, norm_from_origin D (f b) ≤ 2 ^ m) : norm_from_origin D (∑ b, f b) ≤ 2 ^ (k + m) :=
  (norm_finset_sum_le_circuit_complexity_encoding _ _).trans <| (sum_le_card_nsmul _ _ _ fun b _ => h b).trans <| by
    rw [nsmul_eq_mul, card_univ, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma sum_bound_bounded_approximation_arrays_4 {J : Type} [Fintype J] {Φ : J → (ι → F) → valuation_and_derivative_properties} (h : ∀ c, expressible_by_small_circuit s (Φ c)) :
    expressible_by_small_circuit (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have hg : ∀ c, expressible_by_small_circuit (10 * s) fun z : ι ⊕ J → F => if z (.inr c) = 1 then Φ c (fun i => z (.inl i)) else 1 :=
    fun c => support_restriction_preserves_condition _ _ _ _ ⟨.inr c, id, fun _ => rfl⟩ (reindex_preserves_measure (h c) Sum.inl)
  have hb := reindex_preserves_measure (bounded_function_complexity J fun b => of_submodule (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  refine measurable_congr_circuit_complexity_encoding (measurable_sum_elim (hb.mul (product_measure_bound hg))) fun x => Fintype.sum_of_injective (fun c => Pi.single c 1)
    (fun c c' e => by_contra fun hc => by simpa [Pi.single_apply, Ne.symm hc] using congrFun e c') _ _ (fun b hb => ?_) fun c => ?_
  · rw [negative_eq_zero fun ⟨c, e⟩ => hb ⟨c, e.symm⟩, zero_mul]
  · rw [positive_eq_one ⟨c, rfl⟩, one_mul, prod_eq_single c (fun c' _ hc => by simp [hc]) (by simp)]
    simp

namespace bounded_approximation_property
variable {f g : (ι → polynomial_function l) → valuation_and_derivative_properties}

lemma mono (h : bounded_approximation_property D j s f) (hs : s ≤ s') : bounded_approximation_property D j s' f :=
  ⟨degree_monotone_circuit_complexity_encoding h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : bounded_approximation_property D j s f) (e : ∀ a, g a = f a) : bounded_approximation_property D j s g :=
  ⟨measurable_congr_circuit_complexity_encoding h.1 fun _ => e _, fun a => e a ▸ h.2 a⟩

lemma comp [Nonempty κ] (h : bounded_approximation_property D j s f) {t : (κ → polynomial_function l) → ι → polynomial_function l} (ht : ∀ i, is_projection (t · i)) :
    bounded_approximation_property D j s fun x => f (t x) := by
  refine ⟨h.1.comp (g := fun y inner_product_form => t (fun k p => y (k, p)) inner_product_form.1 inner_product_form.2) fun inner_product_form => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht inner_product_form.1
  cases r with
  | none => exact ⟨(Classical.arbitrary κ, inner_product_form.2), fun _ => 0, fun y => by simp [hr]⟩
  | some k => exact ⟨(k, inner_product_form.2), id, fun y => by simp [hr]⟩

lemma prod_finite {J : Type} [Fintype J] {f : J → (ι → polynomial_function l) → valuation_and_derivative_properties} (h : ∀ c, bounded_approximation_property D j s (f c)) :
    bounded_approximation_property D j (card J * s) fun x => ∏ c, f c x :=
  ⟨product_measure_bound fun c => (h c).1, fun a => ⟨support_in_range.prod_finite fun c _ => ((h c).2 a).1, prod_denominator_bound fun c => ((h c).2 a).2⟩⟩

lemma marginalize {B : Type} [Fintype B] {f : (ι ⊕ B → polynomial_function l) → valuation_and_derivative_properties} (h : bounded_approximation_property D j s f) :
    bounded_approximation_property D j (card B * 2 ^ l + s) fun x => ∑ b : B → polynomial_function l, f (Sum.elim x b) := by
  have hc : card (B × bool_vec l) = card B * 2 ^ l := by simp
  have hr := reindex_preserves_measure h.1 fun inner_product_form : (ι ⊕ B) × bool_vec l =>
    (inner_product_form.1.elim (fun i => .inl (i, inner_product_form.2)) fun b => .inr (b, inner_product_form.2) : ι × bool_vec l ⊕ B × bool_vec l)
  refine ⟨measurable_congr_circuit_complexity_encoding (hc ▸ measurable_sum_elim hr) fun y => Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun b => ?_,
    fun a => ⟨support_in_range.marginalize fun b _ => (h.2 _).1, ?_⟩⟩
  · congr 1; funext i p; cases i <;> rfl
  · refine (sum_denominator_bound (k := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) fun b => (h.2 _).2).trans
      (pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (card B * 2 ^ l)]))

lemma add {J : Type} [Fintype J] {f : J → (ι → polynomial_function l) → valuation_and_derivative_properties} (h : ∀ c, bounded_approximation_property D j s (f c)) :
    bounded_approximation_property D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨sum_bound_bounded_approximation_arrays_4 fun c => (h c).1, fun a => ⟨support_in_range.marginalize fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with left_kernel_of_one_minus_eps | left_kernel_of_one_minus_eps
  · simp
  · have : 10 * s ≤ card J * (10 * s) := Nat.le_mul_of_pos_left _ Fintype.card_pos
    exact (sum_denominator_bound Nat.lt_two_pow_self.le fun c => ((h c).2 a).2).trans
      (pow_le_pow_right₀ one_le_two (by generalize card J * (10 * s) = X at *; omega))

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    bounded_approximation_property D j (card J * 2 ^ l) fun x : ι → polynomial_function l => of_submodule (∀ c, x (a c) = x (b c)) := by
  refine ⟨expressible_by_small_circuit.mono (universal_quantifier_measure_bound fun c => universal_quantifier_measure_bound fun p : bool_vec l => measurable_ternary_op (f := fun y => y (a c, p)) (g := fun y => y (b c, p)) (k := fun y => y (a c, p))
      ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ fun u v _ => u = v) (by simp)
      fun y => prop_to_field_indicator_iff (by simp [funext_iff]), fun x => ⟨is_sign_type_value.bounded_complexity_in_range (by tactic_2), (unit_norm_leq_one _).trans (one_le_pow₀ one_le_two)⟩⟩

end bounded_approximation_property

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
