module
public import Proofs.circuit_complexity_encoding_10

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → p_adic_condition}

omit [Val] in
lemma sum_over_bool_functions (f : (Unit → F) → p_adic_condition) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma complexity_negation_step {p : (ι → F) → Prop} (h : expressible_by_small_circuit s fun x => lift_equiv (p x)) : expressible_by_small_circuit (10 * s + 11) fun x => lift_equiv (¬ p x) := by
  have h1 : expressible_by_small_circuit (1 + s) fun y : ι ⊕ Unit → F => (-1 : p_adic_condition) * lift_equiv (p fun i => y (Sum.inl i)) :=
    (expressible_by_small_circuit.val (depends_on_single_coord.projection_2 (Sum.inr ())) (depends_on_single_coord.projection_2 (Sum.inr ())) (depends_on_single_coord.projection_2 (Sum.inr ())) fun _ _ _ => -1).mul (reindex_preserves_measure h Sum.inl)
  refine expressible_by_small_circuit.mono (measurable_sum_elim (B := Unit) (ite_complexity_bound_circuit_complexity_encoding (depends_on_single_coord.projection_2 (Sum.inr ())) (constant_one_complexity (s := 0)) h1)) (by simp; omega) fun x => ?_
  rw [sum_over_bool_functions]
  by_cases hp : p x <;> simp [lift_equiv, hp]

lemma complexity_injection_sum_identity [Fintype J] (f : J → p_adic_condition) :
    ∑ e : J → F, lift_equiv (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * lift_equiv (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  refine (Fintype.sum_of_injective (fun j k => (lift_equiv (k = j) : F)) (fun j j' e => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · simpa [lift_equiv] using congrFun e j
  · by_contra h0
    obtain ⟨h1, h2⟩ : (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) ∧ ¬ ∀ j, e j = 0 :=
      prop_to_field_indicator_nonzero_implies_true (K := p_adic_condition) (by rw [truth_value_conjunction_multiplicative]; exact left_ne_zero_of_mul h0)
    obtain ⟨j, hj⟩ := not_forall.mp h2
    have hj1 : e j = 1 := (binary_field_element_circuit_complexity_encoding_3 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    by_cases hk : k = j
    · simp [lift_equiv, hk, hj1]
    · simp [lift_equiv, hk, h1 (j, k) (Ne.symm hk) hj1]
  · rw [Finset.prod_eq_single j (fun k _ hk => by simp [lift_equiv, hk]) (by simp)]
    simp [lift_equiv]

lemma complexity_finite_sum_step [Fintype J] {Φ : J → (ι → F) → p_adic_condition} (h : ∀ j, expressible_by_small_circuit s (Φ j)) :
    expressible_by_small_circuit (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have hp : expressible_by_small_circuit (Fintype.card (J × J) * 1) fun y : ι ⊕ J → F =>
      lift_equiv (∀ q : J × J, q.1 ≠ q.2 → y (Sum.inr q.1) = 1 → y (Sum.inr q.2) = 0) :=
    universal_quantifier_measure_bound fun q => measurable_ternary_op (depends_on_single_coord.projection_2 (Sum.inr q.1)) (depends_on_single_coord.projection_2 (Sum.inr q.2)) (depends_on_single_coord.projection_2 (Sum.inr q.2))
      fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0
  have hz : expressible_by_small_circuit (10 * (Fintype.card J * 1) + 11) fun y : ι ⊕ J → F => lift_equiv (¬ ∀ j, y (Sum.inr j) = 0) :=
    complexity_negation_step (universal_quantifier_measure_bound fun j => measurable_ternary_op (depends_on_single_coord.projection_2 (Sum.inr j)) (depends_on_single_coord.projection_2 (Sum.inr j)) (depends_on_single_coord.projection_2 (Sum.inr j)) fun a _ _ => a = 0)
  have hq : expressible_by_small_circuit (Fintype.card J * (10 * s)) fun y : ι ⊕ J → F =>
      ∏ j, if y (Sum.inr j) = 1 then Φ j (fun i => y (Sum.inl i)) else 1 :=
    product_measure_bound fun j => support_restriction_preserves_condition _ _ _ _ (depends_on_single_coord.projection_2 (Sum.inr j)) (reindex_preserves_measure (h j) Sum.inl)
  refine expressible_by_small_circuit.mono (measurable_sum_elim (B := J) ((hp.mul hz).mul hq)) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod]; ring
  · exact complexity_injection_sum_identity (J := J) fun j => Φ j x

def TransferData (D i s : ℕ) (Φ : (ι → F) → p_adic_condition) : Prop :=
  expressible_by_small_circuit s Φ ∧ ∀ y, central_idempotent_structure i (i + 1) (Φ y) ∧ p_adic_norm_formula D (Φ y) ≤ 2 ^ (2 * s)

omit [Val] in
private lemma sum_denominator_bound {κ : Type} [Fintype κ] {f : κ → p_adic_condition} {a c : ℕ} (h : ∀ k, p_adic_norm_formula D (f k) ≤ 2 ^ c)
    (ha : Fintype.card κ ≤ 2 ^ a) : p_adic_norm_formula D (∑ k, f k) ≤ 2 ^ (a + c) := by
  refine (norm_finset_sum_le_circuit_complexity_encoding _ _).trans ((sum_le_card_nsmul _ _ _ fun k _ => h k).trans ?_)
  rw [nsmul_eq_mul, card_univ, pow_add]
  gcongr
  exact_mod_cast ha

namespace TransferData
lemma mono (h : TransferData D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : TransferData D i s' Ψ := by
  refine ⟨expressible_by_small_circuit.mono h.1 hs e, fun y => ?_⟩
  rw [← e]
  exact ⟨(h.2 y).1, (h.2 y).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩
lemma bound_via_good_function_properties {p : (ι → F) → Prop} (h : expressible_by_small_circuit s fun x => lift_equiv (p x)) : TransferData D i s fun x => lift_equiv (p x) := by
  refine ⟨h, fun y => ⟨?_, (unit_norm_leq_one _).trans (one_le_pow₀ one_le_two)⟩⟩
  show central_idempotent_structure i (i + 1) (lift_equiv (p y))
  by_cases hp : p y
  · rw [positive_eq_one hp]; simpa using central_idempotent_structure.val_int_int_cast (lo := i) (hi := i + 1) 1
  · rw [negative_eq_zero hp]; exact central_idempotent_structure.integrable_zero_2
lemma comp {κ : Type} (h : TransferData D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, depends_on_single_coord fun x => g x j) :
    TransferData D i s fun x => Φ (g x) :=
  ⟨h.1.comp hg, fun x => h.2 (g x)⟩
lemma mul (h : TransferData D i s Φ) (h' : TransferData D i s' Ψ) : TransferData D i (s + s') fun x => Φ x * Ψ x := by
  refine ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, ?_⟩⟩
  calc p_adic_norm_formula D (Φ y * Ψ y) ≤ p_adic_norm_formula D (Φ y) * p_adic_norm_formula D (Ψ y) := norm_mul_le_circuit_complexity_encoding
    _ ≤ 2 ^ (2 * s) * 2 ^ (2 * s') := mul_le_mul (h.2 y).2 (h'.2 y).2 (norm_nonneg_normed_cone_structure_3 _ _) (by positivity)
    _ = 2 ^ (2 * (s + s')) := by rw [mul_add, pow_add]
lemma height_sum_le_bounded_arithmetic_instances_3 [Fintype B] {Φ : (ι ⊕ B → F) → p_adic_condition} (h : TransferData D i s Φ) :
    TransferData D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  refine ⟨measurable_sum_elim h.1, fun y => ⟨central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun b _ => (h.2 _).1, ?_⟩⟩
  refine (sum_denominator_bound (a := Fintype.card B) (fun b => (h.2 _).2) (by simp)).trans
    (pow_le_pow_right₀ one_le_two (by omega))
lemma pair_compat [Fintype J] {Φ : J → (ι → F) → p_adic_condition} (h : ∀ j, TransferData D i s (Φ j)) :
    TransferData D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨complexity_finite_sum_step fun j => (h j).1, fun y => ⟨central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun j _ => ((h j).2 y).1, ?_⟩⟩
  rcases Nat.eq_zero_or_pos (Fintype.card J) with left_kernel_of_one_minus_eps | left_kernel_of_one_minus_eps
  · have := Fintype.card_eq_zero_iff.mp left_kernel_of_one_minus_eps
    simp
  refine (sum_denominator_bound (a := Fintype.card J) (fun j => ((h j).2 y).2) Nat.lt_two_pow_self.le).trans
    (pow_le_pow_right₀ one_le_two (by nlinarith))
end TransferData

end
end entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
