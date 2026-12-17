module

public import Proofs.poly_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → nnreal_weighted_index}

omit [Val] in
lemma sum_over_bool_functions (f : (Unit → F) → nnreal_weighted_index) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma neg_preserves_indicator_bound {p : (ι → F) → Prop} (h : expressible_by_small_circuit s fun x => is_unit_of_is_unit_submodule (p x)) : expressible_by_small_circuit (10 * s + 11) fun x => is_unit_of_is_unit_submodule (¬ p x) := by
  have v : depends_on_single_coord fun x : ι ⊕ Unit → F => x (.inr ()) := .block_to_move _
  refine (measurable_sum_elim (complexity_if_then_else_circuit_complexity_encoding v (constant_one_is_low_complexity (s := 0)) ((expressible_by_small_circuit.val v v v fun _ _ _ => -1).mul (measurable_precompose h .inl)))).mono
    (by simp; omega) fun x => ?_
  rw [sum_over_bool_functions]
  by_cases q : p x <;> simp [q]

lemma m_bius_inversion_identity [Fintype J] (f : J → nnreal_weighted_index) :
    ∑ e : J → F, is_unit_of_is_unit_submodule (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * is_unit_of_is_unit_submodule (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  have one : ∀ p : Prop, (is_unit_of_is_unit_submodule p : F) = 1 ↔ p := fun p => by by_cases q : p <;> simp [q]
  refine (Fintype.sum_of_injective (fun j k => (is_unit_of_is_unit_submodule (k = j) : F)) (fun j j' h => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · exact (one _).1 ((congrFun h j).symm.trans (indicator_of_true rfl))
  · by_contra kernel_nonzero
    have h1 := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (left_ne_zero_of_mul kernel_nonzero))
    obtain ⟨j, hj⟩ := not_forall.1 (prop_to_field_indicator_nonzero_implies_true (right_ne_zero_of_mul (left_ne_zero_of_mul kernel_nonzero)))
    have hj := (field_element_is_zero_or_one _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    beta_reduce
    by_cases q : k = j
    · rw [indicator_of_true q, q, hj]
    · rw [indicator_of_false q, h1 (j, k) (Ne.symm q) hj]
  · rw [indicator_of_true, indicator_of_true, one_mul, one_mul]
    · simp only [one, prod_ite_eq', mem_univ, ite_true]
    · exact fun h => one_ne_zero ((indicator_of_true rfl).symm.trans (h j))
    · exact fun q h1 h2 => indicator_of_false fun h3 => h1 (((one _).1 h2).trans h3.symm)

lemma sum_preserves_indicator_bound [Fintype J] {Φ : J → (ι → F) → nnreal_weighted_index} (h : ∀ j, expressible_by_small_circuit s (Φ j)) :
    expressible_by_small_circuit (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have v : ∀ j, depends_on_single_coord fun x : ι ⊕ J → F => x (.inr j) := fun j => .block_to_move _
  refine (measurable_sum_elim (((measurable_forall fun q : J × J => measurable_ternary_op (v q.1) (v q.2) (v q.2) fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0).mul
    (neg_preserves_indicator_bound (measurable_forall fun j => measurable_ternary_op (v j) (v j) (v j) fun a _ _ => a = 0))).mul
    (measurable_finprod fun j => support_restriction_preserves_condition _ _ _ _ (v j) (measurable_precompose (h j) .inl)))).mono (le_of_eq (by simp; ring)) fun x => ?_
  exact m_bius_inversion_identity fun j => Φ j x

def sigma_decomposition_and_lattice (D i s : ℕ) (Φ : (ι → F) → nnreal_weighted_index) : Prop :=
  expressible_by_small_circuit s Φ ∧ ∀ y, support_in_range i (i + 1) (Φ y) ∧ poly_resultant D (Φ y) ≤ 2 ^ (2 * s)

namespace sigma_decomposition_and_lattice
lemma mono (h : sigma_decomposition_and_lattice D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : sigma_decomposition_and_lattice D i s' Ψ :=
  ⟨h.1.mono hs e, fun y => e y ▸ ⟨(h.2 y).1, (h.2 y).2.trans (by gcongr; norm_num)⟩⟩
lemma indicator_is_good {p : (ι → F) → Prop} (h : expressible_by_small_circuit s fun x => is_unit_of_is_unit_submodule (p x)) : sigma_decomposition_and_lattice D i s fun x => is_unit_of_is_unit_submodule (p x) :=
  ⟨h, fun _ => ⟨(is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain, (weight_valuation_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩
lemma comp {κ : Type} (h : sigma_decomposition_and_lattice D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, depends_on_single_coord fun x => g x j) :
    sigma_decomposition_and_lattice D i s fun x => Φ (g x) := ⟨h.1.comp hg, fun _ => h.2 _⟩
lemma mul (h : sigma_decomposition_and_lattice D i s Φ) (h' : sigma_decomposition_and_lattice D i s' Ψ) : sigma_decomposition_and_lattice D i (s + s') fun x => Φ x * Ψ x :=
  ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, weight_mul_le_circuit_complexity_encoding.trans (by
    rw [mul_add, pow_add]
    exact mul_le_mul (h.2 y).2 (h'.2 y).2 (norm_nonneg_normed_cone_structure_2 ..) (by positivity))⟩⟩
omit [Val] in
private lemma good_function_sum_degree_bound [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {f : J → nnreal_weighted_index} (h : ∀ j, poly_resultant D (f j) ≤ 2 ^ s)
    (hs : n + s ≤ s') : poly_resultant D (∑ j, f j) ≤ 2 ^ s' :=
  calc poly_resultant D (∑ j, f j) ≤ card J * 2 ^ s := (weight_finset_sum_le_public ..).trans
        ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp))
    _ ≤ 2 ^ n * 2 ^ s := by gcongr; exact_mod_cast hn
    _ ≤ 2 ^ s' := by rw [← pow_add]; gcongr; norm_num
lemma eval_finset_sum_valuation_height_bounds_5 [Fintype B] {Φ : (ι ⊕ B → F) → nnreal_weighted_index} (h : sigma_decomposition_and_lattice D i s Φ) :
    sigma_decomposition_and_lattice D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) :=
  ⟨h.1.eval_finset_sum_valuation_height_bounds_5, fun _ => ⟨support_in_range.eval_finset_sum_valuation_height_bounds_5 fun _ _ => (h.2 _).1,
    good_function_sum_degree_bound (n := card B) (by simp) (fun _ => (h.2 _).2) (by omega)⟩⟩
lemma binary_sum [Fintype J] {Φ : J → (ι → F) → nnreal_weighted_index} (h : ∀ j, sigma_decomposition_and_lattice D i s (Φ j)) :
    sigma_decomposition_and_lattice D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨sum_preserves_indicator_bound fun j => (h j).1, fun _ => ⟨support_in_range.eval_finset_sum_valuation_height_bounds_5 fun j _ => ((h j).2 _).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with q | q
  · simp
  · exact good_function_sum_degree_bound (n := card J) Nat.lt_two_pow_self.le (fun j => ((h j).2 _).2)
      (by nlinarith [Fintype.card_pos (α := J)])
end sigma_decomposition_and_lattice

end
end entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
