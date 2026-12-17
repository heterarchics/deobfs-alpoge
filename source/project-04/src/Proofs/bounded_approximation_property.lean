module

public import Proofs.poly_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def bounded_approximation_property (D j s : ℕ) (f : (ι → boolean_formula l) → main_structure_valuation_derivation_bounds_2) : Prop :=
  matrix_transform_vanishing s f ∧ ∀ a, support_in_range j (j + 1) (f a) ∧ norm_from_origin D (f a) ≤ 2 ^ (2 * s)

def is_projection (g : (ι → boolean_formula l) → boolean_formula l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma is_projection.block_to_move (i : ι) : is_projection fun x : ι → boolean_formula l => x i := ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma is_projection.opt (o : Option κ) (r : κ → ι) : is_projection fun x : ι → boolean_formula l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

lemma sum_preserves_size_bound {J : Type} [Fintype J] {Φ : J → (ι → F) → main_structure_valuation_derivation_bounds_2} (h : ∀ c, expressible_by_small_circuit s (Φ c)) :
    expressible_by_small_circuit (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have measurable_precomp := measurable_precompose (finite_function_low_complexity J fun b => ite_one_zero (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  have gate := measurable_finprod fun c => support_restriction_preserves_condition _ _ _ _ (depends_on_single_coord.block_to_move (Sum.inr c : ι ⊕ J)) (measurable_precompose (h c) Sum.inl)
  refine measurable_congr_circuit_complexity_encoding (measurable_sum_elim (measurable_precomp.mul gate)) fun x => ?_
  refine Fintype.sum_of_injective (fun c => Pi.single c (1 : F)) (fun c c' e => ?_) _ _ (fun b hb => ?_) fun c => ?_
  · by_contra kernel_nonzero
    simpa [kernel_nonzero] using congrFun e c
  · exact mul_eq_zero_of_left (indicator_of_false fun ⟨c, e⟩ => hb ⟨c, e.symm⟩) _
  · rw [indicator_of_true ⟨c, rfl⟩, one_mul, Fintype.prod_eq_single c fun c' hc => by simp [hc]]
    simp

namespace bounded_approximation_property
variable {f g : (ι → boolean_formula l) → main_structure_valuation_derivation_bounds_2}

lemma mono (h : bounded_approximation_property D j s f) (hs : s ≤ s') : bounded_approximation_property D j s' f :=
  ⟨degree_monotone_circuit_complexity_encoding h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : bounded_approximation_property D j s f) (e : ∀ a, g a = f a) : bounded_approximation_property D j s g := by rwa [funext e]

lemma comp [Nonempty κ] (h : bounded_approximation_property D j s f) {t : (κ → boolean_formula l) → ι → boolean_formula l} (ht : ∀ i, is_projection (t · i)) :
    bounded_approximation_property D j s fun x => f (t x) := by
  refine ⟨expressible_by_small_circuit.comp h.1 (g := fun x q => t (fun k p => x (k, p)) q.1 q.2) fun q => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht q.1
  simp only [hr]
  cases r with
  | none => exact depends_on_single_coord.const 0
  | some k => exact depends_on_single_coord.block_to_move (k, q.2)

lemma finset_prod_x {J : Type} [Fintype J] {f : J → (ι → boolean_formula l) → main_structure_valuation_derivation_bounds_2} (h : ∀ c, bounded_approximation_property D j s (f c)) :
    bounded_approximation_property D j (card J * s) fun x => ∏ c, f c x := by
  refine ⟨measurable_finprod fun c => (h c).1, fun a => ⟨support_in_range.finset_prod_x fun c _ => ((h c).2 a).1, (weight_finset_prod_le_circuit_complexity_encoding ..).trans ?_⟩⟩
  refine (prod_le_prod₀ (fun c _ => norm_nonneg_normed_cone_structure_2 ..) fun c _ => ((h c).2 a).2).trans_eq ?_
  rw [prod_const, ← pow_mul, card_univ]
  congr 1; ring

private lemma good_function_sum_degree_bound {J : Type} [Fintype J] {w : J → main_structure_valuation_derivation_bounds_2} {n : ℕ} (left_kernel_of_one_minus_eps : card J ≤ 2 ^ n)
    (h : ∀ c, norm_from_origin D (w c) ≤ 2 ^ (2 * s)) (hs : n + 2 * s ≤ 2 * s') : norm_from_origin D (∑ c, w c) ≤ 2 ^ (2 * s') := by
  refine (weight_finset_sum_le_public ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans ?_)
  have hJ' : (card J : ℝ) ≤ 2 ^ n := by exact_mod_cast left_kernel_of_one_minus_eps
  rw [card_univ, nsmul_eq_mul]
  calc _ ≤ (2 : ℝ) ^ n * 2 ^ (2 * s) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hs

lemma growth_bound_finset_sum {B : Type} [Fintype B] {f : (ι ⊕ B → boolean_formula l) → main_structure_valuation_derivation_bounds_2} (h : bounded_approximation_property D j s f) :
    bounded_approximation_property D j (card B * 2 ^ l + s) fun x => ∑ b : B → boolean_formula l, f (Sum.elim x b) := by
  refine ⟨?_, fun a => ⟨support_in_range.growth_bound_finset_sum fun b _ => (h.2 _).1,
    good_function_sum_degree_bound (n := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) (fun b => (h.2 _).2) (by omega)⟩⟩
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_sum_elim (B := B × bool_vec l) (measurable_precompose h.1
    fun y => y.1.elim (fun i => .inl (i, y.2)) fun b => .inr (b, y.2))) (by simp)) fun x => ?_
  refine ((Equiv.curry B (bool_vec l) F).sum_comp _).symm.trans (sum_congr rfl fun u _ => congrArg _ ?_)
  ext (i | i) <;> rfl

lemma add {J : Type} [Fintype J] {f : J → (ι → boolean_formula l) → main_structure_valuation_derivation_bounds_2} (h : ∀ c, bounded_approximation_property D j s (f c)) :
    bounded_approximation_property D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨sum_preserves_size_bound fun c => (h c).1, fun a => ⟨support_in_range.growth_bound_finset_sum fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have := Nat.mul_le_mul_right (10 * s) (Fintype.card_pos (α := J))
  exact good_function_sum_degree_bound Nat.lt_two_pow_self.le (fun c => ((h c).2 a).2) (by omega)

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    bounded_approximation_property D j (card J * 2 ^ l) fun x : ι → boolean_formula l => ite_one_zero (∀ c, x (a c) = x (b c)) := by
  refine ⟨?_, fun x => ⟨(is_sign_type_value.ite_one_zero _).poly_range_in_domain, (weight_valuation_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_forall fun c => measurable_forall fun p : bool_vec l => measurable_ternary_op (depends_on_single_coord.block_to_move (a c, p)) (depends_on_single_coord.block_to_move (b c, p))
    (depends_on_single_coord.block_to_move (a c, p)) fun u v _ => u = v) (by simp)) fun x => prop_to_field_indicator_iff ?_
  simp only [funext_iff]

end bounded_approximation_property

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
