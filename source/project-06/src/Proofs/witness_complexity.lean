module

public import Proofs.circuit_complexity_encoding_9

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def matroid_structure_entropy_decomposition_determinant_2 (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → nnreal_weighted_index, expressible_by_small_circuit_val s Φ ∧ ∀ x, P x → Φ x = is_unit_of_is_unit_submodule (q x)

lemma matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum (h : expressible_by_small_circuit_val s fun x => is_unit_of_is_unit_submodule (p x)) (e : ∀ x, P x → (p x ↔ q x)) : matroid_structure_entropy_decomposition_determinant_2 P s q :=
  ⟨_, h, fun x hx => prop_to_field_indicator_iff (e x hx)⟩

lemma matroid_structure_entropy_decomposition_determinant_2.mono (h : matroid_structure_entropy_decomposition_determinant_2 P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : matroid_structure_entropy_decomposition_determinant_2 P' s' q' :=
  let ⟨Φ, h1, h2⟩ := h
  ⟨Φ, degree_monotone_circuit_complexity_encoding h1 hs, fun x hx => (h2 x (hP x hx)).trans (prop_to_field_indicator_iff (e x hx))⟩

lemma matroid_structure_entropy_decomposition_determinant_2.ramsey_and (h : matroid_structure_entropy_decomposition_determinant_2 P s p) (h' : matroid_structure_entropy_decomposition_determinant_2 (fun x => P x ∧ p x) s' q) : matroid_structure_entropy_decomposition_determinant_2 P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, h1, h2⟩ := h
  obtain ⟨Ψ, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := h'
  refine ⟨_, h1.mul ceiling_quotient_formula, fun x hx => ?_⟩
  rw [h2 x hx, card_conj]
  by_cases hp : p x
  · rw [degree_formula_local_embedding_approximation x ⟨hx, hp⟩]
  · simp [hp]

lemma matroid_structure_entropy_decomposition_determinant_2.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : matroid_structure_entropy_decomposition_determinant_2 (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : matroid_structure_entropy_decomposition_determinant_2 P (card B + s) q := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, measurable_sum_elim h1, fun x hx => ?_⟩
  rw [← circuit_complexity_encoding.h_sum_indicator_eq.sum_ite_eq_left (f x) fun b => e x b hx]
  exact sum_congr rfl fun b _ => h2 _ hx

lemma equality_witness_bound (h : expressible_by_small_circuit_val s fun x => is_unit_of_is_unit_submodule (P x)) {o : (ι → F) → F} (ho : depends_on_single_coord o) :
    expressible_by_small_circuit_val (10 * s + 2) fun x => is_unit_of_is_unit_submodule (o x = is_unit_of_is_unit_submodule (P x)) := by
  have v : depends_on_single_coord fun z : ι ⊕ Unit → F => z (.inr ()) := .block_to_move _
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_sum_elim ((expressible_by_small_circuit.val (ho.multi_poly_index_map Sum.inl) v v fun a b _ =>
    if a = 1 then is_unit_of_is_unit_submodule (b = 1) else if b = 1 then -1 else 1).mul (support_restriction_preserves_condition _ _ _ _ v (measurable_precompose h Sum.inl))))
    (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
  rcases field_element_is_zero_or_one (o x) with a | a <;> by_cases b : P x <;> simp [a, b]

lemma bounded_function_mono {g : (ι → F) → κ → F} (h : transcendental_extension_class_valuation_derivation_degree s g) (hs : s ≤ s') : transcendental_extension_class_valuation_derivation_degree s' g := degree_monotone_circuit_complexity_encoding h hs

lemma matroid_structure_entropy_decomposition_determinant_2.card_sum_le_nq_pow_100 [Fintype κ] {g : (ι → F) → κ → F} (hP : expressible_by_small_circuit_val s fun x => is_unit_of_is_unit_submodule (P x))
    (h : matroid_structure_entropy_decomposition_determinant_2 (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    transcendental_extension_class_valuation_derivation_degree (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Φ, h1, h2⟩ := h
  have v : depends_on_single_coord fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := .block_to_move _
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_sum_elim ((equality_witness_bound (measurable_precompose hP fun i => Sum.inl (Sum.inl i)) v).mul
    (complexity_if_then_else_circuit_complexity_encoding v (measurable_precompose h1 Sum.inl) (agreement_indicator_degree_bound (fun k => depends_on_single_coord.block_to_move (Sum.inl (Sum.inr k))) (g := fun _ => 0)
    fun _ => .const 0)))) (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const, sum_ite_eq_right]
  by_cases b : P fun i => x (.inl i)
  · simp [b, h2 x b]
  · simp [b]

variable {X coproduct_type Kv : Type}

def omega_construction (T : X → coproduct_type → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace omega_construction
variable {T : X → coproduct_type → F} {r : X → F} {φ : X → X} (h : omega_construction T r φ)
include h
lemma involution_is_involutive_involution_properties (x : X) : φ (φ x) = x :=
  have k := (h x _).2 rfl
  ((h _ x).1 ⟨k.1.symm, k.2.symm⟩).symm
lemma involution_has_no_fixed_points (x : X) : φ x ≠ x := fun e => ((h x x).2 e.symm).2 rfl
lemma T_r_determine_point {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have k := (h y _).2 rfl
  rw [← h.involution_is_involutive_involution_properties y, (h x _).1 ⟨a.trans k.1, b ▸ k.2⟩, h.involution_is_involutive_involution_properties]
end omega_construction

lemma involution_witness_complexity_bound [Fintype X] [Fintype coproduct_type] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → coproduct_type → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, depends_on_single_coord (T · z k)) (hr : ∀ z, depends_on_single_coord (r · z))
    (boolean_component_weight : ∀ z k, depends_on_single_coord (v · z k)) (ho : ∀ z k, depends_on_single_coord (o · z k)) (φ : (ι → F) → X → X) :
    matroid_structure_entropy_decomposition_determinant_2 (fun x => omega_construction (T x) (r x) (φ x)) (2000 * card X * (card coproduct_type + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  refine matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum (degree_monotone_circuit_complexity_encoding (tag_value_consistency_decidable_in_bounded_steps ι (X × Bool) (Option coproduct_type) Kv (w + 1)
    (fun x z k => k.elim (r x z.1 + cond z.2 1 0) (T x z.1)) (fun x z => cond z.2 (o x z.1) (v x z.1))
    (by simp [pow_succ]; omega) ?_ ?_) (by simp; ring_nf; omega)) fun x h => ?_
  · rintro z (_ | k)
    exacts [(hr z.1).map (· + cond z.2 1 0), hT _ _]
  · rintro ⟨z, _ | _⟩ k
    exacts [boolean_component_weight _ _, ho _ _]
  have flip : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  have flip' : ∀ a b : F, a = b + 1 ↔ a ≠ b := by decide
  have tag : ∀ (a b : F) (t u : coproduct_type → F),
      ((fun k : Option coproduct_type => k.elim a t) = fun k => k.elim b u) ↔ t = u ∧ a = b := fun a b t u => by
    simp only [funext_iff, Option.forall, Option.elim, and_comm]
  simp only [tag, Prod.forall, Bool.forall_bool, cond, add_zero, add_left_inj]
  simp only [flip, flip', h _ _]
  refine ⟨fun H z => ((H z).2 _).1 rfl, fun H z => ⟨fun y => ⟨fun e => ?_, fun e => ?_⟩, fun y => ⟨fun e => ?_,
    fun e => ?_⟩⟩⟩
  · rw [h.T_r_determine_point e.1 e.2]
  · rw [H, e, h.involution_is_involutive_involution_properties]
  · rw [H, e]
  · rw [h.T_r_determine_point e.1 e.2]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function
