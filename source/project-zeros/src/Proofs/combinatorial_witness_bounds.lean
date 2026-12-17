module
public import Proofs.function_encoding_boundedness

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.sub_base_case

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def matroid_structure_entropy_decomposition_determinant_4 (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → valuation_and_derivative_properties, expressible_by_small_circuit_val s Φ ∧ ∀ x, P x → Φ x = of_submodule (q x)

lemma matroid_structure_entropy_decomposition_determinant_4.intro_2 (h : expressible_by_small_circuit_val s fun x => of_submodule (p x)) (e : ∀ x, P x → (p x ↔ q x)) : matroid_structure_entropy_decomposition_determinant_4 P s q := by
  exact ⟨_, h, fun x hx => prop_to_field_indicator_iff (e x hx)⟩

lemma matroid_structure_entropy_decomposition_determinant_4.mono (h : matroid_structure_entropy_decomposition_determinant_4 P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : matroid_structure_entropy_decomposition_determinant_4 P' s' q' := by
  obtain ⟨Φ, hΦ, hq⟩ := h
  exact ⟨Φ, degree_monotone_circuit_complexity_encoding hΦ hs, fun x hx => (hq x (hP x hx)).trans (prop_to_field_indicator_iff (e x hx))⟩

lemma matroid_structure_entropy_decomposition_determinant_4.and_complexity (h : matroid_structure_entropy_decomposition_determinant_4 P s p) (h' : matroid_structure_entropy_decomposition_determinant_4 (fun x => P x ∧ p x) s' q) : matroid_structure_entropy_decomposition_determinant_4 P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  obtain ⟨Ψ, hΨ, hq⟩ := h'
  refine ⟨fun x => Φ x * Ψ x, hΦ.mul hΨ, fun x hx => ?_⟩
  show Φ x * Ψ x = of_submodule (p x ∧ q x)
  rw [hp x hx, truth_value_conjunction_multiplicative]
  by_cases h : p x
  · rw [hq x ⟨hx, h⟩]
  · simp [of_submodule, h]

lemma matroid_structure_entropy_decomposition_determinant_4.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : matroid_structure_entropy_decomposition_determinant_4 (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : matroid_structure_entropy_decomposition_determinant_4 P (card B + s) q := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  refine ⟨_, measurable_sum_elim hΦ, fun x hx => ?_⟩
  rw [Finset.sum_congr rfl fun b _ => hp (Sum.elim x b) hx]
  exact h_sum_indicator_eq.indicator_delta_left (f x) fun b => e x b hx

lemma eq_bound (h : expressible_by_small_circuit_val s fun x => of_submodule (P x)) {o : (ι → F) → F} (ho : depends_on_single_coord o) :
    expressible_by_small_circuit_val (10 * s + 2) fun x => of_submodule (o x = of_submodule (P x)) := by
  have hb : depends_on_single_coord fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  obtain ⟨i, ψ, hψ⟩ := ho
  have h_intro_var_24 : depends_on_single_coord fun z : ι ⊕ Unit → F => o fun i => z (.inl i) := ⟨.inl i, ψ, fun z => hψ _⟩
  have H := measurable_sum_elim (B := Unit) ((expressible_by_small_circuit.val h_intro_var_24 hb hb fun a c _ =>
    if a = 1 then (of_submodule (c = 1) : valuation_and_derivative_properties) else if c = 1 then -1 else 1).mul
      (support_restriction_preserves_condition _ _ _ _ hb (reindex_preserves_measure h Sum.inl)))
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding H (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (Finset.univ : Finset F) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  have height_zero_one_bound_2 : (0 : F) ≠ 1 := by decide
  rcases binary_field_element_circuit_complexity_encoding_3 (o x) with h0 | h0 <;> by_cases hP : P x <;> simp [h0, hP, of_submodule, height_zero_one_bound_2, height_zero_one_bound_2.symm]

lemma mono_combinatorial_witness_bounds_3 {g : (ι → F) → κ → F} (h : expressible_with_equality_constraint s g) (hs : s ≤ s') : expressible_with_equality_constraint s' g := by
  exact degree_monotone_circuit_complexity_encoding h hs

lemma matroid_structure_entropy_decomposition_determinant_4.total_index_sum [Fintype κ] {g : (ι → F) → κ → F} (hP : expressible_by_small_circuit_val s fun x => of_submodule (P x))
    (h : matroid_structure_entropy_decomposition_determinant_4 (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    expressible_with_equality_constraint (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Ψ, hΨ, hq⟩ := h
  have hc : depends_on_single_coord fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  have h1 := eq_bound (reindex_preserves_measure hP fun i => (Sum.inl (Sum.inl i) : (ι ⊕ κ) ⊕ Unit)) hc
  have h0 : expressible_by_small_circuit_val (card κ) fun z : (ι ⊕ κ) ⊕ Unit → F => of_submodule ((fun k => z (.inl (.inr k))) = fun _ => 0) :=
    equality_indicator_bound (fun k => ⟨.inl (.inr k), id, fun _ => rfl⟩) fun _ => ⟨.inr (), fun _ => 0, fun _ => rfl⟩
  have H := measurable_sum_elim (B := Unit) (h1.mul (ite_complexity_bound_circuit_complexity_encoding hc (reindex_preserves_measure hΨ Sum.inl) h0))
  unfold expressible_with_equality_constraint
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding H (by simp; omega)) fun z => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply]
  rw [show (Finset.univ : Finset F) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have height_zero_one_bound_2 : (0 : F) ≠ 1 := by decide
  by_cases hp : P fun i => z (Sum.inl i)
  · have := hq z hp
    simp_all [of_submodule]
  · simp [hp, of_submodule, height_zero_one_bound_2]
    rfl

variable {X coproduct_type Kv : Type}

def involution_properties (T : X → coproduct_type → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace involution_properties
variable {T : X → coproduct_type → F} {r : X → F} {φ : X → X} (h : involution_properties T r φ)
include h
lemma phi_involutive (x : X) : φ (φ x) = x := by
  exact ((h (φ x) x).1 ⟨((h x _).2 rfl).1.symm, fun e => ((h x _).2 rfl).2 e.symm⟩).symm
lemma phi_fixed_point_free (x : X) : φ x ≠ x := by
  intro e
  exact ((h x _).2 rfl).2 (by rw [e])
lemma T_r_injective {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have hx := (h x _).2 rfl
  rw [← h.phi_involutive x]
  exact ((h (φ x) y).1 ⟨hx.1.symm.trans a, fun e => hx.2 (b.trans e.symm)⟩).symm
end involution_properties

lemma oracle_bound [Fintype X] [Fintype coproduct_type] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → coproduct_type → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, depends_on_single_coord (T · z k)) (hr : ∀ z, depends_on_single_coord (r · z))
    (boolean_component_weight : ∀ z k, depends_on_single_coord (v · z k)) (ho : ∀ z k, depends_on_single_coord (o · z k)) (φ : (ι → F) → X → X) :
    matroid_structure_entropy_decomposition_determinant_4 (fun x => involution_properties (T x) (r x) (φ x)) (2000 * card X * (card coproduct_type + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  have hct : card (X × Bool) ≤ 2 ^ (w + 1) := by
    simp only [Fintype.card_prod, Fintype.card_bool, pow_succ]; omega
  let tag : (ι → F) → X × Bool → Option coproduct_type → F := fun x j k =>
    k.elim (r x j.1 + bif j.2 then 1 else 0) (T x j.1)
  let val : (ι → F) → X × Bool → Kv → F := fun x j => bif j.2 then o x j.1 else v x j.1
  have extend_apply_eq : ∀ j k, depends_on_single_coord (tag · j k) := by
    rintro ⟨z, c⟩ (_ | k)
    · obtain ⟨i, ψ, hψ⟩ := hr z
      exact ⟨i, fun a => ψ a + bif c then 1 else 0, fun x => by simp [tag, hψ]⟩
    · exact hT z k
  have complex_sign_to_zmod2 : ∀ j k, depends_on_single_coord (val · j k) := by
    rintro ⟨z, (_ | _)⟩ k
    · exact boolean_component_weight z k
    · exact ho z k
  have H := tag_value_consistency_decidable_in_bounded_steps ι (X × Bool) (Option coproduct_type) Kv (w + 1) tag val hct extend_apply_eq complex_sign_to_zmod2
  refine ⟨_, degree_monotone_circuit_complexity_encoding H (le_of_eq (by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; ring)), fun x hM => prop_to_field_indicator_iff ?_⟩
  have key : ∀ z c z' c', tag x (z, c) = tag x (z', c') ↔
      T x z = T x z' ∧ r x z + (bif c then 1 else 0) = r x z' + (bif c' then 1 else 0) := by
    intro z c z' c'
    constructor
    · intro e
      exact ⟨funext fun k => congrFun e (some k), congrFun e none⟩
    · rintro ⟨e1, e2⟩
      funext k
      cases k
      exacts [e2, congrFun e1 _]
  have a1 : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  constructor
  · intro H z
    have hz := (hM z _).2 rfl
    simpa [val] using H (z, true) (φ x z, false) ((key ..).2 ⟨hz.1, by simpa using (a1 _ _).2 hz.2⟩)
  · rintro H ⟨z, c⟩ ⟨z', c'⟩ e
    obtain ⟨e1, e2⟩ := (key ..).1 e
    cases c <;> cases c' <;> simp only [Bool.cond_false, Bool.cond_true, add_zero] at e2
    · rw [hM.T_r_injective e1 e2]
    · have : z = φ x z' := (hM z' z).1 ⟨e1.symm, (a1 _ _).1 e2.symm⟩
      simp [val, H z', ← this]
    · have : z' = φ x z := (hM z z').1 ⟨e1, (a1 _ _).1 e2⟩
      simp [val, H z, ← this]
    · rw [hM.T_r_injective e1 (add_right_cancel e2)]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function
