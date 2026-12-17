module

public import Proofs.circuit_complexity_valuation
import Proofs.mass_valuation_monotone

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
variable [V₀ : Val]
lemma card_conj (p q : Prop) : (is_unit_of_is_unit_submodule (p ∧ q) : nnreal_weighted_index) = is_unit_of_is_unit_submodule p * is_unit_of_is_unit_submodule q := (prop_to_field_indicator_mul ..).symm
lemma card_forall {J : Type} [Fintype J] (p : J → Prop) : (is_unit_of_is_unit_submodule (∀ j, p j) : nnreal_weighted_index) = ∏ j, is_unit_of_is_unit_submodule (p j) := (prod_ite_eq_ite_all ..).symm
lemma h_sum_indicator_eq.sum_ite_eq_left {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (is_unit_of_is_unit_submodule (p b) : nnreal_weighted_index) = is_unit_of_is_unit_submodule q := by
  simp only [h, card_conj]
  rw [sum_eq_single a (fun b _ hb => by simp [is_unit_of_is_unit_submodule, hb]) (by simp)]; simp [is_unit_of_is_unit_submodule]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → nnreal_weighted_index}
lemma h_sum_indicator_eq.sum_sum_elim_decompose {A B : Type} [Fintype A] [Fintype B] (f : (A ⊕ B → F) → nnreal_weighted_index) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun u => by
    congr 1; funext i; cases i <;> rfl

namespace expressible_by_small_circuit
lemma mono (h : expressible_by_small_circuit s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : expressible_by_small_circuit s' Ψ :=
  let ⟨A, C, a, c, d, f, g, i, j⟩ := h
  ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => e x ▸ j x⟩
lemma comp (h : expressible_by_small_circuit s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, depends_on_single_coord fun x => g x i) : expressible_by_small_circuit s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).sub_2 fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [circuit_element.map_evaluation_lemma]
  refine sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg c t
  exacts [e _ _, rfl]
lemma val {f g k : (ι → F) → F} (hf : depends_on_single_coord f) (hg : depends_on_single_coord g) (hk : depends_on_single_coord k) (p : F → F → F → nnreal_weighted_index)
    (hp : ∀ a b c, is_sign_type_value (p a b c) := by tactic_2) : expressible_by_small_circuit 1 fun x => p (f x) (g x) (k x) := by
  choose q hq using hp
  refine comp (Φ := fun v : Fin 3 → F => p (v 0) (v 1) (v 2)) (g := fun x => ![f x, g x, k x])
    ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim .inl fun _ => .inl 0,
      fun _ => .inl fun v => q (v 0) (v 1) (v 2), by simp, by simp, fun x => ?_⟩
    fun i => by fin_cases i <;> assumption
  simp [circuit_element.ev, hq]
lemma local_factor_poly [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.compatibility_condition_extension_data_boundedness i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, depends_on_single_coord (g · k)) : expressible_by_small_circuit 1 fun x => circuit_complexity_encoding.mono i (ψ (g x)) := by
  obtain ⟨t, e, h_homogeneous, hφ⟩ := h
  choose r φ hr using hg
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨Empty, Unit, inferInstance, inferInstance,
    fun _ => Sum.elim (fun _ => .inl i₀) fun k => .inl (Function.extend e r (fun _ => i₀) k),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [circuit_element.ev, h_homogeneous, hφ, e.injective.extend_apply, ← hr]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @expressible_by_small_circuit V _ s Φ) : @expressible_by_small_circuit V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose linearized_difference_wronskian_resultant_transcendence_invarian r e using fun c => circuit_element.gen_sub_iterate h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), linearized_difference_wronskian_resultant_transcendence_invarian, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun a _ => prod_congr rfl fun c _ => (e c _).symm
lemma lift (H : expressible_by_small_circuit_val s Φ) : expressible_by_small_circuit s Φ := lift' (Val.valuation_le_self V₀) H
lemma one_2 {f g k : (ι → F) → F} (hf : depends_on_single_coord f) (hg : depends_on_single_coord g) (hk : depends_on_single_coord k) (p : F → F → F → Prop) :
    expressible_by_small_circuit 1 fun x => is_unit_of_is_unit_submodule (p (f x) (g x) (k x)) := val hf hg hk fun a b c => is_unit_of_is_unit_submodule (p a b c)
lemma finite_product_polynomials {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → nnreal_weighted_index} (h : ∀ j, expressible_by_small_circuit (s j) (Φ j)) :
    expressible_by_small_circuit (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C choice_I2_lower_bound choice_lower_bound arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id (Sigma.mk c.1), fun c => rel c.1 c.2,
    by simpa using sum_le_sum fun j _ => h1 j, by simpa using sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  simp only [h3, Fintype.prod_sum, Fintype.prod_sigma]
  refine Fintype.sum_equiv (Equiv.piCurry fun j (_ : A j) => F).symm _ _ fun a =>
    prod_congr rfl fun j _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg j c t <;> rfl
lemma mul (h : expressible_by_small_circuit s Φ) (h' : expressible_by_small_circuit s' Ψ) : expressible_by_small_circuit (s + s') fun x => Φ x * Ψ x :=
  (finite_product_polynomials (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by cases b <;> assumption).mono
    (by simp) fun x => by simp
lemma ramsey_and {p q : (ι → F) → Prop} (h : expressible_by_small_circuit s fun x => is_unit_of_is_unit_submodule (p x)) (h' : expressible_by_small_circuit s' fun x => is_unit_of_is_unit_submodule (q x)) :
    expressible_by_small_circuit (s + s') fun x => is_unit_of_is_unit_submodule (p x ∧ q x) := (h.mul h').mono le_rfl fun _ => (card_conj _ _).symm
lemma all {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, expressible_by_small_circuit s fun x => is_unit_of_is_unit_submodule (p j x)) :
    expressible_by_small_circuit (Fintype.card J * s) fun x => is_unit_of_is_unit_submodule (∀ j, p j x) := (finite_product_polynomials h).mono (by simp) fun _ => (card_forall _).symm
lemma eval_finset_sum_valuation_height_bounds_5 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → nnreal_weighted_index} (h : expressible_by_small_circuit s Φ) :
    expressible_by_small_circuit (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, h_sum_indicator_eq.sum_sum_elim_decompose]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases arg c t with (_ | _) | _ <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : expressible_by_small_circuit s fun x => is_unit_of_is_unit_submodule (p x)) (f : (ι → F) → B → F) (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    expressible_by_small_circuit (Fintype.card B + s) fun x => is_unit_of_is_unit_submodule (q x) := h.eval_finset_sum_valuation_height_bounds_5.mono le_rfl fun x => h_sum_indicator_eq.sum_ite_eq_left _ (e x)
end expressible_by_small_circuit

lemma h_sum_indicator_eq.lexicographic_order_comparison (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F}, (∀ i, depends_on_single_coord fun x => a x i) →
    (∀ i, depends_on_single_coord fun x => b x i) → depends_on_single_coord ci → depends_on_single_coord co →
    expressible_by_small_circuit (5 * n + 1) fun x => is_unit_of_is_unit_submodule (co x = 1 ↔ fin_function_fin_equiv_combinatorics (a x) < fin_function_fin_equiv_combinatorics (b x) ∨ fin_function_fin_equiv_combinatorics (a x) = fin_function_fin_equiv_combinatorics (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun _ _ hi ho => (expressible_by_small_circuit.one_2 ho hi hi fun o i _ => o = 1 ↔ i = 1).mono le_rfl fun x => by simp [encode_eq_sum]
  | succ n ih =>
    intro ι a b ci co ha hb hi ho
    have v : ∀ t, depends_on_single_coord fun x : ι ⊕ Bool → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
    refine (((expressible_by_small_circuit.one_2 (v false) ((ha 0).multi_poly_index_map Sum.inl) ((hb 0).multi_poly_index_map Sum.inl) fun e p q => e = p + q).ramsey_and
      (((expressible_by_small_circuit.one_2 (v false) (v true) (hi.multi_poly_index_map Sum.inl) fun e c i => e = 0 → c = i).ramsey_and
        (expressible_by_small_circuit.one_2 (v false) (v true) ((hb 0).multi_poly_index_map Sum.inl) fun e c q => e = 1 → c = q)).ramsey_and
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (fun i => (ha _).multi_poly_index_map Sum.inl) (fun i => (hb _).multi_poly_index_map Sum.inl) (v true) (ho.multi_poly_index_map Sum.inl)))).elim
      (fun x t => cond t (if a x 0 = b x 0 then ci x else b x 0) (a x 0 + b x 0)) fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ c : Fin (n + 1) → F, fin_function_fin_equiv_combinatorics c = (c 0).val + 2 * fin_function_fin_equiv_combinatorics fun i => c i.succ := fun c => by
      simp only [encode_eq_sum, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), funext_iff, Bool.forall_bool, cond]
    generalize (fin_function_fin_equiv_combinatorics fun i => a x i.succ) = A, (fin_function_fin_equiv_combinatorics fun i => b x i.succ) = B, a x 0 = p, b x 0 = q, ci x = i,
      u false = y, u true = z
    have k : ∀ p q i y z : F, y = p + q ∧ (y = 0 → z = i) ∧ (y = 1 → z = q) ↔
      y = p + q ∧ z = if p = q then i else q := by decide
    have degree_formula_local_embedding_approximation : ∀ p q i : F, (if p = q then i else q) = 1 ↔ p.val < q.val ∨ p.val = q.val ∧ i = 1 := by decide
    rw [← and_assoc, k]
    refine and_congr_right fun h => iff_congr Iff.rfl ?_
    have := ZMod.val_lt p; have := ZMod.val_lt q
    rw [h.2, degree_formula_local_embedding_approximation]
    by_cases hi : i = 1 <;> simp only [hi, and_true, and_false, or_false] <;> omega

lemma expressible_by_small_circuit.concatenated_vector_comparison_circuit_complexity_encoding_2 [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, depends_on_single_coord fun x => a x i) (hb : ∀ i, depends_on_single_coord fun x => b x i) (ha' : ∀ i, depends_on_single_coord fun x => a' x i)
    (hb' : ∀ i, depends_on_single_coord fun x => b' x i) : expressible_by_small_circuit (5 * (n + n') + 3) fun x =>
      is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (a x) * 2 ^ n' + fin_function_fin_equiv_combinatorics (a' x) < fin_function_fin_equiv_combinatorics (b x) * 2 ^ n' + fin_function_fin_equiv_combinatorics (b' x)) := by
  refine (((h_sum_indicator_eq.lexicographic_order_comparison n' (fun i => (ha' i).multi_poly_index_map Sum.inl) (fun i => (hb' i).multi_poly_index_map Sum.inl) (depends_on_single_coord.const 0)
    (depends_on_single_coord.block_to_move (.inr ()))).ramsey_and (h_sum_indicator_eq.lexicographic_order_comparison n (fun i => (ha i).multi_poly_index_map Sum.inl) (fun i => (hb i).multi_poly_index_map Sum.inl)
    (depends_on_single_coord.block_to_move (.inr ())) (depends_on_single_coord.const 1))).elim (fun x _ => Comp.is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (a' x) < fin_function_fin_equiv_combinatorics (b' x))) fun x u => ?_).mono
    (by simp; omega) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, funext_iff, Unique.forall_iff]
  have k : (u () = 1 ↔ fin_function_fin_equiv_combinatorics (a' x) < fin_function_fin_equiv_combinatorics (b' x)) ↔ u () = Comp.is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (a' x) < fin_function_fin_equiv_combinatorics (b' x)) :=
    ⟨fun h => by rw [← h, Comp.prop_to_field_indicator_unfold], fun h => by rw [h]; simp [Comp.is_unit_of_is_unit_submodule]⟩
  rw [← k]
  refine and_congr_right fun h => ?_
  have := encode_lt_two_pow (a' x); have := encode_lt_two_pow (b' x)
  rw [h]
  show fin_function_fin_equiv_combinatorics (a x) < fin_function_fin_equiv_combinatorics (b x) ∨ fin_function_fin_equiv_combinatorics (a x) = fin_function_fin_equiv_combinatorics (b x) ∧ fin_function_fin_equiv_combinatorics (a' x) < fin_function_fin_equiv_combinatorics (b' x) ↔ _
  rcases lt_trichotomy (fin_function_fin_equiv_combinatorics (a x)) (fin_function_fin_equiv_combinatorics (b x)) with l | l | l
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · rw [l]; omega
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

lemma indicator_eq_one (a : F) : is_unit_of_is_unit_submodule (a = 1) = a := Comp.prop_to_field_indicator_unfold a
lemma polynomial_characterization_circuit_complexity_encoding : expressible_by_small_circuit s Φ ↔ ∃ (A residue_norm_map : Type) (_ : Fintype A) (_ : Fintype residue_norm_map) (arg : residue_norm_map → height_bound_number_field → ι ⊕ A)
    (rel : residue_norm_map → circuit_element), card A ≤ s ∧ card residue_norm_map ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma degree_monotone_circuit_complexity_encoding (h : expressible_by_small_circuit s Φ) (hs : s ≤ s') : expressible_by_small_circuit s' Φ := h.mono hs fun _ => rfl
lemma measurable_congr_circuit_complexity_encoding (h : expressible_by_small_circuit s Φ) (e : ∀ x, Ψ x = Φ x) : expressible_by_small_circuit s Ψ := h.mono le_rfl fun x => (e x).symm
lemma measurable_precompose (h : expressible_by_small_circuit s Φ) (r : ι → κ) : expressible_by_small_circuit s fun x => Φ fun i => x (r i) := h.comp fun _ => depends_on_single_coord.block_to_move _
lemma measurable_ternary_op {f g k : (ι → F) → F} (hf : depends_on_single_coord f) (hg : depends_on_single_coord g) (hk : depends_on_single_coord k) (p : F → F → F → Prop) :
    expressible_by_small_circuit 1 fun x => is_unit_of_is_unit_submodule (p (f x) (g x) (k x)) := expressible_by_small_circuit.one_2 hf hg hk p
lemma measurable_finprod {J : Type} [Fintype J] {Φ : J → (ι → F) → nnreal_weighted_index} (h : ∀ j, expressible_by_small_circuit s (Φ j)) :
    expressible_by_small_circuit (Fintype.card J * s) fun x => ∏ j, Φ j x := degree_monotone_circuit_complexity_encoding (expressible_by_small_circuit.finite_product_polynomials h) (by simp)
lemma measurable_and {p q : (ι → F) → Prop} (h : expressible_by_small_circuit s fun x => is_unit_of_is_unit_submodule (p x)) (h' : expressible_by_small_circuit s' fun x => is_unit_of_is_unit_submodule (q x)) :
    expressible_by_small_circuit (s + s') fun x => is_unit_of_is_unit_submodule (p x ∧ q x) := expressible_by_small_circuit.ramsey_and h h'
lemma measurable_forall {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, expressible_by_small_circuit s fun x => is_unit_of_is_unit_submodule (p j x)) :
    expressible_by_small_circuit (Fintype.card J * s) fun x => is_unit_of_is_unit_submodule (∀ j, p j x) := expressible_by_small_circuit.all h
lemma measurable_sum_elim {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → nnreal_weighted_index} (h : expressible_by_small_circuit s Φ) :
    expressible_by_small_circuit (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.eval_finset_sum_valuation_height_bounds_5
lemma measurable_exists_elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : expressible_by_small_circuit s fun x => is_unit_of_is_unit_submodule (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : expressible_by_small_circuit (Fintype.card B + s) fun x => is_unit_of_is_unit_submodule (q x) :=
  expressible_by_small_circuit.elim h f e

lemma transcendental_extension_class_valuation_derivation_degree.use [Fintype κ] {g : (ι → F) → κ → F} (h : transcendental_extension_class_valuation_derivation_degree s g) {Φ : (ι ⊕ κ → F) → nnreal_weighted_index} (h' : expressible_by_small_circuit s' Φ) :
    expressible_by_small_circuit (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  measurable_congr_circuit_complexity_encoding (measurable_sum_elim ((expressible_by_small_circuit.lift h).mul h')) fun x => (sum_ite_eq_right (g x) fun b => Φ (Sum.elim x b)).symm

def rank_in_subset {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def nth_element {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ rank_in_subset S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma rank_lt_card (h : S j) : rank_in_subset S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma rank_injective_circuit_complexity_encoding (h : S i) (h' : S j) (e : rank_in_subset S i = rank_in_subset S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → rank_in_subset S i < rank_in_subset S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
lemma rank_surjective {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ rank_in_subset S j = n := by
  have := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => rank_in_subset S j)
    (fun a ha => mem_range.2 (rank_lt_card (by simpa using ha)))
    (fun a b ha hb => rank_injective_circuit_complexity_encoding (by simpa using ha) (by simpa using hb)) (by simp) n (mem_range.2 h)
  simpa [eq_comm] using this
lemma nth_at_rank (h : S j) : nth_element S v (rank_in_subset S j) = v j := by
  have : ∃ i, S i ∧ rank_in_subset S i = rank_in_subset S j := ⟨j, h, rfl⟩
  rw [nth_element, dif_pos this, rank_injective_circuit_complexity_encoding this.choose_spec.1 h this.choose_spec.2]
lemma nth_out_of_range {n : ℕ} (h : #{j | S j} ≤ n) : nth_element S v n = 0 :=
  dif_neg fun ⟨_, a, b⟩ => by have := rank_lt_card a; omega
end

end
end entropy_decomposition_determinant.circuit_complexity_encoding
