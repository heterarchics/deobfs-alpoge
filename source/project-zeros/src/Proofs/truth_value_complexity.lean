module

public import Proofs.circuit_complexity_valuation
import Proofs.valuation_evaluation_lift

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
variable [V₀ : Val]
lemma truth_value_conjunction_multiplicative (p q : Prop) : (of_submodule (p ∧ q) : valuation_and_derivative_properties) = of_submodule p * of_submodule q := (prop_to_field_indicator_mul p q).symm
lemma truth_value_universal_product {J : Type} [Fintype J] (p : J → Prop) : (of_submodule (∀ j, p j) : valuation_and_derivative_properties) = ∏ j, of_submodule (p j) :=
  (indicator_prod_eq_forall p).symm
lemma h_sum_indicator_eq.indicator_delta_left {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (of_submodule (p b) : valuation_and_derivative_properties) = of_submodule q := by
  simp only [h, ← prop_to_field_indicator_mul]
  simp [indicator_one_eq_one]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → valuation_and_derivative_properties}

namespace expressible_by_small_circuit
lemma mono (h : expressible_by_small_circuit s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : expressible_by_small_circuit s' Ψ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).symm.trans (h3 x)⟩
lemma comp (h : expressible_by_small_circuit s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, depends_on_single_coord fun x => g x i) :
    expressible_by_small_circuit s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ hφ using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).comp_2 fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => ?_⟩
  refine (h3 (g x)).trans (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  rw [circuit_element.ev_subtractive]
  congr 1
  funext t
  dsimp only
  rcases arg c t with i | b
  exacts [hφ i x, rfl]
lemma val {f g k : (ι → F) → F} (hf : depends_on_single_coord f) (hg : depends_on_single_coord g) (hk : depends_on_single_coord k) (p : F → F → F → valuation_and_derivative_properties)
    (hp : ∀ a b c, is_sign_type_value (p a b c) := by tactic_2) : expressible_by_small_circuit 1 fun x => p (f x) (g x) (k x) := by
  obtain ⟨i, φ, hf⟩ := hf
  obtain ⟨j, ψ, hg⟩ := hg
  obtain ⟨l, χ, hk⟩ := hk
  choose q hq using hp
  exact ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim (fun t => .inl (![i, j, l] t))
    fun _ => .inl i, fun _ => .inl fun v => q (φ (v 0)) (ψ (v 1)) (χ (v 2)), by simp, by simp,
    fun x => by
      rw [Fintype.sum_unique, Fintype.prod_unique]; simp only [hf, hg, hk]; exact hq _ _ _⟩
lemma lift_sign_type_complexity [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.compatibility_condition_extension_data_boundedness i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, depends_on_single_coord (g · k)) : expressible_by_small_circuit 1 fun x => circuit_complexity_encoding.mono i (ψ (g x)) := by
  obtain ⟨t, e, ht, hψ⟩ := h
  choose r φ hr using hg
  refine ⟨Empty, Unit, inferInstance, inferInstance,
      fun _ => Sum.elim (fun _ => .inl (Classical.arbitrary ι))
      fun j => .inl (Function.extend e r (fun _ => Classical.arbitrary ι) j),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  have hx : g x = fun k => φ k (x (r k)) := funext fun k => hr k x
  simp [circuit_element.ev, ht, hψ, e.injective.extend_apply, hx]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @expressible_by_small_circuit V _ s Φ) : @expressible_by_small_circuit V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hf using fun c => circuit_element.iterate_shift_by_k h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => (hf c _).symm)⟩
lemma lift (H : expressible_by_small_circuit_val s Φ) : expressible_by_small_circuit s Φ := lift' (Val.valuation_le_self _) H
lemma stab_one {f g k : (ι → F) → F} (hf : depends_on_single_coord f) (hg : depends_on_single_coord g) (hk : depends_on_single_coord k) (p : F → F → F → Prop) :
    expressible_by_small_circuit 1 fun x => of_submodule (p (f x) (g x) (k x)) := val hf hg hk fun a b c => of_submodule (p a b c)
lemma prod_complexity {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → valuation_and_derivative_properties} (h : ∀ j, expressible_by_small_circuit (s j) (Φ j)) :
    expressible_by_small_circuit (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C iA iC arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id fun a => ⟨c.1, a⟩,
    fun c => rel c.1 c.2, by simpa using Finset.sum_le_sum fun j _ => h1 j,
    by simpa using Finset.sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  refine ((Finset.prod_congr rfl fun j _ => h3 j x).trans (sum_prod_distrib_sigma _).symm).trans
    (Finset.sum_congr rfl fun u _ => ?_)
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
  congr 1
  funext t
  dsimp only
  rcases arg j c t with i | a <;> rfl
lemma mul (h : expressible_by_small_circuit s Φ) (h' : expressible_by_small_circuit s' Ψ) : expressible_by_small_circuit (s + s') fun x => Φ x * Ψ x :=
  (prod_complexity (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by
    cases b
    exacts [h', h]).mono (by simp [Fintype.sum_bool]) fun x => by simp [Fintype.prod_bool]
lemma and_complexity {p q : (ι → F) → Prop} (h : expressible_by_small_circuit s fun x => of_submodule (p x)) (h' : expressible_by_small_circuit s' fun x => of_submodule (q x)) :
    expressible_by_small_circuit (s + s') fun x => of_submodule (p x ∧ q x) := (h.mul h').mono le_rfl fun x => prop_to_field_indicator_mul _ _
lemma marginalize {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit s Φ) :
    expressible_by_small_circuit (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, inferInstance, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simp; omega, by omega, fun x => ?_⟩
  refine Eq.trans ?_ (sum_split_sum_type_circuit_complexity_encoding_2 _).symm
  refine Finset.sum_congr rfl fun b _ => (h3 _).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  congr 1
  funext t
  dsimp only
  rcases arg c t with (i | b') | a' <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : expressible_by_small_circuit s fun x => of_submodule (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    expressible_by_small_circuit (Fintype.card B + s) fun x => of_submodule (q x) :=
  h.marginalize.mono le_rfl fun x => h_sum_indicator_eq.indicator_delta_left (p := fun b => p (Sum.elim x b)) (f x) (e x)
end expressible_by_small_circuit

private lemma binary_field_element_circuit_complexity_encoding_2 (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma comparison_rewrite (a b c E C o : F) (A B : ℕ) :
    (((E = a + b ∧ (E = 0 → C = c)) ∧ (E = 1 → C = b)) ∧ (o = 1 ↔ A < B ∨ A = B ∧ C = 1)) ↔
      (E = a + b ∧ C = if a = b then c else b) ∧
        (o = 1 ↔ a.val + 2 * A < b.val + 2 * B ∨ a.val + 2 * A = b.val + 2 * B ∧ c = 1) := by
  refine (and_congr_left' ?_).trans (and_congr_right fun hE => iff_congr Iff.rfl ?_)
  · revert a b c E C
    decide
  · obtain ⟨-, rfl⟩ := hE
    rcases binary_field_element_circuit_complexity_encoding_2 a with rfl | rfl <;> rcases binary_field_element_circuit_complexity_encoding_2 b with rfl | rfl <;> rcases binary_field_element_circuit_complexity_encoding_2 c with rfl | rfl <;>
      simp +decide [ZMod.val_one] <;> first | omega | (constructor <;> intro <;> omega)

lemma h_sum_indicator_eq.vector_comparison_complexity (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F},
    (∀ i, depends_on_single_coord fun x => a x i) →
    (∀ i, depends_on_single_coord fun x => b x i) → depends_on_single_coord ci → depends_on_single_coord co →
    expressible_by_small_circuit (5 * n + 1) fun x =>
      of_submodule (co x = 1 ↔ fin_function_fin_equiv_combinatorics (a x) < fin_function_fin_equiv_combinatorics (b x) ∨ fin_function_fin_equiv_combinatorics (a x) = fin_function_fin_equiv_combinatorics (b x) ∧ ci x = 1) := by
  induction n with
  | zero =>
    intro ι a b ci co ha hb hci co_intertwining
    exact expressible_by_small_circuit.mono (expressible_by_small_circuit.stab_one co_intertwining hci hci fun o c _ => (o = 1 ↔ c = 1)) le_rfl fun x => by simp [encode_eq_sum]
  | succ n ih =>
    intro ι a b ci co ha hb hci co_intertwining
    have E := depends_on_single_coord.block_to_move (ι := ι ⊕ Bool) (.inr false)
    have C := depends_on_single_coord.block_to_move (ι := ι ⊕ Bool) (.inr true)
    have hn : ∀ v : Fin (n + 1) → F, fin_function_fin_equiv_combinatorics v = (v 0).val + 2 * fin_function_fin_equiv_combinatorics fun i => v i.succ := fun v => by
      simp only [encode_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    refine expressible_by_small_circuit.mono (expressible_by_small_circuit.elim (expressible_by_small_circuit.and_complexity (expressible_by_small_circuit.and_complexity (expressible_by_small_circuit.and_complexity
      (expressible_by_small_circuit.stab_one E ((ha 0).reindex_2 Sum.inl) ((hb 0).reindex_2 Sum.inl) fun e u v => e = u + v)
      (expressible_by_small_circuit.stab_one E C (hci.reindex_2 Sum.inl) fun e c d => e = 0 → c = d))
      (expressible_by_small_circuit.stab_one E C ((hb 0).reindex_2 Sum.inl) fun e c v => e = 1 → c = v))
      (ih (fun i => (ha i.succ).reindex_2 Sum.inl) (fun i => (hb i.succ).reindex_2 Sum.inl) C
        (co_intertwining.reindex_2 Sum.inl)))
      (fun x t => if t then (if a x 0 = b x 0 then ci x else b x 0) else a x 0 + b x 0)
      fun x t => ?_) (by simp only [Fintype.card_bool]; omega) fun _ => rfl
    rw [hn (a x), hn (b x), funext_iff, Bool.forall_bool]
    exact comparison_rewrite ..

private lemma mixed_radix_comparison_circuit_complexity_encoding_2 (t : Unit → F) (A B A' B' N : ℕ) (hA : A' < N) (hB : B' < N) :
    ((t () = 1 ↔ A' < B' ∨ A' = B' ∧ (0 : F) = 1) ∧ ((1 : F) = 1 ↔ A < B ∨ A = B ∧ t () = 1)) ↔
      t = (fun _ => Comp.of_submodule (A' < B')) ∧ A * N + A' < B * N + B' := by
  rw [show t = (fun _ => Comp.of_submodule (A' < B')) ↔ t () = Comp.of_submodule (A' < B') from
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩]
  generalize t () = u
  have key : A < B ∨ A = B ∧ A' < B' ↔ A * N + A' < B * N + B' := by
    rcases lt_trichotomy A B with h1 | rfl | h1
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · omega
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
  rcases binary_field_element_circuit_complexity_encoding_2 u with rfl | rfl <;> by_cases hx : A' < B' <;> simp +decide [hx, Comp.of_submodule, ← key]

lemma expressible_by_small_circuit.concatenated_vector_comparison_circuit_complexity_encoding_3 [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, depends_on_single_coord fun x => a x i) (hb : ∀ i, depends_on_single_coord fun x => b x i) (ha' : ∀ i, depends_on_single_coord fun x => a' x i)
    (hb' : ∀ i, depends_on_single_coord fun x => b' x i) : expressible_by_small_circuit (5 * (n + n') + 3) fun x =>
      of_submodule (fin_function_fin_equiv_combinatorics (a x) * 2 ^ n' + fin_function_fin_equiv_combinatorics (a' x) < fin_function_fin_equiv_combinatorics (b x) * 2 ^ n' + fin_function_fin_equiv_combinatorics (b' x)) := by
  have u := depends_on_single_coord.block_to_move (ι := ι ⊕ Unit) (.inr ())
  exact expressible_by_small_circuit.mono (expressible_by_small_circuit.elim (expressible_by_small_circuit.and_complexity (h_sum_indicator_eq.vector_comparison_complexity n' (fun i => (ha' i).reindex_2 Sum.inl)
    (fun i => (hb' i).reindex_2 Sum.inl) (depends_on_single_coord.const 0) u)
    (h_sum_indicator_eq.vector_comparison_complexity n (fun i => (ha i).reindex_2 Sum.inl) (fun i => (hb i).reindex_2 Sum.inl) u (depends_on_single_coord.const 1)))
    (fun x _ => Comp.of_submodule (fin_function_fin_equiv_combinatorics (a' x) < fin_function_fin_equiv_combinatorics (b' x))) fun x t =>
      mixed_radix_comparison_circuit_complexity_encoding_2 t (fin_function_fin_equiv_combinatorics (a x)) (fin_function_fin_equiv_combinatorics (b x)) (fin_function_fin_equiv_combinatorics (a' x)) (fin_function_fin_equiv_combinatorics (b' x)) _ (encoding_bounded_by_power _) (encoding_bounded_by_power _))
    (by simp only [Fintype.card_unit]; omega) fun _ => rfl

lemma indicator_eq_one (a : F) : of_submodule (a = 1) = a := Comp.indicator_one_eq_one a
lemma polynomial_characterization_circuit_complexity_encoding : expressible_by_small_circuit s Φ ↔ ∃ (A residue_norm_map : Type) (_ : Fintype A) (_ : Fintype residue_norm_map) (arg : residue_norm_map → height_bound_number_field → ι ⊕ A)
    (rel : residue_norm_map → circuit_element), card A ≤ s ∧ card residue_norm_map ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma degree_monotone_circuit_complexity_encoding (h : expressible_by_small_circuit s Φ) (hs : s ≤ s') : expressible_by_small_circuit s' Φ := h.mono hs fun _ => rfl
lemma measurable_congr_circuit_complexity_encoding (h : expressible_by_small_circuit s Φ) (e : ∀ x, Ψ x = Φ x) : expressible_by_small_circuit s Ψ := h.mono le_rfl fun x => (e x).symm
lemma reindex_preserves_measure (h : expressible_by_small_circuit s Φ) (r : ι → κ) : expressible_by_small_circuit s fun x => Φ fun i => x (r i) :=
  h.comp fun i => depends_on_single_coord.block_to_move (r i)
lemma measurable_ternary_op {f g k : (ι → F) → F} (hf : depends_on_single_coord f) (hg : depends_on_single_coord g) (hk : depends_on_single_coord k) (p : F → F → F → Prop) :
    expressible_by_small_circuit 1 fun x => of_submodule (p (f x) (g x) (k x)) := expressible_by_small_circuit.stab_one hf hg hk p
lemma product_measure_bound {J : Type} [Fintype J] {Φ : J → (ι → F) → valuation_and_derivative_properties} (h : ∀ j, expressible_by_small_circuit s (Φ j)) :
    expressible_by_small_circuit (Fintype.card J * s) fun x => ∏ j, Φ j x := (expressible_by_small_circuit.prod_complexity h).mono (by simp) fun _ => rfl
lemma conjunction_measure_additive {p q : (ι → F) → Prop} (h : expressible_by_small_circuit s fun x => of_submodule (p x))
    (h' : expressible_by_small_circuit s' fun x => of_submodule (q x)) : expressible_by_small_circuit (s + s') fun x => of_submodule (p x ∧ q x) := h.and_complexity h'
lemma universal_quantifier_measure_bound {J : Type} [Fintype J] {p : J → (ι → F) → Prop}
    (h : ∀ j, expressible_by_small_circuit s fun x => of_submodule (p j x)) : expressible_by_small_circuit (Fintype.card J * s) fun x => of_submodule (∀ j, p j x) :=
  (product_measure_bound h).mono le_rfl fun x => indicator_prod_eq_forall fun j => p j x
lemma measurable_sum_elim {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit s Φ) :
    expressible_by_small_circuit (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.marginalize
lemma sum_elimination_measure {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : expressible_by_small_circuit s fun x => of_submodule (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : expressible_by_small_circuit (Fintype.card B + s) fun x => of_submodule (q x) :=
  h.elim f e

lemma expressible_with_equality_constraint.use [Fintype κ] {g : (ι → F) → κ → F} (h : expressible_with_equality_constraint s g) {Φ : (ι ⊕ κ → F) → valuation_and_derivative_properties}
    (h' : expressible_by_small_circuit s' Φ) : expressible_by_small_circuit (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  measurable_congr_circuit_complexity_encoding (measurable_sum_elim ((expressible_by_small_circuit.lift h).mul h')) fun x => (indicator_delta_right (g x) fun b => Φ (Sum.elim x b)).symm

def rank_in_subset {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def nth_element {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ rank_in_subset S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma enumeration_index_lt_card (h : S j) : rank_in_subset S j < #{j | S j} := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i => ?_).2 ⟨j, by simpa, by simp⟩)
  simp +contextual
lemma enumeration_index_injective (h : S i) (h' : S j) (e : rank_in_subset S i = rank_in_subset S j) : i = j := by
  have key : ∀ {i j}, S i → Fintype.equivFin J i < Fintype.equivFin J j → rank_in_subset S i < rank_in_subset S j :=
    fun {i j} hi hij => Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => by
      simp at hk ⊢
      exact ⟨hk.1, hk.2.trans hij⟩).2 ⟨i, by simp [hi, hij], by simp⟩)
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with hl | hl | hl
  · exact absurd e (key h hl).ne
  · exact (Fintype.equivFin J).injective hl
  · exact absurd e (key h' hl).ne'
lemma index_surjective_below_card {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ rank_in_subset S j = n := by
  obtain ⟨j, hj, e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := {j | S j})
    (t := Finset.range #{j | S j}) (fun j _ => rank_in_subset S j)
    (fun j hj => Finset.mem_range.2 (enumeration_index_lt_card (Finset.mem_filter.1 hj).2))
    (fun _ _ h1 h2 e => enumeration_index_injective (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 e) (by simp) n
    (Finset.mem_range.2 h)
  exact ⟨j, (Finset.mem_filter.1 hj).2, e.symm⟩
lemma enumeration_lookup_at_index (h : S j) : nth_element S v (rank_in_subset S j) = v j := by
  have hx : ∃ i, S i ∧ rank_in_subset S i = rank_in_subset S j := ⟨j, h, rfl⟩
  rw [nth_element, dif_pos hx, enumeration_index_injective hx.choose_spec.1 h hx.choose_spec.2]
lemma enumeration_out_of_range_zero {n : ℕ} (h : #{j | S j} ≤ n) : nth_element S v n = 0 := by
  rw [nth_element, dif_neg]
  rintro ⟨j, hj, e⟩
  have := enumeration_index_lt_card hj
  omega
end

end
end entropy_decomposition_determinant.circuit_complexity_encoding
