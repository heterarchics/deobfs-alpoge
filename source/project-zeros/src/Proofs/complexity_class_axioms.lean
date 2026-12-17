module

public import Proofs.truth_value_complexity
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
variable [Val]
def support_restriction_prop : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → valuation_and_derivative_properties) (b : (ι → F) → F), depends_on_single_coord b → expressible_by_small_circuit s Φ →
  expressible_by_small_circuit (10 * s) fun x => if b x = 1 then Φ x else 1
def tag_value_consistency_prop : Prop := ∀ (ι J coproduct_type Kv : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → coproduct_type → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, depends_on_single_coord (tag · j k)) → (∀ j k, depends_on_single_coord (val · j k)) →
  expressible_by_small_circuit (1000 * card J * (card coproduct_type + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    of_submodule (∀ j j', tag x j = tag x j' → val x j = val x j')
def tag_value_interpolation_prop : Prop := ∀ (ι J coproduct_type Kv : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kv] (σ T : ℕ)
  (ad : Fin T → ι)
  (tag : (ι → F) → J → coproduct_type → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, depends_on_single_coord (tag · j k)) → (∀ j k, depends_on_single_coord (val · j k)) → ∃ Θ : (bool_vec T → ι → F) → valuation_and_derivative_properties,
  expressible_by_small_shifted_circuit (1000 * card J * (card coproduct_type + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧
    ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = of_submodule (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def action_value_output_checking_prop : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, depends_on_single_coord (act · j)) → (∀ j k, depends_on_single_coord (val · j k)) → (∀ j k, depends_on_single_coord (out · j k)) →
  expressible_by_small_circuit (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    of_submodule (∀ i : Fin n, out x i = nth_element (act x · = 1) (val x) i)
def hahn_series_coefficient_bounds : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (bool_vec T → D ⊕ P → F) → valuation_and_derivative_properties),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧
    expressible_by_small_shifted_circuit (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (bool_vec T × P → F) → valuation_and_derivative_properties, expressible_by_small_circuit_val (s * 2 ^ T) Φ → ∃ d : bool_vec T → D → F,
      ∀ x : bool_vec T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure complexity_class_axioms_circuit_complexity_encoding_3 : Prop where
  mono : ∀ {T ι s s'} {Θ : (bool_vec T → ι → F) → valuation_and_derivative_properties}, expressible_by_small_shifted_circuit s Θ → s ≤ s' → expressible_by_small_shifted_circuit s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → valuation_and_derivative_properties}, expressible_by_small_circuit s Φ → expressible_by_small_shifted_circuit s fun x : bool_vec T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ tiling_type : (bool_vec T → ι → F) → valuation_and_derivative_properties}, expressible_by_small_shifted_circuit s Θ → expressible_by_small_shifted_circuit s' tiling_type →
    expressible_by_small_shifted_circuit (s + s') fun x => Θ x * tiling_type x
  add : ∀ {T ι s s'} {Θ tiling_type : (bool_vec T → ι → F) → valuation_and_derivative_properties}, expressible_by_small_shifted_circuit s Θ → expressible_by_small_shifted_circuit s' tiling_type →
    expressible_by_small_shifted_circuit (10 * (s + s') + T + 1) fun x => Θ x + tiling_type x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (bool_vec T → ι ⊕ B → F) → valuation_and_derivative_properties}, expressible_by_small_shifted_circuit s Θ →
    expressible_by_small_shifted_circuit (card B + s) fun x => ∑ b : bool_vec T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (bool_vec T → ι → F) → valuation_and_derivative_properties} {f : (κ → F) → ι → F}, expressible_by_small_shifted_circuit s Θ →
    (∀ i, depends_on_single_coord (f · i)) →
    expressible_by_small_shifted_circuit s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (bool_vec T → ι → F) → valuation_and_derivative_properties}, expressible_by_small_shifted_circuit s Θ →
    expressible_by_small_circuit (2 ^ T * s) fun x : bool_vec T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma constant_one_complexity : expressible_by_small_circuit s fun _ : ι → F => 1 :=
  (expressible_by_small_circuit.prod_complexity (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 1) nofun).mono (by simp)
    fun _ => by simp

private lemma conditional_composition_complexity {v o : (ι → F) → F} (boolean_component_weight : depends_on_single_coord v) (ho : depends_on_single_coord o) {G : F → (ι → F) → valuation_and_derivative_properties}
    {t : F → ℕ} (hG : ∀ c, expressible_by_small_circuit (t c) fun y : ι ⊕ F → F =>
      if y (Sum.inr c) = 1 then G c (fun j => y (Sum.inl j)) else 1) :
    expressible_by_small_circuit (4 + ∑ c, t c) fun x => if o x = 1 then G (v x) x else 1 := by
  have hr := universal_quantifier_measure_bound fun c : F => measurable_ternary_op (depends_on_single_coord.block_to_move (Sum.inr c)) (boolean_component_weight.reindex_2 Sum.inl) (ho.reindex_2 Sum.inl)
    fun u w z => u = of_submodule (w = c) * z
  refine (measurable_sum_elim (hr.mul (expressible_by_small_circuit.prod_complexity hG))).mono (by simp <;> omega)
    fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, indicator_delta_right]
  rw [Finset.prod_eq_single (v x) (fun c _ hc => by simp [of_submodule, Ne.symm hc]) (by simp)]
  eta_reduce
  simp [of_submodule]

lemma finite_conditional_complexity_bound (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F)
    (f : (Fin n → F) → valuation_and_derivative_properties),
    (∀ y, is_sign_type_value (f y)) → (∀ i, depends_on_single_coord (a · i)) → depends_on_single_coord o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ expressible_by_small_circuit s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf ha ho
    exact ⟨1, by norm_num, (expressible_by_small_circuit.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => is_sign_type_value.pred_ite (hf 0) is_sign_type_value.stab_one).mono le_rfl fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    choose t ht hn using fun c : F => ih (ι := ι ⊕ F) (fun y => Fin.tail (a fun j => y (Sum.inl j)))
      (fun y => y (Sum.inr c)) (fun z => f (Fin.cons c z)) (fun _ => hf _)
      (fun i => (ha i.succ).reindex_2 _) (depends_on_single_coord.block_to_move _)
    have hs := sum_le_sum fun c (_ : c ∈ univ) => ht c
    simp [sum_add_distrib] at hs
    exact ⟨_, by rw [pow_succ]; omega, (conditional_composition_complexity (G := fun c x => f (Fin.cons c (Fin.tail (a x))))
      (ha 0) ho hn).mono le_rfl fun x => by rw [Fin.cons_self_tail]⟩

private lemma unit_sum_evaluation (G : (Unit → F) → valuation_and_derivative_properties) (c : F) :
    ∑ b : Unit → F, of_submodule (b () = c) * G b = G fun _ => c := by
  rw [Fintype.sum_eq_single fun _ => c]
  · simp [of_submodule]
  · intro b hb
    rw [negative_eq_zero, zero_mul]
    exact fun e => hb (funext fun _ => e)

theorem bounded_function_complexity (ι : Type) [Fintype ι] (Φ : (ι → F) → valuation_and_derivative_properties) (hΦ : ∀ x, is_sign_type_value (Φ x) := by tactic_2) :
    expressible_by_small_circuit (8 * 2 ^ card ι) Φ := by
  let e := Fintype.equivFin ι
  obtain ⟨s, hs, h⟩ := finite_conditional_complexity_bound (card ι) (ι := ι ⊕ Unit) (fun y i => y (Sum.inl (e.symm i)))
    (fun y => y (Sum.inr ())) (fun z => Φ fun j => z (e j)) (fun _ => hΦ _) (fun _ => depends_on_single_coord.block_to_move _)
    (depends_on_single_coord.block_to_move _)
  refine (measurable_sum_elim ((measurable_ternary_op (depends_on_single_coord.block_to_move (Sum.inr ())) (depends_on_single_coord.block_to_move (Sum.inr ())) (depends_on_single_coord.block_to_move (Sum.inr ()))
    fun u _ _ => u = 1).mul h)).mono (by simp <;> omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, unit_sum_evaluation]
  simp

private lemma evaluation_complexity_one (arg : height_bound_number_field → ι) (rel : circuit_element) : expressible_by_small_circuit 1 fun x => rel.ev fun t => x (arg t) :=
  ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => Sum.inl (arg t), fun _ => rel, by simp,
    by simp, fun x => by simp⟩

lemma conditional_evaluation_complexity {b : (ι → F) → F} (hb : depends_on_single_coord b) (arg : height_bound_number_field → ι) (rel : circuit_element) :
    expressible_by_small_circuit 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with r | ⟨tb, g, l⟩
  · refine (conditional_composition_complexity (G := fun c x => (r ![c, x (arg (Sum.inl 1)), x (arg (Sum.inl 2))] : valuation_and_derivative_properties))
      (depends_on_single_coord.block_to_move (arg (Sum.inl 0))) hb fun c => expressible_by_small_circuit.val (depends_on_single_coord.block_to_move (Sum.inr c))
      (depends_on_single_coord.block_to_move (Sum.inl (arg (Sum.inl 1)))) (depends_on_single_coord.block_to_move (Sum.inl (arg (Sum.inl 2)))) fun u v w =>
        if u = 1 then (r ![c, v, w] : valuation_and_derivative_properties) else 1).mono (by simp) fun x => ?_
    simp only [circuit_element.ev, Sum.elim_inl]
    congr
    ext t
    fin_cases t <;> rfl
  have h := evaluation_complexity_one (ι := ι ⊕ Unit)
    (Sum.elim (fun t => if t = 0 then Sum.inr () else Sum.inl (arg (Sum.inl t)))
    fun k => Sum.inl (arg (Sum.inr k))) (Sum.inr (tb, id, l) : circuit_element)
  refine (measurable_sum_elim ((measurable_ternary_op (depends_on_single_coord.block_to_move (Sum.inr ())) (hb.reindex_2 Sum.inl)
    (depends_on_single_coord.block_to_move (Sum.inl (arg (Sum.inl 0))))
    fun u w z => u = of_submodule (w = 1) * g z).mul h)).mono (by simp) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, unit_sum_evaluation]
  eta_reduce
  by_cases hx : b x = 1 <;> simp [circuit_element.ev, hx, of_submodule]

theorem main_complexity_result_circuit_complexity_encoding : support_restriction_prop := by
  rintro ι s Φ b hb ⟨A, residue_norm_map, _, _, arg, rel, hA, hC, hΦ⟩
  refine (measurable_sum_elim ((product_measure_bound fun c => conditional_evaluation_complexity (hb.reindex_2 Sum.inl) (arg c) (rel c)).mul
    (universal_quantifier_measure_bound fun a => measurable_ternary_op (hb.reindex_2 Sum.inl) (depends_on_single_coord.block_to_move (Sum.inr a)) (depends_on_single_coord.block_to_move (Sum.inr a))
      fun u w _ => u ≠ 1 → w = 0))).mono (by omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  by_cases hx : b x = 1
  · simp [hx, hΦ]
  · simp [hx, of_submodule, ← funext_iff]

lemma sum_decompose_sum_type_circuit_complexity_encoding_3 {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → valuation_and_derivative_properties) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  exact (((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ =>
    (Equiv.sumArrowEquivProdArrow A B F).symm)).sum_comp f).symm.trans
    (Fintype.sum_prod_type' fun (a : X → A → F) (b : X → B → F) => f fun g => Sum.elim (a g) (b g))

variable {Θ tiling_type : (bool_vec T → ι → F) → valuation_and_derivative_properties}
lemma approx_monotone_increasing (h : expressible_by_small_shifted_circuit s Θ) (hs : s ≤ s') (e : ∀ x, tiling_type x = Θ x) : expressible_by_small_shifted_circuit s' tiling_type := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).trans (h3 x)⟩
lemma approx_product_shift {Ψ : (bool_vec T × ι → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit s Ψ) :
    expressible_by_small_shifted_circuit s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t =>
    (arg c t).elim (fun p => (p.1, Sum.inl p.2)) fun a => (0, Sum.inr a),
    rel, h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_prod_distrib_finite]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with p | a <;> simp [hp]
lemma approx_sum_type_extend {B : Type} [Fintype B] {Θ : (bool_vec T → ι ⊕ B → F) → valuation_and_derivative_properties} (h : expressible_by_small_shifted_circuit s Θ) :
    expressible_by_small_shifted_circuit (card B + s) fun x => ∑ b : bool_vec T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1,
    ((arg c t).2.elim (Sum.elim Sum.inl fun b => Sum.inr (Sum.inl b)) fun a => Sum.inr (Sum.inr a) :
      ι ⊕ (B ⊕ A))), rel,
    by simp <;> omega, by omega, fun x => ?_⟩
  rw [sum_decompose_sum_type_circuit_complexity_encoding_3]
  simp only [h3]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => prod_congr rfl fun g _ =>
    prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, (i | i) | i⟩ <;> simp [hp]
lemma approx_mul_circuit_complexity_encoding_3 (h : expressible_by_small_shifted_circuit s Θ) (h' : expressible_by_small_shifted_circuit s' tiling_type) : expressible_by_small_shifted_circuit (s + s') fun x => Θ x * tiling_type x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', linearized_difference_wronskian_resultant_transcendence_invarian, h_coeff_eq_5, h2', h_g3_fixed⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance,
    Sum.elim (fun c t => ((arg c t).1, (arg c t).2.map id .inl))
    fun c t => ((arg' c t).1, (arg' c t).2.map id .inr), Sum.elim rel linearized_difference_wronskian_resultant_transcendence_invarian,
    by simp <;> omega, by simp <;> omega, fun x => ?_⟩
  simp only [h3, h_g3_fixed]
  rw [sum_decompose_sum_type_circuit_complexity_encoding_3, sum_mul_sum]
  simp [← prod_mul_distrib, Fintype.prod_sum_type, Sum.elim_map, Function.comp_def]
lemma approx_compose {f : (κ → F) → ι → F} (h : expressible_by_small_shifted_circuit s Θ) (hf : ∀ i, depends_on_single_coord (f · i)) :
    expressible_by_small_shifted_circuit s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose j φ hj using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map j id),
    fun c => (rel c).comp_2 fun t => (arg c t).2.elim φ fun _ => id, h1, h2, fun x => ?_⟩
  simp only [h3, circuit_element.ev_subtractive]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | a⟩ <;> simp [hp, hj]
lemma approx_reindex_product (h : expressible_by_small_shifted_circuit s Θ) : expressible_by_small_circuit (2 ^ T * s) fun x : bool_vec T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨bool_vec T × A, bool_vec T × C, inferInstance, inferInstance, fun p t =>
    (arg p.2 t).2.map (p.1 + (arg p.2 t).1, ·) (p.1 + (arg p.2 t).1, ·), fun p => rel p.2,
    by simp [h1], by simp [h2],
    fun x => ?_⟩
  simp only [h3]
  rw [← (Equiv.curry (bool_vec T) A F).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | b⟩ <;> simp [hp]
lemma approx_indicator (h : expressible_by_small_shifted_circuit s Θ) (b : ι) (v : F) : ∃ tiling_type : (bool_vec T → ι → F) → valuation_and_derivative_properties, expressible_by_small_shifted_circuit (10 * s) tiling_type ∧
    ∀ x c, (∀ g, x g b = c) → tiling_type x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hf : depends_on_single_coord fun y : bool_vec T × (ι ⊕ A) → F => (of_submodule (y (0, Sum.inl b) = v) : F) :=
    (depends_on_single_coord.block_to_move ((0 : bool_vec T), (Sum.inl b : ι ⊕ A))).map fun u => of_submodule (u = v)
  refine ⟨_, approx_monotone_increasing (approx_sum_type_extend (approx_product_shift ((product_measure_bound fun c => conditional_evaluation_complexity hf (arg c) (rel c)).mul
    (universal_quantifier_measure_bound fun a => measurable_ternary_op (depends_on_single_coord.block_to_move (0, Sum.inl b)) (depends_on_single_coord.block_to_move (0, Sum.inr a))
      (depends_on_single_coord.block_to_move (0, Sum.inr a))
      fun u w _ => u ≠ v → w = 0)))) (by omega) fun _ => rfl, fun x c hx => ?_⟩
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, hx]
  by_cases hc : c = v
  · subst hc
    simp [of_submodule, h3]
  · simp only [ne_eq, hc, circuit_complexity_encoding.prop_to_field_indicator_false, zero_ne_one, ↓reduceIte, prod_const_one, one_mul,
      not_false_eq_true, true_implies,
      circuit_complexity_encoding.indicator_prod_eq_forall]
    rw [Fintype.sum_eq_single 0 fun u hu => negative_eq_zero fun h => hu (funext fun g => funext (h g))]
    simp
lemma additive_shift_invariant {b : bool_vec T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have key : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [sum_insert hj, add_comm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g j) with e | e <;> simp [e, h, ih]
  simpa [Finset.univ_sum_single] using key univ
lemma approx_add_circuit_complexity_encoding (h : expressible_by_small_shifted_circuit s Θ) (h' : expressible_by_small_shifted_circuit s' tiling_type) : expressible_by_small_shifted_circuit (10 * (s + s') + T + 1) fun x => Θ x + tiling_type x := by
  obtain ⟨P, hP, nonvanishing_product_lambda_action_and_filtration⟩ := approx_indicator (approx_compose (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h
    fun _ => depends_on_single_coord.block_to_move _) (Sum.inr ()) 0
  obtain ⟨Q, hQ, ring_of_integers_equiv_primitive_recursive_computability⟩ := approx_indicator (approx_compose (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h'
    fun _ => depends_on_single_coord.block_to_move _) (Sum.inr ()) 1
  refine approx_monotone_increasing (approx_sum_type_extend (approx_mul_circuit_complexity_encoding_3 (approx_mul_circuit_complexity_encoding_3 hP hQ) (approx_product_shift (universal_quantifier_measure_bound fun i : Fin T =>
    measurable_ternary_op (depends_on_single_coord.block_to_move (0, Sum.inr ())) (depends_on_single_coord.block_to_move (Pi.single i 1, Sum.inr ())) (depends_on_single_coord.block_to_move (0, Sum.inr ()))
      fun u w _ => u = w)))) (by simp <;> omega) fun x => ?_
  have h_b_eval_eq := fun c => nonvanishing_product_lambda_action_and_filtration (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  have h_sum_coefficients := fun c => ring_of_integers_equiv_primitive_recursive_computability (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  rw [← Fintype.sum_of_injective (fun (c : F) (_ : bool_vec T) (_ : Unit) => c)
    (fun c c' e => congrFun (congrFun e 0) ()) _ _ ?_ fun _ => rfl]
  · rw [show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
    simp [h_b_eval_eq, h_sum_coefficients]
  · intro u hu
    simp only [Sum.elim_inr, add_zero, circuit_complexity_encoding.indicator_prod_eq_forall]
    rw [negative_eq_zero, mul_zero]
    intro cubic_diophantine_bound_for_helper_fn
    exact hu ⟨u 0 (), funext fun g => funext fun _ =>
      (additive_shift_invariant (b := fun g => u g ()) (fun g i => (cubic_diophantine_bound_for_helper_fn g i).symm) g).symm⟩

theorem complexity_class_axioms_instance : complexity_class_axioms_circuit_complexity_encoding_3 :=
  ⟨fun h hs => approx_monotone_increasing h hs fun _ => rfl,
    fun h => approx_monotone_increasing (approx_product_shift (reindex_preserves_measure h fun i => ((0 : bool_vec _), i))) le_rfl fun x => by simp,
    approx_mul_circuit_complexity_encoding_3, approx_add_circuit_complexity_encoding, approx_sum_type_extend, approx_compose, approx_reindex_product⟩
lemma expressible_by_small_shifted_circuit.lift' {V V' : Val} (h : V.Le V') {Θ : (bool_vec T → ι → F) → valuation_and_derivative_properties} (H : @expressible_by_small_shifted_circuit V _ _ s Θ) :
    @expressible_by_small_shifted_circuit V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hr using fun c => circuit_element.iterate_shift_by_k h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
(hr c _).symm)⟩
lemma expressible_by_small_shifted_circuit.lift (H : @expressible_by_small_shifted_circuit Val.sub_base_case _ _ s Θ) : expressible_by_small_shifted_circuit s Θ := expressible_by_small_shifted_circuit.lift' (Val.valuation_le_self _) H
end
end entropy_decomposition_determinant.circuit_complexity_encoding
