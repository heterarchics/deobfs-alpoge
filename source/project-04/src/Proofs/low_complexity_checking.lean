module

public import Proofs.growth_bound_cardinality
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
variable [Val]
def support_restriction_prop : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → main_structure_valuation_derivation_bounds_2) (b : (ι → F) → F), depends_on_single_coord b → expressible_by_small_circuit s Φ →
  expressible_by_small_circuit (10 * s) fun x => if b x = 1 then Φ x else 1
def tag_value_consistency_prop : Prop := ∀ (ι J coproduct_type Kv : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → coproduct_type → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, depends_on_single_coord (tag · j k)) → (∀ j k, depends_on_single_coord (val · j k)) →
  expressible_by_small_circuit (1000 * card J * (card coproduct_type + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    ite_one_zero (∀ j j', tag x j = tag x j' → val x j = val x j')
def tagged_sum_checking_prop : Prop := ∀ (ι J coproduct_type Kv : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kv] (σ T : ℕ) (ad : Fin T → ι)
  (tag : (ι → F) → J → coproduct_type → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, depends_on_single_coord (tag · j k)) → (∀ j k, depends_on_single_coord (val · j k)) → ∃ Θ : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2,
  expressible_by_small_shifted_circuit (1000 * card J * (card coproduct_type + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = ite_one_zero (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def action_value_output_checking_prop : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, depends_on_single_coord (act · j)) → (∀ j k, depends_on_single_coord (val · j k)) → (∀ j k, depends_on_single_coord (out · j k)) →
  expressible_by_small_circuit (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    ite_one_zero (∀ i : Fin n, out x i = nth_element (act x · = 1) (val x) i)
def hahn_series_coefficient_bounds : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (bool_vec T → D ⊕ P → F) → main_structure_valuation_derivation_bounds_2),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧ expressible_by_small_shifted_circuit (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (bool_vec T × P → F) → main_structure_valuation_derivation_bounds_2, expressible_by_small_circuit_val (s * 2 ^ T) Φ → ∃ d : bool_vec T → D → F,
      ∀ x : bool_vec T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure complexity_class_axioms_circuit_complexity_encoding_2 : Prop where
  mono : ∀ {T ι s s'} {Θ : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2}, expressible_by_small_shifted_circuit s Θ → s ≤ s' → expressible_by_small_shifted_circuit s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → main_structure_valuation_derivation_bounds_2}, expressible_by_small_circuit s Φ → expressible_by_small_shifted_circuit s fun x : bool_vec T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ tiling_type : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2}, expressible_by_small_shifted_circuit s Θ → expressible_by_small_shifted_circuit s' tiling_type → expressible_by_small_shifted_circuit (s + s') fun x => Θ x * tiling_type x
  add : ∀ {T ι s s'} {Θ tiling_type : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2}, expressible_by_small_shifted_circuit s Θ → expressible_by_small_shifted_circuit s' tiling_type →
    expressible_by_small_shifted_circuit (10 * (s + s') + T + 1) fun x => Θ x + tiling_type x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (bool_vec T → ι ⊕ B → F) → main_structure_valuation_derivation_bounds_2}, expressible_by_small_shifted_circuit s Θ →
    expressible_by_small_shifted_circuit (card B + s) fun x => ∑ b : bool_vec T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2} {f : (κ → F) → ι → F}, expressible_by_small_shifted_circuit s Θ → (∀ i, depends_on_single_coord (f · i)) →
    expressible_by_small_shifted_circuit s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2}, expressible_by_small_shifted_circuit s Θ →
    expressible_by_small_circuit (2 ^ T * s) fun x : bool_vec T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma constant_one_is_low_complexity : expressible_by_small_circuit s fun _ : ι → F => 1 :=
  (expressible_by_small_circuit.finite_product_polynomials (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 0) nofun).mono (by simp) fun _ => by simp

lemma conditional_if_low_complexity (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F) (f : (Fin n → F) → main_structure_valuation_derivation_bounds_2),
    (∀ y, is_sign_type_value (f y)) → (∀ i, depends_on_single_coord (a · i)) → depends_on_single_coord o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ expressible_by_small_circuit s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf _ ho
    exact ⟨1, by simp, measurable_congr_circuit_complexity_encoding (expressible_by_small_circuit.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => (hf 0).pred_ite .one_2) fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    have v : ∀ t, depends_on_single_coord fun x : ι ⊕ F → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
    have k := fun c : F => ih (fun x i => a (fun j => x (.inl j)) i.succ) _
      (fun y => f (Fin.cons c y)) (fun _ => hf _) (fun i => (ha _).multi_poly_index_map Sum.inl) (v c)
    obtain ⟨s0, h0, drop_first_var_aeval⟩ := k 0
    obtain ⟨s1, h1, large_exponent_constant⟩ := k 1
    refine ⟨_, ?_, measurable_congr_circuit_complexity_encoding (measurable_sum_elim ((measurable_forall fun c => measurable_ternary_op ((ha 0).multi_poly_index_map Sum.inl) (ho.multi_poly_index_map Sum.inl) (v c)
      fun p q r => r = if p = c then q else 0).mul (drop_first_var_aeval.mul large_exponent_constant))) fun x => ?_⟩
    · simp; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]
      rw [show f (a x) = f (Fin.cons (a x 0) fun i => a x i.succ) from congrArg f (Fin.cons_self_tail _).symm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (a x 0) with c | c <;> simp [c]
theorem finite_function_low_complexity (ι : Type) [Fintype ι] (Φ : (ι → F) → main_structure_valuation_derivation_bounds_2) (hΦ : ∀ x, is_sign_type_value (Φ x) := by tactic_2) :
    expressible_by_small_circuit (8 * 2 ^ card ι) Φ := by
  obtain ⟨s, h, k⟩ := conditional_if_low_complexity (card ι) (ι := ι ⊕ Unit) (fun x i => x (.inl ((Fintype.equivFin ι).symm i)))
    (fun x => x (.inr ())) (fun y => Φ fun i => y (Fintype.equivFin ι i)) (fun _ => hΦ _) (fun _ => depends_on_single_coord.block_to_move _)
    (depends_on_single_coord.block_to_move _)
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_sum_elim ((measurable_ternary_op (depends_on_single_coord.block_to_move (.inr ())) (depends_on_single_coord.block_to_move (.inr ())) (depends_on_single_coord.block_to_move (.inr ()))
    fun u _ _ => u = 1).mul k)) (by simp; omega)) fun x => ?_
  simpa [funext_iff, Unique.forall_iff] using (sum_ite_eq_right (1 : Unit → F) fun b => if b () = 1 then Φ x else 1).symm
private lemma relation_evaluation_low_complexity (arg : mass_structure → ι) (rel : circuit_element) : expressible_by_small_circuit 1 fun x => rel.ev fun t => x (arg t) :=
  polynomial_characterization_circuit_complexity_encoding.2 ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp, by simp,
    fun x => by simp⟩
private lemma ternary_sign_type_low_complexity {b : (ι → F) → F} (hb : depends_on_single_coord b) (arg : Fin 3 → ι) (rel : (Fin 3 → F) → SignType) :
    expressible_by_small_circuit 8 fun x => if b x = 1 then (rel fun t => x (arg t) : SignType) else 1 := by
  have v : ∀ t, depends_on_single_coord fun x : ι ⊕ F → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
  have w : ∀ t, depends_on_single_coord fun x : ι ⊕ F → F => x (.inl (arg t)) := fun t => depends_on_single_coord.block_to_move _
  have k := fun c => expressible_by_small_circuit.val (v c) (w 1) (w 2) fun y p q => if y = 1 then (rel ![c, p, q] : SignType) else 1
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_sum_elim ((measurable_forall fun c => measurable_ternary_op (w 0) (hb.multi_poly_index_map Sum.inl) (v c)
    fun p q r => r = if p = c then q else 0).mul ((k 0).mul (k 1)))) (by simp)) fun x => ?_
  have e : (fun t => x (arg t)) = ![x (arg 0), x (arg 1), x (arg 2)] := by
    ext t; fin_cases t <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, e]
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (x (arg 0)) with c | c <;> simp [c]
lemma relation_conditional_low_complexity {b : (ι → F) → F} (hb : depends_on_single_coord b) (arg : mass_structure → ι) (rel : circuit_element) :
    expressible_by_small_circuit 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with rel | ⟨t, gate, lit⟩
  · exact ternary_sign_type_low_complexity hb (fun t => arg (.inl t)) rel
  have v : depends_on_single_coord fun x : ι ⊕ Unit → F => x (.inr ()) := depends_on_single_coord.block_to_move _
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_sum_elim ((measurable_ternary_op (hb.multi_poly_index_map Sum.inl) (depends_on_single_coord.block_to_move (.inl (arg (.inl 0)))) v
    fun p q r => r = if p = 1 then gate q else 0).mul
    (relation_evaluation_low_complexity (Sum.elim (fun _ => .inr ()) fun k => .inl (arg (.inr k))) (.inr (t, id, lit))))) (by simp)) fun x => ?_
  have e : ∀ (c : F) (G : F → main_structure_valuation_derivation_bounds_2), ∑ u : Unit → F, ite_one_zero (u () = c) * G (u ()) = G c := fun c G => by
    simpa [funext_iff, Unique.forall_iff] using sum_ite_eq_right (fun _ : Unit => c) fun u => G (u ())
  refine Eq.trans ?_ (e (if b x = 1 then gate (x (arg (.inl 0))) else 0) fun u =>
    if u = 1 then mono (Val.var t) (Val.φ t fun k => lit k (x (arg (.inr k)))) else 1).symm
  by_cases h : b x = 1 <;> simp [h, circuit_element.ev]
theorem main_complexity_theorem_circuit_complexity_encoding_3 : support_restriction_prop := fun ι s Φ b hb h => by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := polynomial_characterization_circuit_complexity_encoding.1 h
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_sum_elim ((measurable_finprod fun c => relation_conditional_low_complexity (hb.multi_poly_index_map Sum.inl) (arg c) (rel c)).mul
    (measurable_forall fun a : A => measurable_ternary_op (hb.multi_poly_index_map Sum.inl) (depends_on_single_coord.block_to_move (.inr a)) (depends_on_single_coord.block_to_move (.inr a))
      fun c p _ => c ≠ 1 → p = 0))) (by omega)) fun x => ?_
  by_cases hx : b x = 1
  · simp [hx, h3]
  · simpa [hx, funext_iff] using (sum_ite_eq_right (K := main_structure_valuation_derivation_bounds_2) (0 : A → F) fun _ => 1).symm

lemma sum_elim_decomposition_circuit_complexity_encoding {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → main_structure_valuation_derivation_bounds_2) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
    fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
    fun a => by congr 1; ext x (l | l) <;> rfl

variable {Θ tiling_type : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2}
lemma complexity_monotone_extension (h : expressible_by_small_shifted_circuit s Θ) (hs : s ≤ s') (e : ∀ x, tiling_type x = Θ x) : expressible_by_small_shifted_circuit s' tiling_type := by
  obtain ⟨A, C, a, c, d, f, g, i, j⟩ := h
  exact ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => (e x).trans (j x)⟩
lemma product_shift_low_complexity {Ψ : (bool_vec T × ι → F) → main_structure_valuation_derivation_bounds_2} (h : expressible_by_small_circuit s Ψ) :
    expressible_by_small_shifted_circuit s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := polynomial_characterization_circuit_complexity_encoding.1 h
  refine ⟨A, C, _, _, fun c t => (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a), rel,
    h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_prod_distrib_finite]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma sum_over_auxiliary_low_complexity {B : Type} [Fintype B] {Θ : (bool_vec T → ι ⊕ B → F) → main_structure_valuation_derivation_bounds_2} (h : expressible_by_small_shifted_circuit s Θ) :
    expressible_by_small_shifted_circuit (card B + s) fun x => ∑ b : bool_vec T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, sum_elim_decomposition_circuit_complexity_encoding]
  congr! with b _ u _ g _ c _ t
  rcases (arg c t).2 with (_ | _) | _ <;> rfl
lemma product_complexity_additive (h : expressible_by_small_shifted_circuit s Θ) (h' : expressible_by_small_shifted_circuit s' tiling_type) : expressible_by_small_shifted_circuit (s + s') fun x => Θ x * tiling_type x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', linearized_difference_wronskian_resultant_transcendence_invariance, large_exponent_constant, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance, Sum.elim
    (fun c t => ((arg c t).1, (arg c t).2.map id .inl)) fun c t => ((arg' c t).1, (arg' c t).2.map id .inr),
    Sum.elim rel linearized_difference_wronskian_resultant_transcendence_invariance, by simp; omega, by simp; omega, fun x => ?_⟩
  simp only [h3, unit_shift_lemma, sum_elim_decomposition_circuit_complexity_encoding, sum_mul_sum, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr]
  congr! with b _ u _ g _ c _ t g _ c _ t
  · cases (arg c t).2 <;> rfl
  · cases (arg' c t).2 <;> rfl
lemma compose_lift_function {f : (κ → F) → ι → F} (h : expressible_by_small_shifted_circuit s Θ) (hf : ∀ i, depends_on_single_coord (f · i)) :
    expressible_by_small_shifted_circuit s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map r id),
    fun c => (rel c).sub_2 fun t => Sum.elim φ (fun _ => id) (arg c t).2, h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [circuit_element.map_evaluation_lemma]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  cases (arg c t).2
  exacts [e _ _, rfl]
lemma lift_product_index (h : expressible_by_small_shifted_circuit s Θ) : expressible_by_small_circuit (2 ^ T * s) fun x : bool_vec T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine polynomial_characterization_circuit_complexity_encoding.2 ⟨bool_vec T × A, bool_vec T × C, inferInstance, inferInstance, fun c t =>
    (arg c.2 t).2.map (c.1 + (arg c.2 t).1, ·) (c.1 + (arg c.2 t).1, ·), fun c => rel c.2,
    by simpa using h1, by simpa using h2, fun x => ?_⟩
  rw [h3, ← (Equiv.curry _ _ F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with u _ g _ c _ t
  cases (arg c t).2 <;> rfl
lemma lift_with_constant_detection (h : expressible_by_small_shifted_circuit s Θ) (b : ι) (v : F) : ∃ tiling_type : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2, expressible_by_small_shifted_circuit (10 * s) tiling_type ∧
    ∀ x c, (∀ g, x g b = c) → tiling_type x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hb : depends_on_single_coord fun x : bool_vec T × (ι ⊕ A) → F => ite_one_zero (x (0, .inl b) = v) :=
    (depends_on_single_coord.block_to_move _).map fun c => ite_one_zero (c = v)
  refine ⟨_, complexity_monotone_extension (sum_over_auxiliary_low_complexity (product_shift_low_complexity ((measurable_finprod fun c => relation_conditional_low_complexity hb (arg c) (rel c)).mul
    (measurable_forall fun a : A => measurable_ternary_op hb (depends_on_single_coord.block_to_move (0, .inr a)) hb fun c p _ => c ≠ 1 → p = 0))))
    (by omega) fun _ => rfl, fun x c hc => ?_⟩
  by_cases hx : c = v
  · simp [hx, h3, hc]
  · simpa [hx, hc, funext_iff, prod_ite_eq_ite_all] using (sum_ite_eq_right (K := main_structure_valuation_derivation_bounds_2) (0 : bool_vec T → A → F) fun _ => 1)
lemma additive_function_constant {b : bool_vec T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with c | c <;> simp [c, h]
  simpa [univ_sum_single] using this univ
lemma lift_additive_circuit_complexity_encoding (h : expressible_by_small_shifted_circuit s Θ) (h' : expressible_by_small_shifted_circuit s' tiling_type) : expressible_by_small_shifted_circuit (10 * (s + s') + T + 1) fun x => Θ x + tiling_type x := by
  obtain ⟨A, a1, a2⟩ := lift_with_constant_detection (compose_lift_function (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h
    fun _ => depends_on_single_coord.block_to_move _) (.inr ()) 0
  obtain ⟨B, box_power, box_scalar_multiple⟩ := lift_with_constant_detection (compose_lift_function (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h'
    fun _ => depends_on_single_coord.block_to_move _) (.inr ()) 1
  refine complexity_monotone_extension (sum_over_auxiliary_low_complexity (product_complexity_additive (product_shift_low_complexity (measurable_forall fun i : Fin T => measurable_ternary_op (depends_on_single_coord.block_to_move (Pi.single i 1, .inr ()))
    (depends_on_single_coord.block_to_move (0, .inr ())) (depends_on_single_coord.block_to_move (0, .inr ())) fun p q _ => p = q)) (product_complexity_additive a1 box_power))) (by simp; omega)
    fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) _ _ => c) (fun a b h => congrFun₂ h 0 ())
    (fun c => (if c = 0 then Θ x else 1) * if c = 1 then tiling_type x else 1) _ (fun u hu => ?_) fun c => ?_]
  · rw [show (univ : Finset F) = {0, 1} from rfl]; simp
  · by_contra kernel_nonzero
    rw [prod_ite_eq_ite_all] at kernel_nonzero
    have := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul kernel_nonzero)
    exact hu ⟨u 0 (), funext₂ fun g _ => (additive_function_constant (b := (u · ())) (by simpa using this) g).symm⟩
  · rw [a2 _ c fun _ => rfl, box_scalar_multiple _ c fun _ => rfl]; simp

theorem main_complexity_class_axioms_result : complexity_class_axioms_circuit_complexity_encoding_2 := ⟨fun h hs => complexity_monotone_extension h hs fun _ => rfl,
  fun h => complexity_monotone_extension (product_shift_low_complexity (measurable_precompose h (0, ·))) le_rfl fun _ => by simp, product_complexity_additive, lift_additive_circuit_complexity_encoding, sum_over_auxiliary_low_complexity, compose_lift_function, lift_product_index⟩
lemma expressible_by_small_shifted_circuit.lift' {V V' : Val} (h : V.Le V') {Θ : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2} (H : @expressible_by_small_shifted_circuit V _ _ s Θ) :
    @expressible_by_small_shifted_circuit V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose linearized_difference_wronskian_resultant_transcendence_invariance r e using fun c => circuit_element.gen_sub_iterate h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), linearized_difference_wronskian_resultant_transcendence_invariance, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ => (e c _).symm
lemma expressible_by_small_shifted_circuit.lift (H : @expressible_by_small_shifted_circuit Val.valuation_trivial _ _ s Θ) : expressible_by_small_shifted_circuit s Θ := expressible_by_small_shifted_circuit.lift' (Val.valuation_le_self _) H
end
end entropy_decomposition_determinant.circuit_complexity_encoding
