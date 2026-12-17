module
public import Proofs.branching_circuit_complexity
public import Proofs.embedding_function_extension

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.sub_base_case

variable {coproduct_type Kv : Type} {η : ℕ}

abbrev pair_of_type (η : ℕ) := bool_vec η × bool_vec η
abbrev subexponential_growth (η : ℕ) := bool_vec η × F × bool_vec η
lemma card_eta_set_eq_two_pow : card (pair_of_type η) = 2 ^ (2 * η) := by
  simp [two_mul, pow_add]
lemma card_eta_pair_set_eq_two_mul_pow : card (subexponential_growth η) = 2 * 2 ^ (2 * η) := by
  simp [two_mul, pow_add]; ring
def build_triple (c : pair_of_type η → Bool ⊕ coproduct_type → F) (m : pair_of_type η → bool_vec η) (i : pair_of_type η) : subexponential_growth η := (i.1, non_pivot_value c i, m i)
def color_weight_function (c : pair_of_type η → Bool ⊕ coproduct_type → F) (m : pair_of_type η → bool_vec η) : subexponential_growth η → Option (Bool × Fin η) → F :=
  cyclic_permutation (group_action_on_matroid c) (build_triple c m) fun i => option_eval_multilinear_valuation_construction (conditional_vector_select i.2 (lead c Prod.fst i))

lemma step_injective {c : pair_of_type η → Bool ⊕ coproduct_type → F} {m : pair_of_type η → bool_vec η} (h : permutation_encoding_structure c Prod.fst m) (i j : pair_of_type η) (a : group_action_on_matroid c i)
    (b : group_action_on_matroid c j) (e : build_triple c m i = build_triple c m j) : i = j := by
  simp only [build_triple, Prod.mk.injEq] at e
  exact h i j a b e.1 e.2.1 e.2.2

lemma polynomial_extension_equivalence {V : Type} [Zero V] {c : pair_of_type η → Bool ⊕ coproduct_type → F} {m : pair_of_type η → bool_vec η} (h : mf_truncation c)
    (hm : ∀ i, group_action_on_matroid c i → m (pair_index_multilinear_valuation_construction c i) = m i) (hn : permutation_encoding_structure c Prod.fst m) (v : pair_of_type η → V) (u : subexponential_growth η → V) :
    ((∀ s, color_weight_function c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : bool_vec η, pair_collision_property (fun n : bool_vec η ⊕ F × bool_vec η =>
          Sum.elim (fun _ => 0) (fun n => color_weight_function c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => color_weight_function c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : bool_vec η, pair_collision_property (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => color_weight_function c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => color_weight_function c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = cyclic_permutation (group_action_on_matroid c) (build_triple c m) v ∧ ∀ i, group_action_on_matroid c i → v i = v (pair_index_multilinear_valuation_construction c i) := by
  have hν : ∀ i j, group_action_on_matroid c i → group_action_on_matroid c j → build_triple c m i = build_triple c m j → i = j := step_injective hn
  have threshold_le_u : ∀ s, color_weight_function c m s none = 1 ↔ ∃ i, group_action_on_matroid c i ∧ build_triple c m i = s := fun s =>
    extend_scalar_apply (ac := group_action_on_matroid c) (ν := build_triple c m) (v := fun i => option_eval_multilinear_valuation_construction (conditional_vector_select i.2 (lead c Prod.fst i))) (r := none)
      (fun _ => rfl) s
  have hat : ∀ i, group_action_on_matroid c i → color_weight_function c m (build_triple c m i) = option_eval_multilinear_valuation_construction (conditional_vector_select i.2 (lead c Prod.fst i)) := fun i a => extend_apply_on_image hν a
  have hB := fiber_product_independence_equiv (c := c) (G := bool_vec η) (X := bool_vec η) (is_norm_on_R2 := bool_vec η) (V := V) h m Prod.fst Prod.fst
    (ta := fun _ _ => (0 : bool_vec η))
    (fb := fun g n => color_weight_function c m (n.2, n.1, g) none) (tb := fun g n t => color_weight_function c m (n.2, n.1, g) (some (true, t)))
    (va := fun _ _ => (0 : V)) (vb := fun g n => u (n.2, n.1, g))
    (fun g n => by
      rw [threshold_le_u]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [build_triple, Prod.ext_iff] at e
        exact ⟨i, a, e.2.2, Prod.ext e.2.1 e.1⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    hm (fun i a => by funext t; show color_weight_function c m (build_triple c m i) _ = _; rw [hat i a]; rfl)
    (fun i j a b h1 h2 h3 => hn i j a b h3 h2 h1)
  have hA := sum_construction_cocore_extend_iff (ac := group_action_on_matroid c) (G := bool_vec η) (A := bool_vec η) (B := F × bool_vec η) (T := bool_vec η) (V := V)
    Prod.fst Prod.snd (fun i => (non_pivot_value c i, m i))
    (fa := fun g n => c (g, n) (.inl true)) (fb := fun g n => color_weight_function c m (g, n) none) (ta := fun _ => id)
    (tb := fun g n t => color_weight_function c m (g, n) (some (false, t))) (va := fun g n => v (g, n)) (vb := fun g n => u (g, n))
    (fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩)
    (fun g n => by
      rw [threshold_le_u]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [build_triple, Prod.ext_iff] at e
        exact ⟨i, a, e.1, Prod.ext e.2.1 e.2.2⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    (fun i a => by funext t; show color_weight_function c m (build_triple c m i) _ = _; rw [hat i a]; rfl)
    (fun i j _ _ h1 h2 => Prod.ext h1 h2)
  rw [extend_characterization hν]
  constructor
  · rintro ⟨h0, hc, hg⟩
    have hC := hA.1 hg
    have hM := hB.1 hc
    refine ⟨⟨fun i a => (hC i a).symm, fun s hs => h0 s fun e => hs ((threshold_le_u s).1 e)⟩, fun i a => ?_⟩
    calc v i = u (build_triple c m i) := hC i a
      _ = u (build_triple c m (pair_index_multilinear_valuation_construction c i)) := hM i a
      _ = v (pair_index_multilinear_valuation_construction c i) := (hC _ (pair_preserves_pivot h a)).symm
  · rintro ⟨⟨hu, h0⟩, hmt⟩
    refine ⟨fun s hs => h0 s fun e => hs ((threshold_le_u s).2 e), hB.2 fun i a => ?_, hA.2 fun i a => (hu i a).symm⟩
    calc u (build_triple c m i) = v i := hu i a
      _ = v (pair_index_multilinear_valuation_construction c i) := hmt i a
      _ = u (build_triple c m (pair_index_multilinear_valuation_construction c i)) := (hu _ (pair_preserves_pivot h a)).symm

variable [Fintype coproduct_type] [Fintype Kv]

lemma exists_column_with_low_degree (hc : column_extraction_existence) (coproduct_type : Type) [Fintype coproduct_type] (η : ℕ) : ∃ col : (pair_of_type η → Bool ⊕ coproduct_type → F) → pair_of_type η → bool_vec η,
    (∀ c, mf_truncation c → (∀ i, group_action_on_matroid c i → col c (pair_index_multilinear_valuation_construction c i) = col c i) ∧ permutation_encoding_structure c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → pair_of_type η → Bool ⊕ coproduct_type → F) (o : (ι → F) → subexponential_growth η → Option (Bool × Fin η) → F),
      (∀ j t, depends_on_single_coord (c · j t)) → (∀ s t, depends_on_single_coord (o · s t)) →
      expressible_by_small_circuit (3 * 10 ^ 14 * 2 ^ (2 * η) * (card coproduct_type + η + 1) ^ 5) fun x => of_submodule (o x = color_weight_function (c x) (col (c x)) ∧ mf_truncation (c x)) := by
  obtain ⟨col, h_flat_inequality, h_hom_props⟩ := column_existence_with_complexity_bound hc (pair_of_type η) coproduct_type (Fin η) (σ := 2 * η) (η := η) card_eta_set_eq_two_pow.le (by omega)
  refine ⟨fun c => col c Prod.fst, fun c boolean_component_weight => ?_, fun ι c o hc ho => ?_⟩
  · exact ⟨(h_hom_props c _ boolean_component_weight).1, (h_hom_props c _ boolean_component_weight).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2⟩
  have : Nonempty ι := by obtain ⟨i, -⟩ := hc (0, 0) (.inl true); exact ⟨i⟩
  have boolean_component_weight : ∀ i, depends_on_single_coord fun y : ι ⊕ Bool × pair_of_type η × Fin η → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  have hk : ∀ a : F, depends_on_single_coord fun _ : ι ⊕ Bool × pair_of_type η × Fin η → F => a :=
    fun a => ⟨.inl (Classical.arbitrary ι), fun _ => a, fun _ => rfl⟩
  have hl : ∀ {f : (ι → F) → F}, depends_on_single_coord f → depends_on_single_coord fun y : ι ⊕ Bool × pair_of_type η × Fin η → F => f fun i => y (.inl i) := by
    rintro f ⟨i, φ, h⟩; exact ⟨.inl i, φ, fun y => h _⟩
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  have h1 := h_flat_inequality (ι ⊕ Bool × pair_of_type η × Fin η) (fun y => c fun i => y (.inl i)) (fun _ j => j.1)
    (fun y j t => y (.inr (false, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => boolean_component_weight _)
  have h2 := lead_predicate_complexity_bound (ι := ι ⊕ Bool × pair_of_type η × Fin η) (c := fun y => c fun i => y (.inl i)) (approximation_step_frobenius_approximation_convergence := fun _ j t => j.1 t)
    (w := fun y j t => y (.inr (true, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => boolean_component_weight _) (M := 3 * 2 ^ (2 * η)) (k := 2 * η + 2)
    (b := 9 * (card coproduct_type + η + 1)) (by rw [card_eta_set_eq_two_pow]; omega) hM (by simp; omega)
  have h3 := oracle_computation_complexity_bound (ι := ι ⊕ Bool × pair_of_type η × Fin η) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y i => (i.1, c (fun i => y (.inl i)) i (.inl false), fun t => y (.inr (false, i, t))))
    (val := fun y i r => conditional_vector_select i.2 (fun t => y (.inr (true, i, t))) r) triple_to_sum_injection (out := fun y => o fun i => y (.inl i))
    (fun i => hl (hc i _))
    (fun i t => encoded_tuple_preserves_complexity (g := fun _ => i.1) (m := fun y t => y (.inr (false, i, t))) (fun _ => hk _) (hl (hc i _))
      (fun _ => boolean_component_weight _) t)
    (fun i r => pairing_preserves_complexity (fun _ => hk _) (fun _ => boolean_component_weight _) r) (fun s t => hl (ho s t)) (M := 3 * 2 ^ (2 * η))
    (k := 2 * η + 2) (b := 9 * (card coproduct_type + η + 1)) (by rw [card_eta_set_eq_two_pow, card_eta_pair_set_eq_two_mul_pow]; omega) hM (by simp; omega)
  have := sum_elimination_measure (conjunction_measure_additive (conjunction_measure_additive h1 h2) h3)
    (fun x q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2))
    (q := fun x => o x = color_weight_function (c x) (col (c x) Prod.fst) ∧ mf_truncation (c x)) fun x b => by
      constructor
      · rintro ⟨⟨e1, e2⟩, eval_rename_sum_inr_eq_aeval_map⟩
        obtain ⟨hw, boolean_component_weight⟩ := lead_predicate_equivalence.1 e2
        obtain rfl : b = fun q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2) := by
          funext q
          obtain ⟨_ | _, j, t⟩ := q
          · exact congrFun (congrFun e1 j) t
          · exact congrFun (congrFun hw j) t
        have hn := (h_hom_props (c x) _ boolean_component_weight).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨rfl, (oracle_equivalence_characterization encoding_function_injective fun i j a b e => step_injective hn i j a b e).1 eval_rename_sum_inr_eq_aeval_map, boolean_component_weight⟩
      · rintro ⟨rfl, e, boolean_component_weight⟩
        have hn := (h_hom_props (c x) _ boolean_component_weight).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨⟨rfl, lead_predicate_equivalence.2 ⟨rfl, boolean_component_weight⟩⟩, (oracle_equivalence_characterization encoding_function_injective fun i j a b e => step_injective hn i j a b e).2 e⟩
  refine degree_monotone_circuit_complexity_encoding this ?_
  rw [Fintype.card_prod, Fintype.card_prod, card_eta_set_eq_two_pow, Fintype.card_bool, Fintype.card_fin]
  generalize 2 ^ (2 * η) = N
  generalize card coproduct_type = a
  have e1 : (a + η + 2 * η + 1) ^ 5 ≤ 243 * (a + η + 1) ^ 5 := by
    calc _ ≤ (3 * (a + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have e2 : (a + η + 1) ^ 3 ≤ (a + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have eval_rename_sum_inr_eq_aeval_map : η ≤ (a + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  nlinarith [Nat.mul_le_mul_left N e1, Nat.mul_le_mul_left N e2, Nat.mul_le_mul_left N eval_rename_sum_inr_eq_aeval_map]

abbrev augmented_domain (η : ℕ) (Kv : Type) := subexponential_growth η × (Option (Bool × Fin η) ⊕ Kv)

def conditional_split (x : pair_of_type η × ((Bool ⊕ coproduct_type) ⊕ Kv) ⊕ augmented_domain η Kv → F) (p : Bool × bool_vec η) :
    (bool_vec η ⊕ F × bool_vec η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (branching_selector (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (branching_selector (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma is_polynomial_multilinear_valuation_construction (p n) : depends_on_single_coord fun x : pair_of_type η × ((Bool ⊕ coproduct_type) ⊕ Kv) ⊕ augmented_domain η Kv → F => conditional_split x p n := by
  have boolean_component_weight : ∀ i, depends_on_single_coord fun x : pair_of_type η × ((Bool ⊕ coproduct_type) ⊕ Kv) ⊕ augmented_domain η Kv → F => x i := fun i => ⟨i, id, fun _ => rfl⟩
  have hc : ∀ a : F, depends_on_single_coord fun _ : pair_of_type η × ((Bool ⊕ coproduct_type) ⊕ Kv) ⊕ augmented_domain η Kv → F => a :=
    fun a => ⟨.inl ((0, 0), .inl (.inl true)), fun _ => a, fun _ => rfl⟩
  obtain ⟨_ | _, μ⟩ := p <;> refine multilinear_composition_preserves_complexity ?_ ?_ ?_ ?_ n <;> rintro (_ | _) <;> (try intro) <;>
    first | exact hc _ | exact boolean_component_weight _

lemma identity_preserves_degree (hc : column_extraction_existence) (coproduct_type Kv : Type) [Fintype coproduct_type] [Fintype Kv] (η : ℕ) :
    ∃ L : (pair_of_type η × ((Bool ⊕ coproduct_type) ⊕ Kv) ⊕ augmented_domain η Kv → F) → valuation_and_derivative_properties,
      expressible_by_small_circuit (3 * 10 ^ 14 * 2 ^ (2 * η) * (card coproduct_type + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, is_sign_type_value (L x)) ∧
      ∀ x, well_typed_assignment x = ∑ a, L (Sum.elim x a) * ∏ p, well_typed_assignment (conditional_split (Sum.elim x a) p) := by
  obtain ⟨col, h_hom_props, h_flat_inequality⟩ := exists_column_with_low_degree hc coproduct_type η
  have boolean_component_weight : ∀ i, depends_on_single_coord fun y : pair_of_type η × ((Bool ⊕ coproduct_type) ⊕ Kv) ⊕ augmented_domain η Kv → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  refine ⟨fun y => of_submodule ((fun s o => y (.inr (s, .inl o))) = color_weight_function (fun j k => y (.inl (j, .inl k)))
      (col fun j k => y (.inl (j, .inl k))) ∧ mf_truncation fun j k => y (.inl (j, .inl k))) *
    of_submodule (∀ q : subexponential_growth η × Kv, y (.inr (q.1, .inl none)) ≠ 1 → y (.inr (q.1, .inr q.2)) = 0), ?_,
    fun _ => (is_sign_type_value.of_submodule _).mul (is_sign_type_value.of_submodule _), fun x => ?_⟩
  ·
    refine expressible_by_small_circuit.mono (expressible_by_small_circuit.mul (h_flat_inequality _ (fun y j k => y (.inl (j, .inl k))) (fun y s o => y (.inr (s, .inl o)))
      (fun _ _ => boolean_component_weight _) (fun _ _ => boolean_component_weight _)) (universal_quantifier_measure_bound fun q : subexponential_growth η × Kv => measurable_ternary_op (boolean_component_weight (.inr (q.1, .inl none)))
        (boolean_component_weight (.inr (q.1, .inr q.2))) (boolean_component_weight (.inr (q.1, .inl none))) fun a b _ => a ≠ 1 → b = 0)) ?_ fun _ => rfl
    rw [Fintype.card_prod, card_eta_pair_set_eq_two_mul_pow]
    ring_nf
    rfl
  set c : pair_of_type η → Bool ⊕ coproduct_type → F := fun j k => x (j, .inl k)
  set v : pair_of_type η → Kv → F := fun i k => x (i, .inr k)
  rw [cocore_extend_decomposition]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, conditional_split, Bool.cond_true, Bool.cond_false, commuting_identity, indicator_prod_eq_forall,
    prop_to_field_indicator_mul, Sum.elim_inl, Sum.elim_inr]
  refine (h_sum_indicator_eq.indicator_delta_left (fun q => Sum.elim (color_weight_function c (col c) q.1) (cyclic_permutation (group_action_on_matroid c) (build_triple c (col c)) v q.1) q.2)
    fun a => ?_).symm
  constructor
  · rintro ⟨⟨⟨hca, h_val_lt_one_6⟩, h0⟩, hP⟩
    have h_bound_67 : ∀ s o, a (s, .inl o) = color_weight_function c (col c) s o := fun s o => congrFun (congrFun hca s) o
    obtain ⟨hm, hn⟩ := h_hom_props c h_val_lt_one_6
    simp only [h_bound_67] at hP h0
    obtain ⟨hu, hmt⟩ := (polynomial_extension_equivalence h_val_lt_one_6 hm hn v fun s k => a (s, .inr k)).1
      ⟨fun s hs => funext fun k => h0 (s, k) hs, hP.1, hP.2⟩
    refine ⟨funext fun q => ?_, h_val_lt_one_6, hmt⟩
    obtain ⟨s, o | k⟩ := q
    · exact h_bound_67 s o
    · exact congrFun (congrFun hu s) k
  · rintro ⟨rfl, h_val_lt_one_6, hmt⟩
    obtain ⟨hm, hn⟩ := h_hom_props c h_val_lt_one_6
    obtain ⟨h0, hP⟩ := (polynomial_extension_equivalence h_val_lt_one_6 hm hn v (cyclic_permutation (group_action_on_matroid c) (build_triple c (col c)) v)).2 ⟨rfl, hmt⟩
    exact ⟨⟨⟨rfl, h_val_lt_one_6⟩, fun q hq => congrFun (h0 q.1 hq) q.2⟩, hP⟩

theorem main_complexity_bound_multilinear_valuation_construction_3 (hc : column_extraction_existence) (T η : ℕ) (Q J coproduct_type Kv : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv]
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ (2 * η)) :
    decomposition_property_circuit_complexity_encoding_4 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card coproduct_type + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card coproduct_type + η + 1)) (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
      (product_with_bool_split (Q := Q × Bool × bool_vec η) (J := Fin 3 × bool_vec η) (coproduct_type := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  ·
    let r : (Q × J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) → (Q × Bool × bool_vec η) × (Fin 3 × bool_vec η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
      fun _ k => isEmptyElim k.1.1
    have e : product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv) = fun x =>
        product_with_bool_split (T := T) (Q := Q × Bool × bool_vec η) (J := Fin 3 × bool_vec η) (coproduct_type := Fin η) (Kv := Kv) fun h => r (x h) := by
      funext x; simp [product_with_bool_split]
    rw [e]
    exact (decomposition_property_circuit_complexity_encoding_4.comp r fun k => isEmptyElim k.1.1).mono (Nat.zero_le _) le_rfl (Nat.zero_le _)
  obtain ⟨L, hL, hsg, h_measure_bound_4⟩ := identity_preserves_degree hc coproduct_type Kv η
  have h1 := rank_monotone_in_index_size (T := T) (Q := Q) (Kv := Kv) (J := J) (J' := pair_of_type η) (coproduct_type := coproduct_type) (h_index_type := coproduct_type) (left_kernel_of_one_minus_eps.trans card_eta_set_eq_two_pow.ge)
    le_rfl
  have h2 := multilinear_rank_product_bound (T := T) (Q := Q) (f := well_typed_assignment (J := pair_of_type η) (coproduct_type := coproduct_type) (Kv := Kv)) (g := well_typed_assignment) (r := conditional_split) hL hsg
    (fun p n => is_polynomial_multilinear_valuation_construction p n) h_measure_bound_4
  have h3 := rank_monotone_in_index_size (T := T) (Q := Q × Bool × bool_vec η) (Kv := Kv) (J := bool_vec η ⊕ F × bool_vec η) (J' := Fin 3 × bool_vec η)
    (coproduct_type := Fin η) (h_index_type := Fin η) (by simp; omega) le_rfl
  refine ((h1.trans h2).trans h3).mono ?_ le_rfl ?_
  all_goals
    have h_card_eq_6 : card (augmented_domain η Kv) = 2 * 2 ^ (2 * η) * (2 * η + 1 + card Kv) := by
      rw [Fintype.card_prod, card_eta_pair_set_eq_two_mul_pow]; simp
    have hP : 1 ≤ card Q * 2 ^ (2 * η) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [h_card_eq_6] at *
    generalize 2 ^ (2 * η) = N at *
    generalize card Q = q at *
  · have hK : 1 ≤ (card coproduct_type + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul hP hK]
  · nlinarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
