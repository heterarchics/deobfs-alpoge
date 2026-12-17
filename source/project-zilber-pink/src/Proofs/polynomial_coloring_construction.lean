module
public import Proofs.branching_circuit_complexity
public import Proofs.embedding_function_extension

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.close_to_complement
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

variable {hensel_lift_structure Kv : Type} {η : ℕ}

abbrev integral_matrix (η : ℕ) := bool_vec η × bool_vec η
abbrev bounded_by_s_class (η : ℕ) := bool_vec η × F × bool_vec η
lemma card_eta_set_eq_two_pow : card (integral_matrix η) = 2 ^ (2 * η) := by
  simp [two_mul, pow_add]
lemma card_eta_pair_set_eq_two_mul_pow : card (bounded_by_s_class η) = 2 * 2 ^ (2 * η) := by
  simp [two_mul, pow_add]; ring
def build_triple (c : integral_matrix η → Bool ⊕ hensel_lift_structure → F) (m : integral_matrix η → bool_vec η) (i : integral_matrix η) : bounded_by_s_class η := (i.1, non_pivot_value c i, m i)
def color_weight_function (c : integral_matrix η → Bool ⊕ hensel_lift_structure → F) (m : integral_matrix η → bool_vec η) : bounded_by_s_class η → Option (Bool × Fin η) → F :=
  map_submodule_by_linear (group_action_on_matroid c) (build_triple c m) fun i => option_eval_multilinear_valuation_construction (conditional_vector_select i.2 (lead c Prod.fst i))

lemma step_injective {c : integral_matrix η → Bool ⊕ hensel_lift_structure → F} {m : integral_matrix η → bool_vec η} (h : permutation_encoding_structure c Prod.fst m) (i j : integral_matrix η) (a : group_action_on_matroid c i)
    (b : group_action_on_matroid c j) (e : build_triple c m i = build_triple c m j) : i = j := by
  simp only [build_triple, Prod.mk.injEq] at e
  exact h i j a b e.1 e.2.1 e.2.2

lemma galois_module_characterization_teichmuller_lift_congruence {V : Type} [Zero V] {c : integral_matrix η → Bool ⊕ hensel_lift_structure → F} {m : integral_matrix η → bool_vec η} (h : mf_truncation c)
    (hm : ∀ i, group_action_on_matroid c i → m (minimal_sub_object c i) = m i) (hn : permutation_encoding_structure c Prod.fst m) (v : integral_matrix η → V) (u : bounded_by_s_class η → V) :
    ((∀ s, color_weight_function c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : bool_vec η, pair_collision_property (fun n : bool_vec η ⊕ F × bool_vec η =>
          Sum.elim (fun _ => 0) (fun n => color_weight_function c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => color_weight_function c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : bool_vec η, pair_collision_property (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => color_weight_function c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => color_weight_function c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = map_submodule_by_linear (group_action_on_matroid c) (build_triple c m) v ∧ ∀ i, group_action_on_matroid c i → v i = v (minimal_sub_object c i) := by
  have hν : ∀ i j, group_action_on_matroid c i → group_action_on_matroid c j → build_triple c m i = build_triple c m j → i = j := step_injective hn
  have threshold_le_u : ∀ s, color_weight_function c m s none = 1 ↔ ∃ i, group_action_on_matroid c i ∧ build_triple c m i = s := fun s =>
    extend_scalar_apply (ac := group_action_on_matroid c) (ν := build_triple c m) (v := fun i => option_eval_multilinear_valuation_construction (conditional_vector_select i.2 (lead c Prod.fst i))) (r := none)
      (fun _ => rfl) s
  have hat : ∀ i, group_action_on_matroid c i → color_weight_function c m (build_triple c m i) = option_eval_multilinear_valuation_construction (conditional_vector_select i.2 (lead c Prod.fst i)) := fun i a => extend_apply_on_image hν a
  have hB := fiber_product_independence_equiv (c := c) (G := bool_vec η) (X := bool_vec η) (seminorm_structure := bool_vec η) (V := V) h m Prod.fst Prod.fst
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
      _ = u (build_triple c m (minimal_sub_object c i)) := hM i a
      _ = v (minimal_sub_object c i) := (hC _ (pair_preserves_pivot h a)).symm
  · rintro ⟨⟨hu, h0⟩, hmt⟩
    refine ⟨fun s hs => h0 s fun e => hs ((threshold_le_u s).2 e), hB.2 fun i a => ?_, hA.2 fun i a => (hu i a).symm⟩
    calc u (build_triple c m i) = v i := hu i a
      _ = v (minimal_sub_object c i) := hmt i a
      _ = u (build_triple c m (minimal_sub_object c i)) := (hu _ (pair_preserves_pivot h a)).symm

variable [Fintype hensel_lift_structure] [Fintype Kv]

lemma exists_column_with_low_degree (hc : column_extraction_existence) (hensel_lift_structure : Type) [Fintype hensel_lift_structure] (η : ℕ) : ∃ col : (integral_matrix η → Bool ⊕ hensel_lift_structure → F) → integral_matrix η → bool_vec η,
    (∀ c, mf_truncation c → (∀ i, group_action_on_matroid c i → col c (minimal_sub_object c i) = col c i) ∧ permutation_encoding_structure c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → integral_matrix η → Bool ⊕ hensel_lift_structure → F) (o : (ι → F) → bounded_by_s_class η → Option (Bool × Fin η) → F),
      (∀ j t, depends_on_single_coord (c · j t)) → (∀ s t, depends_on_single_coord (o · s t)) →
      expressible_by_small_circuit (3 * 10 ^ 14 * 2 ^ (2 * η) * (card hensel_lift_structure + η + 1) ^ 5) fun x => lift_equiv (o x = color_weight_function (c x) (col (c x)) ∧ mf_truncation (c x)) := by
  obtain ⟨col, h_flat_inequality, h_hom_props⟩ := column_existence_with_complexity_bound hc (integral_matrix η) hensel_lift_structure (Fin η) (σ := 2 * η) (η := η) card_eta_set_eq_two_pow.le (by omega)
  refine ⟨fun c => col c Prod.fst, fun c boolean_component_weight => ?_, fun ι c o hc ho => ?_⟩
  · exact ⟨(h_hom_props c _ boolean_component_weight).1, (h_hom_props c _ boolean_component_weight).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2⟩
  have : Nonempty ι := by obtain ⟨i, -⟩ := hc (0, 0) (.inl true); exact ⟨i⟩
  have boolean_component_weight : ∀ i, depends_on_single_coord fun y : ι ⊕ Bool × integral_matrix η × Fin η → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  have hk : ∀ a : F, depends_on_single_coord fun _ : ι ⊕ Bool × integral_matrix η × Fin η → F => a :=
    fun a => ⟨.inl (Classical.arbitrary ι), fun _ => a, fun _ => rfl⟩
  have hl : ∀ {f : (ι → F) → F}, depends_on_single_coord f → depends_on_single_coord fun y : ι ⊕ Bool × integral_matrix η × Fin η → F => f fun i => y (.inl i) := by
    rintro f ⟨i, φ, h⟩; exact ⟨.inl i, φ, fun y => h _⟩
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  have h1 := h_flat_inequality (ι ⊕ Bool × integral_matrix η × Fin η) (fun y => c fun i => y (.inl i)) (fun _ j => j.1)
    (fun y j t => y (.inr (false, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => boolean_component_weight _)
  have h2 := lead_predicate_complexity_bound (ι := ι ⊕ Bool × integral_matrix η × Fin η) (c := fun y => c fun i => y (.inl i)) (scaled_ker_projection := fun _ j t => j.1 t)
    (w := fun y j t => y (.inr (true, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => boolean_component_weight _) (M := 3 * 2 ^ (2 * η)) (k := 2 * η + 2)
    (b := 9 * (card hensel_lift_structure + η + 1)) (by rw [card_eta_set_eq_two_pow]; omega) hM (by simp; omega)
  have h3 := oracle_computation_complexity_bound (ι := ι ⊕ Bool × integral_matrix η × Fin η) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y i => (i.1, c (fun i => y (.inl i)) i (.inl false), fun t => y (.inr (false, i, t))))
    (val := fun y i r => conditional_vector_select i.2 (fun t => y (.inr (true, i, t))) r) triple_to_sum_injection (out := fun y => o fun i => y (.inl i))
    (fun i => hl (hc i _))
    (fun i t => encoded_tuple_preserves_complexity (g := fun _ => i.1) (m := fun y t => y (.inr (false, i, t))) (fun _ => hk _) (hl (hc i _))
      (fun _ => boolean_component_weight _) t)
    (fun i r => pairing_preserves_complexity (fun _ => hk _) (fun _ => boolean_component_weight _) r) (fun s t => hl (ho s t)) (M := 3 * 2 ^ (2 * η))
    (k := 2 * η + 2) (b := 9 * (card hensel_lift_structure + η + 1)) (by rw [card_eta_set_eq_two_pow, card_eta_pair_set_eq_two_mul_pow]; omega) hM (by simp; omega)
  have := sum_elimination_measure (conjunction_measure_additive (conjunction_measure_additive h1 h2) h3)
    (fun x q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2))
    (q := fun x => o x = color_weight_function (c x) (col (c x) Prod.fst) ∧ mf_truncation (c x)) fun x b => by
      constructor
      · rintro ⟨⟨e1, e2⟩, g_inverse_lipschitz⟩
        obtain ⟨hw, boolean_component_weight⟩ := lead_predicate_equivalence.1 e2
        obtain rfl : b = fun q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2) := by
          funext q
          obtain ⟨_ | _, j, t⟩ := q
          · exact congrFun (congrFun e1 j) t
          · exact congrFun (congrFun hw j) t
        have hn := (h_hom_props (c x) _ boolean_component_weight).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨rfl, (oracle_equivalence_characterization encoding_function_injective fun i j a b e => step_injective hn i j a b e).1 g_inverse_lipschitz, boolean_component_weight⟩
      · rintro ⟨rfl, e, boolean_component_weight⟩
        have hn := (h_hom_props (c x) _ boolean_component_weight).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨⟨rfl, lead_predicate_equivalence.2 ⟨rfl, boolean_component_weight⟩⟩, (oracle_equivalence_characterization encoding_function_injective fun i j a b e => step_injective hn i j a b e).2 e⟩
  refine degree_monotone_circuit_complexity_encoding this ?_
  rw [Fintype.card_prod, Fintype.card_prod, card_eta_set_eq_two_pow, Fintype.card_bool, Fintype.card_fin]
  generalize 2 ^ (2 * η) = N
  generalize card hensel_lift_structure = a
  have e1 : (a + η + 2 * η + 1) ^ 5 ≤ 243 * (a + η + 1) ^ 5 := by
    calc _ ≤ (3 * (a + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have e2 : (a + η + 1) ^ 3 ≤ (a + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have g_inverse_lipschitz : η ≤ (a + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  nlinarith [Nat.mul_le_mul_left N e1, Nat.mul_le_mul_left N e2, Nat.mul_le_mul_left N g_inverse_lipschitz]

abbrev full_hypotheses_bundle_automorphic_transfer_framework (η : ℕ) (Kv : Type) := bounded_by_s_class η × (Option (Bool × Fin η) ⊕ Kv)

def conditional_split (x : integral_matrix η × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) ⊕ full_hypotheses_bundle_automorphic_transfer_framework η Kv → F) (p : Bool × bool_vec η) :
    (bool_vec η ⊕ F × bool_vec η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (branching_selector (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (branching_selector (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma is_polynomial_multilinear_valuation_construction (p n) : depends_on_single_coord fun x : integral_matrix η × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) ⊕ full_hypotheses_bundle_automorphic_transfer_framework η Kv → F => conditional_split x p n := by
  have boolean_component_weight : ∀ i, depends_on_single_coord fun x : integral_matrix η × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) ⊕ full_hypotheses_bundle_automorphic_transfer_framework η Kv → F => x i := fun i => ⟨i, id, fun _ => rfl⟩
  have hc : ∀ a : F, depends_on_single_coord fun _ : integral_matrix η × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) ⊕ full_hypotheses_bundle_automorphic_transfer_framework η Kv → F => a :=
    fun a => ⟨.inl ((0, 0), .inl (.inl true)), fun _ => a, fun _ => rfl⟩
  obtain ⟨_ | _, μ⟩ := p <;> refine multilinear_composition_preserves_complexity ?_ ?_ ?_ ?_ n <;> rintro (_ | _) <;> (try intro) <;>
    first | exact hc _ | exact boolean_component_weight _

lemma is_rational_identity (hc : column_extraction_existence) (hensel_lift_structure Kv : Type) [Fintype hensel_lift_structure] [Fintype Kv] (η : ℕ) :
    ∃ L : (integral_matrix η × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) ⊕ full_hypotheses_bundle_automorphic_transfer_framework η Kv → F) → p_adic_condition,
      expressible_by_small_circuit (3 * 10 ^ 14 * 2 ^ (2 * η) * (card hensel_lift_structure + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, is_sign_type_value (L x)) ∧
      ∀ x, e7_structure x = ∑ a, L (Sum.elim x a) * ∏ p, e7_structure (conditional_split (Sum.elim x a) p) := by
  obtain ⟨col, h_hom_props, h_flat_inequality⟩ := exists_column_with_low_degree hc hensel_lift_structure η
  have boolean_component_weight : ∀ i, depends_on_single_coord fun y : integral_matrix η × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) ⊕ full_hypotheses_bundle_automorphic_transfer_framework η Kv → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  refine ⟨fun y => lift_equiv ((fun s o => y (.inr (s, .inl o))) = color_weight_function (fun j k => y (.inl (j, .inl k)))
      (col fun j k => y (.inl (j, .inl k))) ∧ mf_truncation fun j k => y (.inl (j, .inl k))) *
    lift_equiv (∀ q : bounded_by_s_class η × Kv, y (.inr (q.1, .inl none)) ≠ 1 → y (.inr (q.1, .inr q.2)) = 0), ?_,
    fun _ => (is_sign_type_value.lift_equiv _).mul (is_sign_type_value.lift_equiv _), fun x => ?_⟩
  ·
    refine expressible_by_small_circuit.mono (expressible_by_small_circuit.mul (h_flat_inequality _ (fun y j k => y (.inl (j, .inl k))) (fun y s o => y (.inr (s, .inl o)))
      (fun _ _ => boolean_component_weight _) (fun _ _ => boolean_component_weight _)) (universal_quantifier_measure_bound fun q : bounded_by_s_class η × Kv => measurable_ternary_op (boolean_component_weight (.inr (q.1, .inl none)))
        (boolean_component_weight (.inr (q.1, .inr q.2))) (boolean_component_weight (.inr (q.1, .inl none))) fun a b _ => a ≠ 1 → b = 0)) ?_ fun _ => rfl
    rw [Fintype.card_prod, card_eta_pair_set_eq_two_mul_pow]
    ring_nf
    rfl
  set c : integral_matrix η → Bool ⊕ hensel_lift_structure → F := fun j k => x (j, .inl k)
  set v : integral_matrix η → Kv → F := fun i k => x (i, .inr k)
  rw [cocore_extend_decomposition]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, conditional_split, Bool.cond_true, Bool.cond_false, commuting_identity, indicator_prod_eq_forall,
    prop_to_field_indicator_mul, Sum.elim_inl, Sum.elim_inr]
  refine (h_sum_indicator_eq.indicator_delta_left (fun q => Sum.elim (color_weight_function c (col c) q.1) (map_submodule_by_linear (group_action_on_matroid c) (build_triple c (col c)) v q.1) q.2)
    fun a => ?_).symm
  constructor
  · rintro ⟨⟨⟨hca, h_val_lt_one_6⟩, h0⟩, hP⟩
    have h_bound_63 : ∀ s o, a (s, .inl o) = color_weight_function c (col c) s o := fun s o => congrFun (congrFun hca s) o
    obtain ⟨hm, hn⟩ := h_hom_props c h_val_lt_one_6
    simp only [h_bound_63] at hP h0
    obtain ⟨hu, hmt⟩ := (galois_module_characterization_teichmuller_lift_congruence h_val_lt_one_6 hm hn v fun s k => a (s, .inr k)).1
      ⟨fun s hs => funext fun k => h0 (s, k) hs, hP.1, hP.2⟩
    refine ⟨funext fun q => ?_, h_val_lt_one_6, hmt⟩
    obtain ⟨s, o | k⟩ := q
    · exact h_bound_63 s o
    · exact congrFun (congrFun hu s) k
  · rintro ⟨rfl, h_val_lt_one_6, hmt⟩
    obtain ⟨hm, hn⟩ := h_hom_props c h_val_lt_one_6
    obtain ⟨h0, hP⟩ := (galois_module_characterization_teichmuller_lift_congruence h_val_lt_one_6 hm hn v (map_submodule_by_linear (group_action_on_matroid c) (build_triple c (col c)) v)).2 ⟨rfl, hmt⟩
    exact ⟨⟨⟨rfl, h_val_lt_one_6⟩, fun q hq => congrFun (h0 q.1 hq) q.2⟩, hP⟩

theorem main_complexity_bound_multilinear_valuation_construction_3 (hc : column_extraction_existence) (T η : ℕ) (Q J hensel_lift_structure Kv : Type) [Fintype Q] [Fintype J] [Fintype hensel_lift_structure] [Fintype Kv]
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ (2 * η)) :
    decomposition_property_circuit_complexity_encoding_4 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card hensel_lift_structure + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card hensel_lift_structure + η + 1)) (product_with_bool_split (T := T) (Q := Q) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv))
      (product_with_bool_split (Q := Q × Bool × bool_vec η) (J := Fin 3 × bool_vec η) (hensel_lift_structure := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  ·
    let r : (Q × J × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) → F) → (Q × Bool × bool_vec η) × (Fin 3 × bool_vec η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
      fun _ k => isEmptyElim k.1.1
    have e : product_with_bool_split (T := T) (Q := Q) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv) = fun x =>
        product_with_bool_split (T := T) (Q := Q × Bool × bool_vec η) (J := Fin 3 × bool_vec η) (hensel_lift_structure := Fin η) (Kv := Kv) fun h => r (x h) := by
      funext x; simp [product_with_bool_split]
    rw [e]
    exact (decomposition_property_circuit_complexity_encoding_4.comp r fun k => isEmptyElim k.1.1).mono (Nat.zero_le _) le_rfl (Nat.zero_le _)
  obtain ⟨L, hL, hsg, h_measure_bound_4⟩ := is_rational_identity hc hensel_lift_structure Kv η
  have h1 := rank_monotone_in_index_size (T := T) (Q := Q) (Kv := Kv) (J := J) (J' := integral_matrix η) (hensel_lift_structure := hensel_lift_structure) (h_index_type_2 := hensel_lift_structure) (left_kernel_of_one_minus_eps.trans card_eta_set_eq_two_pow.ge)
    le_rfl
  have h2 := multilinear_rank_product_bound (T := T) (Q := Q) (f := e7_structure (J := integral_matrix η) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv)) (g := e7_structure) (r := conditional_split) hL hsg
    (fun p n => is_polynomial_multilinear_valuation_construction p n) h_measure_bound_4
  have h3 := rank_monotone_in_index_size (T := T) (Q := Q × Bool × bool_vec η) (Kv := Kv) (J := bool_vec η ⊕ F × bool_vec η) (J' := Fin 3 × bool_vec η)
    (hensel_lift_structure := Fin η) (h_index_type_2 := Fin η) (by simp; omega) le_rfl
  refine ((h1.trans h2).trans h3).mono ?_ le_rfl ?_
  all_goals
    have h_card_eq_4 : card (full_hypotheses_bundle_automorphic_transfer_framework η Kv) = 2 * 2 ^ (2 * η) * (2 * η + 1 + card Kv) := by
      rw [Fintype.card_prod, card_eta_pair_set_eq_two_mul_pow]; simp
    have hP : 1 ≤ card Q * 2 ^ (2 * η) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [h_card_eq_4] at *
    generalize 2 ^ (2 * η) = N at *
    generalize card Q = q at *
  · have hK : 1 ≤ (card hensel_lift_structure + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul hP hK]
  · nlinarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding.close_to_complement
