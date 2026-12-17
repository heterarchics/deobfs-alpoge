module

public import Proofs.branching_selector_complexity
public import Proofs.multilinear_embedding_extend

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.multilinear_valuation_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {coproduct_type Kv : Type} {η : ℕ}

abbrev pair_of_type (η : ℕ) := bool_vec η × bool_vec η
abbrev subexponential_growth (η : ℕ) := bool_vec η × F × bool_vec η
lemma pair_domain_card : card (pair_of_type η) = 2 ^ (2 * η) := by simp [two_mul, pow_add]
lemma extended_domain_card : card (subexponential_growth η) = 2 * 2 ^ (2 * η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, two_mul η, pow_add]
  ring
def build_triple (c : pair_of_type η → Bool ⊕ coproduct_type → F) (m : pair_of_type η → bool_vec η) (i : pair_of_type η) : subexponential_growth η := (i.1, non_pivot_value c i, m i)
def color_weight_function (c : pair_of_type η → Bool ⊕ coproduct_type → F) (m : pair_of_type η → bool_vec η) : subexponential_growth η → Option (Bool × Fin η) → F :=
  map_4 (group_action_on_matroid c) (build_triple c m) fun i => option_eval_multilinear_valuation_construction (conditional_vector_select i.2 (lead c Prod.fst i))

lemma triple_injective {c : pair_of_type η → Bool ⊕ coproduct_type → F} {m : pair_of_type η → bool_vec η} (h : auxiliary_structure_hensel_lift_main_2 c Prod.fst m) (i j : pair_of_type η) (a : group_action_on_matroid c i)
    (b : group_action_on_matroid c j) (e : build_triple c m i = build_triple c m j) : i = j :=
  h i j a b (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

lemma mem_diff_equiv {V : Type} [Zero V] {c : pair_of_type η → Bool ⊕ coproduct_type → F} {m : pair_of_type η → bool_vec η} (h : mf_truncation c)
    (hm : ∀ i, group_action_on_matroid c i → m (submodule_from_submodule c i) = m i) (hn : auxiliary_structure_hensel_lift_main_2 c Prod.fst m) (v : pair_of_type η → V) (u : subexponential_growth η → V) :
    ((∀ s, color_weight_function c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : bool_vec η, pair_collision_property (fun n : bool_vec η ⊕ F × bool_vec η =>
          Sum.elim (fun _ => 0) (fun n => color_weight_function c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => color_weight_function c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : bool_vec η, pair_collision_property (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => color_weight_function c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => color_weight_function c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = map_4 (group_action_on_matroid c) (build_triple c m) v ∧ ∀ i, group_action_on_matroid c i → v i = v (submodule_from_submodule c i) := by
  have fl : ∀ s, color_weight_function c m s none = 1 ↔ ∃ i, group_action_on_matroid c i ∧ build_triple c m i = s := extend_const_one_eq_one_iff (r := none) fun _ => rfl
  have mk_valuation_data_entropy_decomposition_determinant : ∀ i, group_action_on_matroid c i → color_weight_function c m (build_triple c m i) = option_eval_multilinear_valuation_construction (conditional_vector_select i.2 (lead c Prod.fst i)) := fun i a =>
    extend_apply_at_image (triple_injective hn) a
  rw [group_action_sum_equivalence h m Prod.fst Prod.fst, sum_type_fiberwise_condition_equiv (ac := group_action_on_matroid c) Prod.fst Prod.snd fun i => (non_pivot_value c i, m i),
    extend_iff_characterization (triple_injective hn)]
  · simp only [ne_eq, fl]
    constructor
    · rintro ⟨z, e1, e2⟩
      exact ⟨⟨fun i a => (e2 i a).symm, z⟩, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (pair_preserves_pivot h a)).symm)⟩
    · rintro ⟨⟨e2, z⟩, e1⟩
      exact ⟨z, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (pair_preserves_pivot h a)).symm), fun i a => (e2 i a).symm⟩
  · exact fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩
  · exact fun g n => (fl _).trans (by simp only [build_triple, Prod.ext_iff])
  · exact fun i a => funext fun t => congrFun (mk_valuation_data_entropy_decomposition_determinant i a) (some (false, t))
  · exact fun i j _ _ e e' => Prod.ext e e'
  · exact fun g n => (fl _).trans (exists_congr fun i => by simp only [build_triple, Prod.ext_iff]; tauto)
  · exact hm
  · exact fun i a => funext fun t => congrFun (mk_valuation_data_entropy_decomposition_determinant i a) (some (true, t))
  · exact fun i j a b e r g => hn i j a b g r e

variable [Fintype coproduct_type] [Fintype Kv]

lemma exists_column_map (hc : column_extraction_existence) (coproduct_type : Type) [Fintype coproduct_type] (η : ℕ) : ∃ col : (pair_of_type η → Bool ⊕ coproduct_type → F) → pair_of_type η → bool_vec η,
    (∀ c, mf_truncation c → (∀ i, group_action_on_matroid c i → col c (submodule_from_submodule c i) = col c i) ∧ auxiliary_structure_hensel_lift_main_2 c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → pair_of_type η → Bool ⊕ coproduct_type → F) (o : (ι → F) → subexponential_growth η → Option (Bool × Fin η) → F),
      (∀ j t, depends_on_single_coord (c · j t)) → (∀ s t, depends_on_single_coord (o · s t)) →
      expressible_by_small_circuit (3 * 10 ^ 14 * 2 ^ (2 * η) * (card coproduct_type + η + 1) ^ 5) fun x => is_unit_of_is_unit_submodule (o x = color_weight_function (c x) (col (c x)) ∧ mf_truncation (c x)) := by
  have left_kernel_of_one_minus_eps : card (pair_of_type η) = 2 ^ (2 * η) := pair_domain_card
  obtain ⟨col, h1, h2⟩ := main_encoding_existence_multilinear_valuation_construction hc (pair_of_type η) coproduct_type (Fin η) (σ := 2 * η) (η := η) left_kernel_of_one_minus_eps.le (by omega)
  have h3 := fun c (h : mf_truncation c) => (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
  refine ⟨fun c => col c Prod.fst, fun c h => ⟨(h2 c _ h).1, h3 c h⟩, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo (0, 0, 0) none).choose⟩
  have lb : ∀ b j t, depends_on_single_coord fun x : ι ⊕ Bool × pair_of_type η × Fin η → F => x (.inr (b, j, t)) := fun _ _ _ => .block_to_move _
  have h_depends : ∀ j t, depends_on_single_coord fun x : ι ⊕ Bool × pair_of_type η × Fin η → F => c (fun i => x (.inl i)) j t :=
    fun j t => (lc j t).reindex_chain Sum.inl
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (measurable_and (h1 _ _ (fun _ => Prod.fst) _ h_depends (fun _ _ => .const _) (lb false))
    (lead_complexity_bound (M := 3 * 2 ^ (2 * η)) (b := 9 * (card coproduct_type + η + 1)) (approximation_step_frobenius_approximation_convergence := fun _ => Prod.fst) h_depends (fun _ _ => .const _)
      (lb true) (pair_domain_card.le.trans (by omega)) hM (by simp; omega)))
    (assignment_complexity_bound (M := 3 * 2 ^ (2 * η)) (b := 9 * (card coproduct_type + η + 1))
      (ν := fun x => build_triple (c fun i => x (.inl i)) fun j t => x (.inr (false, j, t)))
      (val := fun x i => conditional_vector_select i.2 fun t => x (.inr (true, i, t))) triple_to_sum_injection (fun j => h_depends j (.inl true))
      (fun j => triple_preserves_bounded_complexity (fun _ => .const _) (h_depends j _) (lb false j)) (fun j => conditional_preserves_bounded_complexity (fun _ => .const _) (lb true j))
      (fun s t => (lo s t).reindex_chain Sum.inl) ((congrArg₂ (· + ·) pair_domain_card extended_domain_card).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => cond p.1 (lead (c x) Prod.fst p.2.1 p.2.2) (col (c x) Prod.fst p.2.1 p.2.2)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, lead_condition_iff]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, eval_one_neg_three_sum_twelve⟩
      rw [e1, assignment_consistency_iff triple_to_sum_injection_injective (triple_injective (h3 _ h))] at eval_one_neg_three_sum_twelve
      refine ⟨funext ?_, ?_, h⟩
      · rintro ⟨_ | _, j, t⟩
        exacts [congrFun₂ e1 j t, congrFun₂ e2 j t]
      · simpa only [color_weight_function, ← e2] using eval_one_neg_three_sum_twelve
    · rintro ⟨rfl, e, h⟩
      exact ⟨⟨rfl, rfl, h⟩, (assignment_consistency_iff triple_to_sum_injection_injective (triple_injective (h3 _ h))).2 e⟩
  · simp only [Fintype.card_prod (Bool), Fintype.card_prod (pair_of_type η), left_kernel_of_one_minus_eps, Fintype.card_bool, Fintype.card_fin]
    have a1 : (card coproduct_type + η + 2 * η + 1) ^ 5 ≤ (3 * (card coproduct_type + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card coproduct_type + η + 1) ^ 3 ≤ (card coproduct_type + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card coproduct_type + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card coproduct_type + η + 1) ^ 5 = y, (card coproduct_type + η + 1) ^ 3 = z, (card coproduct_type + η + 2 * η + 1) ^ 5 = w,
      2 ^ (2 * η) = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]

abbrev main_hypotheses_bundle_transcendence_main_implications (η : ℕ) (Kv : Type) := subexponential_growth η × (Option (Bool × Fin η) ⊕ Kv)

def conditional_split (x : pair_of_type η × ((Bool ⊕ coproduct_type) ⊕ Kv) ⊕ main_hypotheses_bundle_transcendence_main_implications η Kv → F) (p : Bool × bool_vec η) :
    (bool_vec η ⊕ F × bool_vec η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (branching_selector (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (branching_selector (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma conditional_split_degree_bound (p n) : depends_on_single_coord fun x : pair_of_type η × ((Bool ⊕ coproduct_type) ⊕ Kv) ⊕ main_hypotheses_bundle_transcendence_main_implications η Kv → F => conditional_split x p n := by
  have : Nonempty (pair_of_type η × ((Bool ⊕ coproduct_type) ⊕ Kv) ⊕ main_hypotheses_bundle_transcendence_main_implications η Kv) := ⟨.inr ((0, 0, 0), .inl none)⟩
  rcases p with ⟨_ | _, a⟩ <;> refine selector_preserves_degree_bound ?_ ?_ ?_ ?_ n <;> rintro (j | j) <;> intros <;>
    first | exact .block_to_move _ | exact .const _

lemma identity_is_triangular (hc : column_extraction_existence) (coproduct_type Kv : Type) [Fintype coproduct_type] [Fintype Kv] (η : ℕ) :
    ∃ L : (pair_of_type η × ((Bool ⊕ coproduct_type) ⊕ Kv) ⊕ main_hypotheses_bundle_transcendence_main_implications η Kv → F) → nnreal_weighted_index,
      expressible_by_small_circuit (3 * 10 ^ 14 * 2 ^ (2 * η) * (card coproduct_type + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, is_sign_type_value (L x)) ∧
      ∀ x, pair_type_of_A_F x = ∑ a, L (Sum.elim x a) * ∏ p, pair_type_of_A_F (conditional_split (Sum.elim x a) p) := by
  obtain ⟨col, h1, h2⟩ := exists_column_map hc coproduct_type η
  refine ⟨_, degree_monotone_circuit_complexity_encoding (measurable_and (h2 _ (fun x j t => x (.inl (j, .inl t))) (fun x s t => x (.inr (s, .inl t)))
    (fun _ _ => .block_to_move _) fun _ _ => .block_to_move _) (measurable_forall fun s : subexponential_growth η => measurable_forall fun k : Kv => measurable_ternary_op
      (.block_to_move (.inr (s, .inl none))) (.block_to_move (.inr (s, .inr k))) (.block_to_move (.inr (s, .inr k))) fun a b _ => a ≠ 1 → b = 0))
    (by rw [extended_domain_card, mul_one]), fun x => is_sign_type_value.is_unit_of_is_unit_submodule _, fun x => ?_⟩
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, conditional_split, Bool.cond_true, Bool.cond_false, selector_composition_identity, prod_ite_eq_ite_all,
    prop_to_field_indicator_mul, pair_function_decomposition_multilinear_valuation_construction x, Sum.elim_inl, Sum.elim_inr]
  generalize hc : (fun j t => x (j, .inl t)) = c
  simp only [congrFun₂ hc]
  let v : pair_of_type η → Kv → F := fun i k => x (i, .inr k)
  refine (h_sum_indicator_eq.sum_ite_eq_left (fun p => p.2.elim (color_weight_function c (col c) p.1) (map_4 (group_action_on_matroid c) (build_triple c (col c)) v p.1)) fun a => ?_).symm
  have key := fun h : mf_truncation c => mem_diff_equiv h (h1 c h).1 (h1 c h).2 v fun s k => a (s, .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z⟩, H⟩
    simp only [congrFun₂ e] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s n => funext fun k => z s k n, H⟩
    refine ⟨funext ?_, h, e2⟩
    rintro ⟨s, t | k⟩
    exacts [congrFun₂ e s t, congrFun₂ e1 s k]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H⟩ := (key h).2 ⟨rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun s k n => congrFun (z s n) k⟩, H⟩

theorem main_complexity_bound_multilinear_valuation_construction_2 (hc : column_extraction_existence) (T η : ℕ) (Q J coproduct_type Kv : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv]
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ (2 * η)) :
    factorization_property_circuit_complexity_encoding (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card coproduct_type + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card coproduct_type + η + 1)) (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
      (product_with_bool_split (Q := Q × Bool × bool_vec η) (J := Fin 3 × bool_vec η) (coproduct_type := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with _ | _
  · exact ⟨Empty, inferInstance, _, fun _ p => isEmptyElim p.1.1, by simp, uniformly_expressible_family.center_subring constant_one_is_low_complexity,
      fun x => is_sign_type_value.finprod_2 fun _ => is_sign_type_value.multiset_nil, fun p => isEmptyElim p.1.1, fun x => by simp [product_with_bool_split]⟩
  obtain ⟨L, l1, q_times_H1_times_exp_le_H1_pi, H1_pi_plus_terms_le_exp_T⟩ := identity_is_triangular hc coproduct_type Kv η
  have H := ((multilinear_monotone_in_card (T := T) (Q := Q) (Kv := Kv) (left_kernel_of_one_minus_eps.trans pair_domain_card.ge) (le_refl (card coproduct_type))).trans
    (multilinear_product_expansion conditional_split l1 q_times_H1_times_exp_le_H1_pi conditional_split_degree_bound H1_pi_plus_terms_le_exp_T)).trans
    (multilinear_monotone_in_card (Q := Q × Bool × bool_vec η) (J' := Fin 3 × bool_vec η) (h_index_type := Fin η) (by simp; omega) le_rfl)
  have hq : 1 ≤ card Q := Fintype.card_pos
  have hn : 1 ≤ 2 ^ (2 * η) := Nat.one_le_two_pow
  have hy : 1 ≤ (card coproduct_type + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine H.mono ?_ le_rfl ?_
  · generalize (card coproduct_type + η + 1) ^ 5 = y, 2 ^ (2 * η) = n, card Q = q, card Kv = v at *
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hq hn) hy, Nat.zero_le (q * n * v)]
  · rw [Fintype.card_prod, extended_domain_card]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    generalize 2 ^ (2 * η) = n, card Q = q, card Kv = v, card coproduct_type = τ at *
    nlinarith [Nat.mul_le_mul hq hn, Nat.zero_le (q * n * v), Nat.zero_le (q * n * τ), Nat.zero_le (q * n * η)]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.multilinear_valuation_construction
