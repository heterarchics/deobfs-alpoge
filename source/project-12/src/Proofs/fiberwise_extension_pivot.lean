module

public import Proofs.permutation_collision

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
attribute [local instance] Val.valuation_trivial

section mapped_sub
variable {I G N A B T V : Type} {ac : I → Prop}

lemma fiberwise_condition_pair_equiv (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {first_coord_increases : G → N → F} {tg : G → N → T}
    {twisted_sum_map : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ first_coord_increases (p i) (k i) ≠ first_coord_increases (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, pair_collision_property (fa g) (first_coord_increases g) (tg g) (twisted_sum_map g)) ↔ ∀ i, ac i → twisted_sum_map (p i) (k i) = twisted_sum_map (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, hn, e, r, v, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl
    exacts [absurd rfl r, v]
  · intro H g n hn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha _ _).1 hn
    obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨_, s1, s2, rfl⟩, (ht i _ hi s1 s2.symm).2 (.inr rfl), main_theorem_chain_2_main_implication_chains, H i hi, fun n hn e => ?_⟩
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    exact ((ht i j hi hj pj.symm).1 e).imp (congrArg k) (congrArg k)

lemma sum_type_fiberwise_condition_equiv (p : I → G) (bounding_sequence : I → A) (index_degree : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ bounding_sequence i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ index_degree i = n)
    (ht : ∀ i, ac i → tb (p i) (index_degree i) = ta (p i) (bounding_sequence i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (bounding_sequence i) = ta (p j) (bounding_sequence j) → i = j) :
    (∀ g, pair_collision_property (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (bounding_sequence i) = vb (p i) (index_degree i) := by
  have tag : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (bounding_sequence i) = ta (p j) (bounding_sequence j) ↔ j = i) :=
    fun i j a b e => ⟨fun t => (hi i j a b e t).symm, by rintro rfl; rfl⟩
  refine (fiberwise_condition_pair_equiv (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map bounding_sequence index_degree) ?_ ?_ ?_).trans ?_
  · rintro g (n | n)
    · simpa using ha g n
    · simpa using hb g n
  · rintro (i | i) a <;> simpa using a
  · rintro (i | i) (j | j) a b e <;> simp only [Sum.elim_inl, Sum.elim_inr] at a b e <;>
      have t := tag i j a b e <;> have sc_inv_lam_pow_c := ht i a <;> have coordinate_growth_bound := ht j b <;>
      simp only [← e] at t coordinate_growth_bound <;> simp [t, sc_inv_lam_pow_c, coordinate_growth_bound]
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i a => (h i a).symm⟩⟩
end mapped_sub

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def map_scalar_mult (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma extend_apply_at_image (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : map_scalar_mult ac ν v (ν i) = v i := by
  have e : ∃ j, ac j ∧ ν j = ν i := ⟨i, h, rfl⟩
  rw [map_scalar_mult, dite_eq_left e, hν _ _ e.choose_spec.1 h e.choose_spec.2]
lemma extend_apply_outside_range {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : map_scalar_mult ac ν v s = 0 := dite_eq_right h
lemma extend_iff_characterization (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = map_scalar_mult ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  refine ⟨?_, fun h => funext fun s => ?_⟩
  · rintro rfl
    exact ⟨fun i => extend_apply_at_image hν, fun s => extend_apply_outside_range⟩
  · by_cases e : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, a, rfl⟩ := e
      rw [extend_apply_at_image hν a, h.1 i a]
    · rw [extend_apply_outside_range e, h.2 s e]
lemma extend_const_one_eq_one_iff {R : Type} {v : I → R → F} {r : R} (boolean_component_weight : ∀ i, v i r = 1) (s : S) :
    map_scalar_mult ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold map_scalar_mult
  split_ifs with h <;> simp [h, boolean_component_weight]
end mv

section swap_pair
variable {J coproduct_type Kv L : Type} {c : J → Bool ⊕ coproduct_type → F} {i j : J}

abbrev group_action_on_matroid (c : J → Bool ⊕ coproduct_type → F) (i : J) : Prop := c i (.inl true) = 1
abbrev non_pivot_value (c : J → Bool ⊕ coproduct_type → F) (i : J) : F := c i (.inl false)
def submodule_from_submodule (c : J → Bool ⊕ coproduct_type → F) : J → J := (mem_inv_x c).choose
def safe_pair_index (c : J → Bool ⊕ coproduct_type → F) (i : J) : J := if non_pivot_value c i = 0 then i else submodule_from_submodule c i
def lead [Zero L] (c : J → Bool ⊕ coproduct_type → F) (approximation_step_frobenius_approximation_convergence : J → L) (i : J) : L := if group_action_on_matroid c i then approximation_step_frobenius_approximation_convergence (safe_pair_index c i) else 0

lemma pair_relation_holds_multilinear_valuation_construction (h : mf_truncation c) : involution_pairing_property c (submodule_from_submodule c) := (mem_inv_x c).choose_spec h
lemma pair_index_involutive (h : mf_truncation c) (i : J) : submodule_from_submodule c (submodule_from_submodule c i) = i := (pair_relation_holds_multilinear_valuation_construction h i).1
lemma pair_relation_iff_multilinear_valuation_construction (h : mf_truncation c) (a : group_action_on_matroid c i) : compatible_pair_circuit_complexity_encoding c i j ↔ j = i ∨ j = submodule_from_submodule c i := (((pair_relation_holds_multilinear_valuation_construction h) i).2.2 a).2 j
lemma pair_relation_self (h : mf_truncation c) (a : group_action_on_matroid c i) : compatible_pair_circuit_complexity_encoding c i (submodule_from_submodule c i) := (pair_relation_iff_multilinear_valuation_construction h a).2 (.inr rfl)
lemma pair_preserves_pivot (h : mf_truncation c) (a : group_action_on_matroid c i) : group_action_on_matroid c (submodule_from_submodule c i) := (pair_relation_self h a).2.1
lemma pair_non_pivot_values_differ (h : mf_truncation c) (a : group_action_on_matroid c i) : non_pivot_value c i ≠ non_pivot_value c (submodule_from_submodule c i) := (((pair_relation_holds_multilinear_valuation_construction h) i).2.2 a).1
lemma safe_pair_index_cases (i : J) : safe_pair_index c i = i ∨ safe_pair_index c i = submodule_from_submodule c i := by
  unfold safe_pair_index
  split_ifs <;> simp
lemma successor_is_valid_index (h : mf_truncation c) (a : group_action_on_matroid c i) : group_action_on_matroid c (safe_pair_index c i) := by
  rcases safe_pair_index_cases (c := c) i with e | e <;> rw [e]
  exacts [a, pair_preserves_pivot h a]
lemma successor_label_is_zero (h : mf_truncation c) (a : group_action_on_matroid c i) : non_pivot_value c (safe_pair_index c i) = 0 := by
  have := pair_non_pivot_values_differ h a
  unfold safe_pair_index
  split_ifs with r
  · exact r
  · exact (by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this
lemma successor_of_successor_eq_identity (h : mf_truncation c) (a : group_action_on_matroid c i) : safe_pair_index c (submodule_from_submodule c i) = safe_pair_index c i := by
  have := pair_non_pivot_values_differ h a
  unfold safe_pair_index
  rw [pair_index_involutive h]
  by_cases r : non_pivot_value c i = 0
  · rw [ite_eq_left r, ite_eq_right fun e => this (r.trans e.symm)]
  · rw [ite_eq_right r, ite_eq_left ((by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this)]
lemma successor_injective_up_to_two (h : mf_truncation c) (e : safe_pair_index c i = safe_pair_index c j) : j = i ∨ j = submodule_from_submodule c i := by
  rcases safe_pair_index_cases (c := c) i with a | a <;> rcases safe_pair_index_cases (c := c) j with b | b <;> rw [a, b] at e
  · exact .inl e.symm
  · exact .inr (by rw [e, pair_index_involutive h])
  · exact .inr e.symm
  · exact .inl (by rw [← pair_index_involutive h j, ← e, pair_index_involutive h])

lemma sum_over_indexed_family_characterization {V : Type} (w : J → V) : pair_collision_property (group_action_on_matroid c) (non_pivot_value c) (fun j k => c j (.inr k)) w ↔
    mf_truncation c ∧ ∀ i, group_action_on_matroid c i → w i = w (submodule_from_submodule c i) := by
  by_cases h : mf_truncation c
  · simp only [h, true_and]
    refine pair_collision_equiv_sigma_invariance (submodule_from_submodule c) fun i a => ⟨pair_preserves_pivot h a, pair_non_pivot_values_differ h a, fun k b => ?_⟩
    rw [← pair_relation_iff_multilinear_valuation_construction h a, funext_iff]
    exact ⟨fun e => ⟨a, b, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, b, e, r, -, u⟩ := H i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma pair_function_decomposition_multilinear_valuation_construction (x : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) : well_typed_assignment x = ite_one_zero (mf_truncation (fun j k => x (j, .inl k)) ∧
    ∀ i, group_action_on_matroid (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (submodule_from_submodule (fun j k => x (j, .inl k)) i, .inr k)) :=
  (indicator_eq_sum x).trans (prop_to_field_indicator_iff (sum_over_indexed_family_characterization (c := fun j k => x (j, .inl k)) fun j k => x (j, .inr k)))

lemma group_action_sum_equivalence {G X solution_structure_valuation_derivation_core V : Type} [Zero L] (h : mf_truncation c) (p : J → G) (k : J → solution_structure_valuation_derivation_core) (approximation_step_frobenius_approximation_convergence : J → L) {fb : G → F × solution_structure_valuation_derivation_core → F}
    {ta : G → X → L} {tb : G → F × solution_structure_valuation_derivation_core → L} {va : G → X → V} {vb : G → F × solution_structure_valuation_derivation_core → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, group_action_on_matroid c i ∧ p i = g ∧ (non_pivot_value c i, k i) = n)
    (hp : ∀ i, group_action_on_matroid c i → p (submodule_from_submodule c i) = p i) (ht : ∀ i, group_action_on_matroid c i → tb (p i) (non_pivot_value c i, k i) = lead c approximation_step_frobenius_approximation_convergence i)
    (hi : ∀ i j, group_action_on_matroid c i → group_action_on_matroid c j → p i = p j → non_pivot_value c i = non_pivot_value c j → approximation_step_frobenius_approximation_convergence i = approximation_step_frobenius_approximation_convergence j → i = j) :
    (∀ g, pair_collision_property (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, group_action_on_matroid c i → vb (p i) (non_pivot_value c i, k i) = vb (p (submodule_from_submodule c i)) (non_pivot_value c (submodule_from_submodule c i), k (submodule_from_submodule c i)) := by
  have pl : ∀ i, group_action_on_matroid c i → p (safe_pair_index c i) = p i := fun i a => by
    rcases safe_pair_index_cases (c := c) i with e | e <;> rw [e]
    exact hp i a
  refine (fiberwise_condition_pair_equiv (submodule_from_submodule c) p (fun i => .inr (non_pivot_value c i, k i)) ?_ (fun i a => ⟨pair_preserves_pivot h a, hp i a, pair_non_pivot_values_differ h a⟩) ?_).trans
    (forall₂_congr fun i a => by rw [hp i a]; rfl)
  · rintro g (n | n)
    · simp
    · simpa only [Sum.elim_inr, Sum.inr.injEq] using hb g n
  · intro i j a b e
    have coordinate_growth_bound := ht j b
    rw [← e] at coordinate_growth_bound
    simp only [Sum.elim_inr, ht i a, coordinate_growth_bound, lead, ite_eq_left a, ite_eq_left b]
    refine ⟨fun t => successor_injective_up_to_two h (hi _ _ (successor_is_valid_index h a) (successor_is_valid_index h b) ?_ ?_ t), ?_⟩
    · rw [pl i a, pl j b, e]
    · rw [successor_label_is_zero h a, successor_label_is_zero h b]
    · rintro (rfl | rfl)
      exacts [rfl, by rw [successor_of_successor_eq_identity h a]]
end swap_pair

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
