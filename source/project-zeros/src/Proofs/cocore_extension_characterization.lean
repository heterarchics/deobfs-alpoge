module
public import Proofs.permutation_multilinear_decomp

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

section g_S_bound
variable {I G N A B T V : Type} {ac : I → Prop}

lemma sigma_pair_cocore_extend_iff (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {first_coord_increases : G → N → F} {tg : G → N → T}
    {embed_fin_d_to_V : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ first_coord_increases (p i) (k i) ≠ first_coord_increases (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, pair_collision_property (fa g) (first_coord_increases g) (tg g) (embed_fin_d_to_V g)) ↔ ∀ i, ac i → embed_fin_d_to_V (p i) (k i) = embed_fin_d_to_V (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, fn, mk_indexed_function, fin_n_vector, inv_fun_decode, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 fn
    rcases (ht i j hi hj pj.symm).1 mk_indexed_function with rfl | rfl
    · exact absurd rfl fin_n_vector
    · exact inv_fun_decode
  · intro H g n fn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha g n).1 fn
    obtain ⟨hs, substitution_hom, slice_by_fixed_q⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨σ i, hs, substitution_hom, rfl⟩, (ht i (σ i) hi hs substitution_hom.symm).2 (Or.inr rfl), slice_by_fixed_q, H i hi,
      ?_⟩
    intro m teichmuller_rep_eval e
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 teichmuller_rep_eval
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl <;> simp

lemma sum_construction_cocore_extend_iff (p : I → G) (bounding_sequence : I → A) (index_degree : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ bounding_sequence i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ index_degree i = n)
    (ht : ∀ i, ac i → tb (p i) (index_degree i) = ta (p i) (bounding_sequence i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (bounding_sequence i) = ta (p j) (bounding_sequence j) → i = j) :
    (∀ g, pair_collision_property (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (bounding_sequence i) = vb (p i) (index_degree i) := by
  have key : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (bounding_sequence i) = ta (p i) (bounding_sequence j) ↔ j = i) :=
    fun i j hi' hj h_eq_11 => ⟨fun e => (hi i j hi' hj h_eq_11 (by rw [← h_eq_11]; exact e)).symm, by rintro rfl; rfl⟩
  have h_tb_eq_ta : ∀ i j, ac j → p i = p j → tb (p i) (index_degree j) = ta (p i) (bounding_sequence j) := fun i j hj h_eq_11 => by
    rw [h_eq_11]; exact ht j hj
  refine (sigma_pair_cocore_extend_iff (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map bounding_sequence index_degree)
    (fa := fun g n => Sum.elim (fa g) (fb g) n = 1) (first_coord_increases := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun g => Sum.elim (ta g) (tb g)) (embed_fin_d_to_V := fun g => Sum.elim (va g) (vb g)) ?_ ?_ ?_).trans ?_
  · rintro g (n | n) <;> simp [ha, hb]
  · rintro (i | i) hi' <;> simp_all
  · rintro (i | i) (j | j) hi' hj h_eq_11 <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
      Sum.swap_inl, Sum.swap_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hi' hj h_eq_11 ⊢
    · exact key i j hi' hj h_eq_11
    · rw [h_tb_eq_ta i j hj h_eq_11]; exact key i j hi' hj h_eq_11
    · rw [h_tb_eq_ta i i hi' rfl]; exact key i j hi' hj h_eq_11
    · rw [h_tb_eq_ta i i hi' rfl, h_tb_eq_ta i j hj h_eq_11]; exact key i j hi' hj h_eq_11
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr]
    exact ⟨fun H => H.1, fun H => ⟨H, fun i hi' => (H i hi').symm⟩⟩
end g_S_bound

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def cyclic_permutation (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma extend_apply_on_image (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : cyclic_permutation ac ν v (ν i) = v i := by
  unfold cyclic_permutation
  split_ifs with e
  · exact congrArg v (hν _ _ e.choose_spec.1 h e.choose_spec.2)
  · exact absurd ⟨i, h, rfl⟩ e
lemma extend_zero_off_image {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : cyclic_permutation ac ν v s = 0 := by
  simp [cyclic_permutation, h]
lemma extend_characterization (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = cyclic_permutation ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  constructor
  · rintro rfl; exact ⟨fun i hi => extend_apply_on_image hν hi, fun s hs => extend_zero_off_image hs⟩
  · rintro ⟨h1, h2⟩
    funext s
    by_cases hs : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [h1 i hi, extend_apply_on_image hν hi]
    · rw [h2 s hs, extend_zero_off_image hs]
lemma extend_scalar_apply {R : Type} {v : I → R → F} {r : R} (boolean_component_weight : ∀ i, v i r = 1) (s : S) :
    cyclic_permutation ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold cyclic_permutation; split_ifs with hs <;> simp [boolean_component_weight, hs]
end mv

section swap_pair
variable {J coproduct_type Kv L : Type} {c : J → Bool ⊕ coproduct_type → F} {i j : J}

abbrev group_action_on_matroid (c : J → Bool ⊕ coproduct_type → F) (i : J) : Prop := c i (.inl true) = 1
abbrev non_pivot_value (c : J → Bool ⊕ coproduct_type → F) (i : J) : F := c i (.inl false)
def pair_index_multilinear_valuation_construction (c : J → Bool ⊕ coproduct_type → F) : J → J := (renaming_inv c).choose
def component_map (c : J → Bool ⊕ coproduct_type → F) (i : J) : J := if non_pivot_value c i = 0 then i else pair_index_multilinear_valuation_construction c i
def lead [Zero L] (c : J → Bool ⊕ coproduct_type → F) (approximation_step_frobenius_approximation_convergence : J → L) (i : J) : L := if group_action_on_matroid c i then approximation_step_frobenius_approximation_convergence (component_map c i) else 0

private lemma nonzero_neq_implies_zero {x y : F} (hx : ¬ x = 0) (h : x ≠ y) : y = 0 := by
  revert x y; decide

lemma pair_relation_holds_multilinear_valuation_construction (h : mf_truncation c) : bounded_error_existence c (pair_index_multilinear_valuation_construction c) := (renaming_inv c).choose_spec h
lemma involution_involutive_multilinear_valuation_construction (h : mf_truncation c) (i : J) : pair_index_multilinear_valuation_construction c (pair_index_multilinear_valuation_construction c i) = i := ((pair_relation_holds_multilinear_valuation_construction h) i).1
lemma pair_relation_iff_multilinear_valuation_construction (h : mf_truncation c) (a : group_action_on_matroid c i) : compatible_pair_circuit_complexity_encoding c i j ↔ j = i ∨ j = pair_index_multilinear_valuation_construction c i := (((pair_relation_holds_multilinear_valuation_construction h) i).2.2 a).2 j
lemma pairing_preserves_membership (h : mf_truncation c) (a : group_action_on_matroid c i) : compatible_pair_circuit_complexity_encoding c i (pair_index_multilinear_valuation_construction c i) := (pair_relation_iff_multilinear_valuation_construction h a).2 (Or.inr rfl)
lemma pair_preserves_pivot (h : mf_truncation c) (a : group_action_on_matroid c i) : group_action_on_matroid c (pair_index_multilinear_valuation_construction c i) := (pairing_preserves_membership h a).2.1
lemma pair_non_pivot_values_differ (h : mf_truncation c) (a : group_action_on_matroid c i) : non_pivot_value c i ≠ non_pivot_value c (pair_index_multilinear_valuation_construction c i) := (((pair_relation_holds_multilinear_valuation_construction h) i).2.2 a).1
lemma alt_pair_dichotomy (i : J) : component_map c i = i ∨ component_map c i = pair_index_multilinear_valuation_construction c i := by
  unfold component_map; split_ifs <;> simp
lemma alt_pair_preserves_domain (h : mf_truncation c) (a : group_action_on_matroid c i) : group_action_on_matroid c (component_map c i) := by
  rcases alt_pair_dichotomy (c := c) i with e | e <;> rw [e]; exacts [a, pair_preserves_pivot h a]
lemma alt_pair_cocore_vanishes (h : mf_truncation c) (a : group_action_on_matroid c i) : non_pivot_value c (component_map c i) = 0 := by
  unfold component_map; split_ifs with h0; exacts [h0, nonzero_neq_implies_zero h0 (pair_non_pivot_values_differ h a)]
lemma alt_pair_of_involution_eq (h : mf_truncation c) (a : group_action_on_matroid c i) : component_map c (pair_index_multilinear_valuation_construction c i) = component_map c i := by
  have r := pair_non_pivot_values_differ h a
  unfold component_map
  split_ifs with h1 h2 h2
  · exact absurd (h2.trans h1.symm) r
  · rfl
  · exact involution_involutive_multilinear_valuation_construction h i
  · exact absurd (nonzero_neq_implies_zero h2 r) h1
lemma alt_pair_fiber_at_most_two (h : mf_truncation c) (e : component_map c i = component_map c j) : j = i ∨ j = pair_index_multilinear_valuation_construction c i := by
  rcases alt_pair_dichotomy (c := c) i with block_index_injection | block_index_injection <;> rcases alt_pair_dichotomy (c := c) j with moment_generating_function | moment_generating_function <;>
    rw [block_index_injection, moment_generating_function] at e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, involution_involutive_multilinear_valuation_construction h])
  · exact Or.inr e.symm
  · exact Or.inl (by rw [← involution_involutive_multilinear_valuation_construction h i, e, involution_involutive_multilinear_valuation_construction h])

lemma cocore_pair_extend_iff {V : Type} (w : J → V) : pair_collision_property (group_action_on_matroid c) (non_pivot_value c) (fun j k => c j (.inr k)) w ↔
    mf_truncation c ∧ ∀ i, group_action_on_matroid c i → w i = w (pair_index_multilinear_valuation_construction c i) := by
  by_cases h : mf_truncation c
  · rw [pairwise_invariant_characterization (first_coord_increases := non_pivot_value c) (tg := fun j k => c j (.inr k)) (pair_index_multilinear_valuation_construction c)
      fun i a => ⟨pair_preserves_pivot h a, pair_non_pivot_values_differ h a, fun k ack_monotone_add => ?_⟩]
    · simp [h]
    · rw [← pair_relation_iff_multilinear_valuation_construction h a, compatible_pair_circuit_complexity_encoding, funext_iff]
      exact ⟨fun e => ⟨a, ack_monotone_add, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, transition_matrix_e7_padic_matrix_and_dense_action, coordinate_growth_bound, rj, -, u⟩ := H i a
    exact ⟨j, ⟨a, transition_matrix_e7_padic_matrix_and_dense_action, congrFun coordinate_growth_bound⟩, rj, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma cocore_extend_decomposition (x : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) : well_typed_assignment x = of_submodule (mf_truncation (fun j k => x (j, .inl k)) ∧
    ∀ i, group_action_on_matroid (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (pair_index_multilinear_valuation_construction (fun j k => x (j, .inl k)) i, .inr k)) := by
  rw [prob_eq_filter_card_div_total]
  exact prop_to_field_indicator_iff (cocore_pair_extend_iff (c := fun j k => x (j, .inl k)) _)

lemma fiber_product_independence_equiv {G X is_norm_on_R2 V : Type} [Zero L] (h : mf_truncation c) (p : J → G) (k : J → is_norm_on_R2) (approximation_step_frobenius_approximation_convergence : J → L) {fb : G → F × is_norm_on_R2 → F}
    {ta : G → X → L} {tb : G → F × is_norm_on_R2 → L} {va : G → X → V} {vb : G → F × is_norm_on_R2 → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, group_action_on_matroid c i ∧ p i = g ∧ (non_pivot_value c i, k i) = n)
    (hp : ∀ i, group_action_on_matroid c i → p (pair_index_multilinear_valuation_construction c i) = p i) (ht : ∀ i, group_action_on_matroid c i → tb (p i) (non_pivot_value c i, k i) = lead c approximation_step_frobenius_approximation_convergence i)
    (hi : ∀ i j, group_action_on_matroid c i → group_action_on_matroid c j → p i = p j → non_pivot_value c i = non_pivot_value c j → approximation_step_frobenius_approximation_convergence i = approximation_step_frobenius_approximation_convergence j → i = j) :
    (∀ g, pair_collision_property (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, group_action_on_matroid c i → vb (p i) (non_pivot_value c i, k i) = vb (p (pair_index_multilinear_valuation_construction c i)) (non_pivot_value c (pair_index_multilinear_valuation_construction c i), k (pair_index_multilinear_valuation_construction c i)) := by
  have h_safe_pair_eq : ∀ i, group_action_on_matroid c i → p (component_map c i) = p i := fun i a => by
    rcases alt_pair_dichotomy (c := c) i with e | e <;> rw [e]
    exact hp i a
  have h_tb_eq_ta : ∀ i j, group_action_on_matroid c j → p i = p j → tb (p i) (non_pivot_value c j, k j) = approximation_step_frobenius_approximation_convergence (component_map c j) := fun i j transition_matrix_e7_padic_matrix_and_dense_action h_eq_11 => by
    rw [h_eq_11, ht j transition_matrix_e7_padic_matrix_and_dense_action]
    simp [lead, transition_matrix_e7_padic_matrix_and_dense_action]
  refine (sigma_pair_cocore_extend_iff (ac := group_action_on_matroid c) (pair_index_multilinear_valuation_construction c) p (fun i => Sum.inr (non_pivot_value c i, k i))
    (fa := fun g n => Sum.elim (fun _ => 0) (fb g) n = 1) (first_coord_increases := fun _ => Sum.elim (fun _ => 0) Prod.fst)
    (tg := fun g => Sum.elim (ta g) (tb g)) (embed_fin_d_to_V := fun g => Sum.elim (va g) (vb g)) ?_
    (fun i a => ⟨pair_preserves_pivot h a, hp i a, by simpa using pair_non_pivot_values_differ h a⟩) ?_).trans ?_
  · rintro g (n | n) <;> simp [hb]
  · intro i j a transition_matrix_e7_padic_matrix_and_dense_action h_eq_11
    simp only [Sum.elim_inr]
    rw [h_tb_eq_ta i i a rfl, h_tb_eq_ta i j transition_matrix_e7_padic_matrix_and_dense_action h_eq_11]
    constructor
    · intro e
      refine alt_pair_fiber_at_most_two h (hi _ _ (alt_pair_preserves_domain h a) (alt_pair_preserves_domain h transition_matrix_e7_padic_matrix_and_dense_action) ?_ ((alt_pair_cocore_vanishes h a).trans (alt_pair_cocore_vanishes h transition_matrix_e7_padic_matrix_and_dense_action).symm) e)
      rw [h_safe_pair_eq i a, h_safe_pair_eq j transition_matrix_e7_padic_matrix_and_dense_action, h_eq_11]
    · rintro (rfl | rfl); exacts [rfl, congrArg approximation_step_frobenius_approximation_convergence (alt_pair_of_involution_eq h a).symm]
  · simp only [Sum.elim_inr]
    exact forall₂_congr fun i a => by rw [hp i a]
end swap_pair

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
