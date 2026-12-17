module

public import Proofs.multilinear_expansion_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a n index_degree : ℕ} {𝓜 : decision_tree_structure l} (e : ∀ k, 𝓜.height_bound_number_field k ↪ Fin (a + 1)) (cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F)

lemma base_case_evaluation_dyadic_decoding {cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → polynomial_function l) : constructed_extension_data e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma decomposition_existence_dyadic_decoding (Λ : Type) (f : (Λ → polynomial_function l) → valuation_and_derivative_properties) :
    ∃ (perm_cond_hyp : Fin index_degree → F) (sh : Fin (a + 1) × Fin l → F) (and_of_pred : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.augmented_predicate Λ f → ∀ w, f w = constructed_extension_data e cd perm_cond_hyp sh fun r => (and_of_pred r).elim 0 w := by
  by_cases hf : 𝓜.augmented_predicate Λ f
  · obtain ⟨k, arg, s, hs⟩ := hf
    exact ⟨cd k, fun q => Function.extend (e k) s 0 q.1 q.2, Function.extend (e k) arg default,
      fun hc _ w => by simp [hs, constructed_extension_data, hc.eq_iff, (e k).injective.extend_apply]⟩
  · exact ⟨0, 0, default, fun _ h => absurd h hf⟩

def extract_cd_coefficients {Λ : Type} (f : (Λ → polynomial_function l) → valuation_and_derivative_properties) : Fin index_degree → F := (decomposition_existence_dyadic_decoding e cd Λ f).choose
def decomposition_shift_map {Λ : Type} (f : (Λ → polynomial_function l) → valuation_and_derivative_properties) : Fin (a + 1) × Fin l → F := (decomposition_existence_dyadic_decoding e cd Λ
    f).choose_spec.choose
def extract_option_map {Λ : Type} (f : (Λ → polynomial_function l) → valuation_and_derivative_properties) : Fin (a + 1) → Option Λ :=
  (decomposition_existence_dyadic_decoding e cd Λ f).choose_spec.choose_spec.choose
lemma decomposition_reconstruction {Λ : Type} {f : (Λ → polynomial_function l) → valuation_and_derivative_properties} (hc : cd.Injective) (h : 𝓜.augmented_predicate Λ f) (w : Λ → polynomial_function
    l) :
    f w = constructed_extension_data e cd (extract_cd_coefficients e cd f) (decomposition_shift_map e cd f) fun r => (extract_option_map e cd f r).elim 0 w :=
  (decomposition_existence_dyadic_decoding e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → polynomial_function l) → valuation_and_derivative_properties)

def state_join_map : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def base_tag_true (b : Bool) (j : C ⊕ Λ) : Prop := cond b (state_join_map st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def select_index_from_sum (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (extract_option_map e cd (op c) r).map st = some none then none else extract_option_map e cd (op c) r) some
def evaluate_component_dyadic_decoding (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : index_type_sum_product index_degree l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => extract_cd_coefficients e cd (op c)) 0) (Sum.elim (j.elim (fun c => decomposition_shift_map e cd (op c)) 0)
    fun p => cn (select_index_from_sum e cd st op j p.1) p.2)

lemma no_collision_for_unmarked {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : base_tag_true st op b j) (r : Fin (a
    + 1)) :
    select_index_from_sum e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [select_index_from_sum, Sum.elim_inl]; split_ifs with h <;> aesop
  · rintro ⟨⟩; cases b <;> simp [base_tag_true, state_join_map, hi] at hj

lemma operator_evaluation_via_decomposition {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.augmented_predicate Λ (op c)) {w : Λ
    → polynomial_function l}
    (hw : ∀ i, st i = none → w i = 0) :
    constructed_extension_data e cd (fun k => evaluate_component_dyadic_decoding e cd st op cn (.inl c) (.inl k)) (fun k => evaluate_component_dyadic_decoding e cd st op cn (.inl c)
      (.inr (.inl k)))
      (fun r => (select_index_from_sum e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [decomposition_reconstruction e cd hc h w]; congr 1; funext r; simp only [select_index_from_sum, Sum.elim_inl]; split_ifs <;> aesop

variable {index_type_c submodule_for_index : Type} [Fintype index_type_c] [Fintype submodule_for_index] (pointwise_sum_lift : index_type_c → Option (C ⊕ Λ)) (group_span_via_action : submodule_for_index → Option (C ⊕
    Λ))

def combined_selection : index_type_c × Fin (a + 1) ⊕ submodule_for_index → Option Λ :=
  Sum.elim (fun j => (pointwise_sum_lift j.1).bind (select_index_from_sum e cd st op · j.2)) fun s => (group_span_via_action s).bind (select_index_from_sum e cd st op · 0)

lemma unmarked_iff_no_preimage (hi : ∀ j, base_tag_true st op false j ↔ ∃ s, pointwise_sum_lift s = some j) (ho : ∀ j, base_tag_true st op true j ↔ ∃ s,
    group_span_via_action s = some j)
    (i : Λ) : (∀ j, combined_selection e cd st op pointwise_sum_lift group_span_via_action j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [combined_selection, hs', select_index_from_sum])
  · rintro (⟨s, r⟩ | s) hj <;> obtain ⟨j, h1, h2⟩ := Option.bind_eq_some_iff.1 hj
    exacts [no_collision_for_unmarked e cd st op hs ((hi j).2 ⟨s, h1⟩) r h2, no_collision_for_unmarked e cd st op hs ((ho j).2
      ⟨s, h1⟩) 0 h2]

lemma product_over_sections_equals_product_over_operators [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k,
    cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.augmented_predicate Λ (op c)) (hi : ∀ j, base_tag_true st op false j ↔ ∃ s, pointwise_sum_lift s = some j)
    (hu : ∀ s s' j, pointwise_sum_lift s = some j → pointwise_sum_lift s' = some j → s = s') {w : Λ → polynomial_function l} (hw : ∀ i, st i = none →
      w i = 0) :
    ∏ s, constructed_extension_data e cd (fun k => (pointwise_sum_lift s).elim 0 (evaluate_component_dyadic_decoding e cd st op cn) (.inl k))
      (fun k => (pointwise_sum_lift s).elim 0 (evaluate_component_dyadic_decoding e cd st op cn) (.inr (.inl k)))
      (fun r => (combined_selection e cd st op pointwise_sum_lift group_span_via_action (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  trans ∏ s, (pointwise_sum_lift s).elim 1 (Sum.elim (op · w) 1)
  · refine prod_congr rfl fun s _ => ?_
    rcases hs : pointwise_sum_lift s with _ | c | i <;> try exact base_case_evaluation_dyadic_decoding e h0 _ _
    simp only [combined_selection, Sum.elim_inl, hs]
    exact operator_evaluation_via_decomposition e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
  rw [← prod_filter_ne_one]
  refine (prod_image (f := fun o : Option (C ⊕ Λ) => o.elim 1 (Sum.elim (op · w) 1))
    fun s hs s' _ h' => ?_).symm.trans ((prod_subset (subset_univ _) fun o _ ho => ?_).trans
    (by simp))
  · rcases hj : pointwise_sum_lift s with _ | j; · simp [hj] at hs
    exact hu s s' j hj (h' ▸ hj)
  · rcases o with _ | c | i <;> try rfl
    by_contra kernel_nonzero_2
    obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun h1 => kernel_nonzero_2 (by simp [h1])
    exact ho (mem_image.2 ⟨s, by simpa [hs] using kernel_nonzero_2, hs⟩)

lemma support_condition_equivalence (ho : ∀ j, base_tag_true st op true j ↔ ∃ s, group_span_via_action s = some j) (x : T → polynomial_function l) (w : Λ → polynomial_function l) :
    (∀ i, truncation_cone_approximation x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((group_span_via_action s).bind (state_join_map st)).elim 0 x = (combined_selection e cd st op pointwise_sum_lift group_span_via_action (.inr s)).elim 0 w := by
  constructor
  · refine fun H => ⟨fun i hi => by simpa [hi, truncation_cone_approximation] using H i, fun s => ?_⟩
    rcases hs : group_span_via_action s with _ | _ | i
    · simp [combined_selection, hs]
    · simpa [base_tag_true, state_join_map] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩; have h2 := H i
      rcases hst : st i with _ | _ | t <;> simp_all [base_tag_true, state_join_map, combined_selection, select_index_from_sum, truncation_cone_approximation]
  · rintro ⟨h1, h2⟩ i; rcases hst : st i with _ | _ | t
    iterate 2 simp_all [truncation_cone_approximation]
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [base_tag_true, state_join_map, hst])
      simpa [combined_selection, hs, state_join_map, select_index_from_sum, hst, truncation_cone_approximation, eq_comm] using h2 s

lemma sum_over_support_times_product [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (derivation_valuation_transfer_from_hypotheses : cn none = 0) (hc :
    cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.augmented_predicate Λ (op c))
    (hi : ∀ j, base_tag_true st op false j ↔ ∃ s, pointwise_sum_lift s = some j) (ho : ∀ j, base_tag_true st op true j ↔ ∃ s, group_span_via_action s =
      some j)
    (hu : ∀ s s' j, pointwise_sum_lift s = some j → pointwise_sum_lift s' = some j → s = s') (x : T → polynomial_function l) :
    set_indicator_representation e cd (fun s => (pointwise_sum_lift s).elim 0 (evaluate_component_dyadic_decoding e cd st op cn))
      (fun s k => (group_span_via_action s).elim 0 (evaluate_component_dyadic_decoding e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((group_span_via_action s).bind
        (state_join_map st)).elim 0 x) =
      ∑ w, of_submodule (∀ i, truncation_cone_approximation x (st i) (w i)) * ∏ c, op c w := by
  have hS := support_condition_equivalence e cd st op pointwise_sum_lift group_span_via_action ho x
  simp only [set_indicator_representation, of_submodule, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine (congrArg (Finset.sum · _) (?_ : _ = image (fun w J => (combined_selection e cd st op pointwise_sum_lift group_span_via_action (.inl J)).elim
    0 w)
    (filter (fun w => ∀ i, truncation_cone_approximation x (st i) (w i)) univ))).trans ((sum_image fun w hw w' hw' h =>
    funext fun i => ?_).trans (sum_congr rfl fun w hw =>
    product_over_sections_equals_product_over_operators e cd st op pointwise_sum_lift group_span_via_action hc h0 h hi hu ((hS w).1 (mem_filter.1 hw).2).1))
  · ext u; simp only [mem_filter, mem_univ, true_and, mem_image]
    refine (Iff.of_eq (congrArg (index_type_2 · _) (funext₂ fun J k => ?_))).trans
      ((option_embedding_sum_equiv derivation_valuation_transfer_from_hypotheses (combined_selection e cd st op pointwise_sum_lift group_span_via_action) _).trans ?_)
    · rcases J with ⟨s, r⟩ | s <;> simp only [combined_selection, Sum.elim_inl, Sum.elim_inr] <;>
        [cases pointwise_sum_lift s; cases group_span_via_action s] <;> simp [evaluate_component_dyadic_decoding, derivation_valuation_transfer_from_hypotheses]
    simp only [unmarked_iff_no_preimage e cd st op pointwise_sum_lift group_span_via_action hi ho]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, hS, funext_iff, eq_comm, and_assoc, and_comm,
      and_left_comm]
  by_cases hs : st i = none
  · rw [((hS w).1 (by simpa using hw)).1 i hs, ((hS w').1 (by simpa using hw')).1 i hs]
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    simpa [combined_selection, hs', select_index_from_sum] using congrFun h (s, 0)

end
end entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
