module

public import Proofs.multilinear_satisfying_assignment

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
    (u : Fin (a + 1) → boolean_formula l) : product_construction_with_shift e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma existence_of_encoding_data (Λ : Type) (f : (Λ → boolean_formula l) → nnreal_weighted_index) :
    ∃ (perm_cond_hyp : Fin index_degree → F) (sh : Fin (a + 1) × Fin l → F) (and_of_pred : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.good_point_structure_auxiliary_data_good_points Λ f → ∀ w, f w = product_construction_with_shift e cd perm_cond_hyp sh fun r => (and_of_pred r).elim 0 w := by
  by_cases h : 𝓜.good_point_structure_auxiliary_data_good_points Λ f
  swap
  · exact ⟨0, 0, fun _ => none, fun _ h' => absurd h' h⟩
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨cd k, fun p => Function.extend (e k) sh 0 p.1 p.2, Function.extend (e k) arg fun _ => none,
    fun hc _ w => ?_⟩
  rw [product_construction_with_shift, Fintype.prod_eq_single k fun k' hk => ite_eq_right fun q => hk (hc q).symm, ite_eq_left rfl, h]
  simp only [(e k).injective.extend_apply]

def extract_cd_coefficients {Λ : Type} (f : (Λ → boolean_formula l) → nnreal_weighted_index) : Fin index_degree → F := (existence_of_encoding_data e cd Λ f).choose
def extract_sh_data {Λ : Type} (f : (Λ → boolean_formula l) → nnreal_weighted_index) : Fin (a + 1) × Fin l → F := (existence_of_encoding_data e cd Λ f).choose_spec.choose
def extract_option_map {Λ : Type} (f : (Λ → boolean_formula l) → nnreal_weighted_index) : Fin (a + 1) → Option Λ :=
  (existence_of_encoding_data e cd Λ f).choose_spec.choose_spec.choose
lemma factorization_via_extracted_data {Λ : Type} {f : (Λ → boolean_formula l) → nnreal_weighted_index} (hc : cd.Injective) (h : 𝓜.good_point_structure_auxiliary_data_good_points Λ f) (w : Λ → boolean_formula l) :
    f w = product_construction_with_shift e cd (extract_cd_coefficients e cd f) (extract_sh_data e cd f) fun r => (extract_option_map e cd f r).elim 0 w :=
  (existence_of_encoding_data e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → boolean_formula l) → nnreal_weighted_index)

def state_join_map : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def base_tag_true (b : Bool) (j : C ⊕ Λ) : Prop := cond b (state_join_map st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def select_index_from_sum (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (extract_option_map e cd (op c) r).map st = some none then none else extract_option_map e cd (op c) r) some
def evaluate_component_dyadic_decoding (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : index_type_sum_product index_degree l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => extract_cd_coefficients e cd (op c)) 0) (Sum.elim (j.elim (fun c => extract_sh_data e cd (op c)) 0)
    fun p => cn (select_index_from_sum e cd st op j p.1) p.2)

lemma select_index_avoids_none {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : base_tag_true st op b j) (r : Fin (a + 1)) :
    select_index_from_sum e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [select_index_from_sum, Sum.elim_inl]
    split_ifs with q
    · simp
    · intro d
      simp [d, hi] at q
  · rintro ⟨⟩
    cases b <;> simp [base_tag_true, state_join_map, hi] at hj

lemma product_formula_inl {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.good_point_structure_auxiliary_data_good_points Λ (op c)) {w : Λ → boolean_formula l}
    (hw : ∀ i, st i = none → w i = 0) :
    product_construction_with_shift e cd (fun k => evaluate_component_dyadic_decoding e cd st op cn (.inl c) (.inl k)) (fun k => evaluate_component_dyadic_decoding e cd st op cn (.inl c) (.inr (.inl k)))
      (fun r => (select_index_from_sum e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [factorization_via_extracted_data e cd hc h]
  refine congrArg (product_construction_with_shift e cd _ _) (funext fun r => ?_)
  simp only [select_index_from_sum, Sum.elim_inl]
  split_ifs with d
  · obtain ⟨i, hi, hs⟩ := Option.map_eq_some_iff.1 d
    rw [hi]
    exact (hw i hs).symm
  · rfl

variable {index_type_c sort_tag : Type} [Fintype index_type_c] [Fintype sort_tag] (pointwise_sum_lift : index_type_c → Option (C ⊕ Λ)) (group_span_via_action : sort_tag → Option (C ⊕ Λ))

def combined_selection : index_type_c × Fin (a + 1) ⊕ sort_tag → Option Λ :=
  Sum.elim (fun j => (pointwise_sum_lift j.1).bind (select_index_from_sum e cd st op · j.2)) fun s => (group_span_via_action s).bind (select_index_from_sum e cd st op · 0)

lemma combined_selection_avoids_none_iff (hi : ∀ j, base_tag_true st op false j ↔ ∃ s, pointwise_sum_lift s = some j) (ho : ∀ j, base_tag_true st op true j ↔ ∃ s, group_span_via_action s = some j)
    (i : Λ) : (∀ j, combined_selection e cd st op pointwise_sum_lift group_span_via_action j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun H => ?_⟩
  · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [combined_selection, hs, select_index_from_sum])
  · rintro (⟨s, r⟩ | s) H' <;> obtain ⟨j, hj, hn⟩ := Option.bind_eq_some_iff.1 H'
    · exact select_index_avoids_none e cd st op H ((hi j).2 ⟨_, hj⟩) _ hn
    · exact select_index_avoids_none e cd st op H ((ho j).2 ⟨_, hj⟩) _ hn

lemma product_over_sections [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.good_point_structure_auxiliary_data_good_points Λ (op c)) (hi : ∀ j, base_tag_true st op false j ↔ ∃ s, pointwise_sum_lift s = some j)
    (hu : ∀ s s' j, pointwise_sum_lift s = some j → pointwise_sum_lift s' = some j → s = s') {w : Λ → boolean_formula l} (hw : ∀ i, st i = none → w i = 0) :
    ∏ s, product_construction_with_shift e cd (fun k => (pointwise_sum_lift s).elim 0 (evaluate_component_dyadic_decoding e cd st op cn) (.inl k))
      (fun k => (pointwise_sum_lift s).elim 0 (evaluate_component_dyadic_decoding e cd st op cn) (.inr (.inl k)))
      (fun r => (combined_selection e cd st op pointwise_sum_lift group_span_via_action (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  refine (prod_congr rfl fun s _ => ?_).trans ((prod_option_elim_eq_prod pointwise_sum_lift (Sum.elim (op · w) 1) ?_).trans (by simp))
  · simp only [combined_selection, Sum.elim_inl]
    rcases hs : pointwise_sum_lift s with _ | c | i
    · exact base_case_evaluation_dyadic_decoding e h0 _ _
    · exact product_formula_inl e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
    · exact base_case_evaluation_dyadic_decoding e h0 _ _
  · rintro (c | i) hc
    · obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun d => hc (congrFun d w)
      exact ⟨s, hs, fun t ht => hu _ _ _ ht hs⟩
    · exact absurd rfl hc

lemma valuation_condition_equivalence_dyadic_decoding (ho : ∀ j, base_tag_true st op true j ↔ ∃ s, group_span_via_action s = some j) (x : T → boolean_formula l) (w : Λ → boolean_formula l) :
    (∀ i, truncation_cone_approximation x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((group_span_via_action s).bind (state_join_map st)).elim 0 x = (combined_selection e cd st op pointwise_sum_lift group_span_via_action (.inr s)).elim 0 w := by
  refine ⟨fun H => ⟨fun i hi => by simpa [hi, truncation_cone_approximation] using H i, fun s => ?_⟩, fun H i => ?_⟩
  · rcases hs : group_span_via_action s with _ | c | i
    · simp [combined_selection, hs]
    · simpa [base_tag_true, state_join_map] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩
      have h2 := H i
      rcases d : st i with _ | _ | _ <;> simp_all [base_tag_true, state_join_map, truncation_cone_approximation, combined_selection, select_index_from_sum]
  · rcases d : st i with _ | _ | u
    · exact H.1 i d
    · trivial
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [base_tag_true, state_join_map, d])
      simpa [combined_selection, hs, state_join_map, d, select_index_from_sum, truncation_cone_approximation, eq_comm] using H.2 s

lemma sum_expansion_with_valuation [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (derivation_valuation_transfer_from_hypotheses : cn none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.good_point_structure_auxiliary_data_good_points Λ (op c))
    (hi : ∀ j, base_tag_true st op false j ↔ ∃ s, pointwise_sum_lift s = some j) (ho : ∀ j, base_tag_true st op true j ↔ ∃ s, group_span_via_action s = some j)
    (hu : ∀ s s' j, pointwise_sum_lift s = some j → pointwise_sum_lift s' = some j → s = s') (x : T → boolean_formula l) :
    set_indicator_representation e cd (fun s => (pointwise_sum_lift s).elim 0 (evaluate_component_dyadic_decoding e cd st op cn))
      (fun s k => (group_span_via_action s).elim 0 (evaluate_component_dyadic_decoding e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((group_span_via_action s).bind (state_join_map st)).elim 0 x) =
      ∑ w, ite_one_zero (∀ i, truncation_cone_approximation x (st i) (w i)) * ∏ c, op c w := by
  have e1 : ∀ (o : Option (C ⊕ Λ)) r, (fun k => o.elim 0 (evaluate_component_dyadic_decoding e cd st op cn) (.inr (.inr (r, k)))) =
      cn (o.bind (select_index_from_sum e cd st op · r)) := by
    rintro (_ | _) _
    · exact derivation_valuation_transfer_from_hypotheses.symm
    · rfl
  have e2 : Sum.elim (fun (j : index_type_c × _) k => (pointwise_sum_lift j.1).elim 0 (evaluate_component_dyadic_decoding e cd st op cn) (.inr (.inr (j.2, k))))
      (fun s k => (group_span_via_action s).elim 0 (evaluate_component_dyadic_decoding e cd st op cn) (.inr (.inr (0, k)))) =
      fun j => cn (combined_selection e cd st op pointwise_sum_lift group_span_via_action j) := by
    ext1 (_ | _) <;> exact e1 ..
  rw [set_indicator_representation, e2]
  simp only [injective_pairing_factorization derivation_valuation_transfer_from_hypotheses, combined_selection_avoids_none_iff e cd st op pointwise_sum_lift group_span_via_action hi ho]
  simp only [valuation_condition_equivalence_dyadic_decoding e cd st op pointwise_sum_lift group_span_via_action ho, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine (sum_bijection_preservation (fun w j => (combined_selection e cd st op pointwise_sum_lift group_span_via_action (.inl j)).elim 0 w)
    (fun w H => ⟨⟨w, H.1, fun _ => rfl, H.2⟩, product_over_sections e cd st op pointwise_sum_lift group_span_via_action hc h0 h hi hu H.1⟩)
    (fun w w' H H' d => funext fun i => ?_) fun u ⟨w, h1, h2, h3⟩ => ?_).symm
  · by_cases hs : st i = none
    · rw [H.1 i hs, H'.1 i hs]
    · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
      simpa [combined_selection, hs, select_index_from_sum] using congrFun d (s, 0)
  · cases funext h2
    exact ⟨w, ⟨h1, h3⟩, rfl⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
