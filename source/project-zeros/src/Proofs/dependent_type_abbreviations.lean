module

public import Proofs.circuit_complexity_encoding_5

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev total_rank_sum (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev bool_prod_fin_succ2 (x : ℕ) := Bool × Fin (x + 2)
abbrev nested_sum_type_x (x : ℕ) := total_rank_sum x ⊕ bool_prod_fin_succ2 x
abbrev lie_ideal_dimension_bounds (x w : ℕ) := nested_sum_type_x x ⊕ total_rank_sum x × Fin w
abbrev conditional_gate_encoding (x w : ℕ) := Bool → (lie_ideal_dimension_bounds x w ⊕ (index_pair_type_circuit_complexity_encoding x w ⊕ approx_condition_A x w) ⊕ Bool × index_pair_type_circuit_complexity_encoding x w → F) → valuation_and_derivative_properties
abbrev indexed_product_type (J T : Type) (x w : ℕ) := (J × index_type_circuit_complexity_encoding_2 (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev dependent_function_type (J coproduct_type T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ coproduct_type) ⊕ J × index_pair_type_circuit_complexity_encoding c w) ⊕ indexed_product_type J T x w → F) → valuation_and_derivative_properties

variable {x w : ℕ} {J coproduct_type T L : Type} [Fintype J] [Fintype coproduct_type] [Fintype T] [Fintype L]
  (A : conditional_gate_encoding x w) (good_point_analytic_differentiability : dependent_function_type J coproduct_type T x w) (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w) (c : J → Bool ⊕ coproduct_type → F)

def bool_independent_t (t : Bool × L → F) : valuation_and_derivative_properties := of_submodule (∀ k, t (false, k) = t (true, k))
def indexed_c (b : J → F) (p : J × (Bool ⊕ coproduct_type)) : F :=
  p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def extended_field_element (u : J → lie_ideal_dimension_bounds x w → F) (o : Option (total_rank_sum x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r)))
      (c p.1 (.inl false)))
    (Function.extend cylinder_indicator (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def transform_state (c : Bool ⊕ coproduct_type → F) (u : lie_ideal_dimension_bounds x w → F) (σ : approx_condition_A x w → F)
    (y : index_pair_type_circuit_complexity_encoding x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) : valuation_and_derivative_properties :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * bool_independent_t t
  else of_submodule (u = 0 ∧ σ = 0) * bool_independent_t t
def application (m : J → nested_sum_type_x x → F) (σ : J → approx_condition_A x w → F) (κ : bool_prod_fin_succ2 x) (y : indexed_product_type J T x w → F) : valuation_and_derivative_properties :=
  good_point_analytic_differentiability κ.2 (Sum.elim (Sum.elim (indexed_c c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def swap_pair : J → J := (renaming_inv c).choose
def homogeneous_eval_membership_relation (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def nonzero_eval_subtype : Prop := ∀ b a m θ y σ t,
    A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ boolean_component_weight a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * boolean_component_weight a
def stable_under_renaming : Prop := ∀ u y t t',
  A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def activation_weight_constraint (act : F) (m : nested_sum_type_x x → F) : Prop :=
  (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  boolean_component_weight (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * boolean_component_weight fun r => m (.inl r)

lemma element_is_zero_or_one {a : F} : a ≠ 1 ↔ a = 0 := by
  revert a; decide
lemma involution_from_condition (h : mf_truncation c) : bounded_error_existence c (swap_pair c) := by
  exact (renaming_inv c).choose_spec h

variable {A c} {π : J → J}
lemma involution_properties_weighted_index_constructions_3 (h : bounded_error_existence c π) (j) :
    π (π j) = j ∧ (π j = j → homogeneous_eval_membership_relation c j) ∧ (π j ≠ j → (homogeneous_eval_membership_relation c (π j) ↔ ¬ homogeneous_eval_membership_relation c j)) := by
  refine ⟨(h j).1, fun e a => (((h j).2.2 a).1 (by rw [e])).elim, fun n => ?_⟩
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  simp only [homogeneous_eval_membership_relation, a1, ((m _).2 (.inr rfl)).2.1, true_implies]
  revert d; generalize c j (.inl false) = p, c (π j) (.inl false) = q; revert p q; decide
lemma involution_nonfixed_value_pattern (h : bounded_error_existence c π) {j} (n : π j ≠ j) (a : homogeneous_eval_membership_relation c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  exact ⟨a1, a a1, ((m _).2 (.inr rfl)).2.1, fun e => d (by rw [a a1, e])⟩
lemma involution_fixed_point_nonunit (h : bounded_error_existence c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := by
  exact fun a => ((h j).2.2 a).1 (by rw [n])
lemma preserves_unit_value_under_pi (h : bounded_error_existence c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 := by
  exact ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma invariant_family_equivalence (h : bounded_error_existence c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    mf_truncation (fun j k => indexed_c c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => indexed_c c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k := by
  refine h.comp_2 _ (fun i e => ?_) (fun _ => rfl) fun _ _ => Iff.rfl
  change b i = 1 at e
  exact ⟨by_contra fun n => by simp [(a i).1 n] at e, (a i).2.symm.trans e⟩
lemma invariance_via_pi_restriction (h : bounded_error_existence c π) (y : J → L → F) :
    (∀ i j, compatible_pair_circuit_complexity_encoding c i j → ∀ k, y i k = y j k) ↔
      ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k := by
  exact (h.comp_2 c (fun _ e => ⟨e, preserves_unit_value_under_pi h e⟩) (fun _ => rfl) fun _ _ => Iff.rfl).2 y

lemma support_function_set (h1 : nonzero_eval_subtype A) {c : Bool ⊕ coproduct_type → F} {u σ y t} (h : transform_state A c u σ y t ≠ 0) :
    activation_weight_constraint (c (.inl true)) (fun k => u (.inl k)) ∧
    (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  unfold transform_state at h
  split_ifs at h with h₁ h₂
  on_goal 3 =>
    obtain ⟨rfl, rfl⟩ := circuit_complexity_encoding.prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul h)
    simp [activation_weight_constraint, boolean_component_weight, wt, funext_iff]
  on_goal 2 => replace h := left_ne_zero_of_mul h
  all_goals
    rw [← Sum.elim_comp_inl_inr u, ← Sum.elim_comp_inl_inr (u ∘ _)] at h
    have S := h1 _ _ _ _ y σ t h
    exact ⟨⟨(absurd h₁ ·), S.2.2.1, S.2.2.2⟩, S.1, S.2.1⟩

lemma product_factorization_identity_weighted_index_constructions {u : J → lie_ideal_dimension_bounds x w → F} (z : ∀ j, activation_weight_constraint (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, well_typed_assignment (extended_field_element cylinder_indicator em c u o) = of_submodule (mf_truncation c ∧ ∀ j, u j = u (swap_pair c j)) := by
  have S := fun π (hI : bounded_error_existence c π) o
      (hm : ∀ r, o = some r → ∀ i, u i (.inl (.inl r)) = u (π i) (.inl (.inl r))) =>
    hI.comp_2 (V := Fin w) (fun j k => extended_field_element cylinder_indicator em c u o (j, .inl k)) (fun i a => by
      rcases o with _ | r
      exacts [⟨a, preserves_unit_value_under_pi hI a⟩, ⟨by_contra fun n => element_is_zero_or_one.2 (congrFun ((z i).1.1 n) (.inl r)) a,
        (hm r rfl i).symm.trans a⟩])
      (fun _ => rfl) fun i j => extend_injective_iff_circuit_complexity_encoding_3 cylinder_indicator (c i ∘ Sum.inr) (c j ∘ Sum.inr)
  simp only [well_typed_assignment, indicator_prod_eq_forall]
  refine prop_to_field_indicator_iff ⟨fun H => ?_, fun ⟨boolean_component_weight, hu⟩ o => ?_⟩
  · have boolean_component_weight : mf_truncation c := by simpa [mf_truncation, compatible_pair_circuit_complexity_encoding, extended_field_element, extend_injective_iff_circuit_complexity_encoding_3] using (H none).1
    have hI := involution_from_condition c            boolean_component_weight
    have hm : ∀ j k, u j (.inl k) = u (swap_pair c j) (.inl k) := fun j k => by
      by_cases a : c j (.inl true) = 1
      · exact (extend_injective_iff_circuit_complexity_encoding_3 em (u j ∘ Sum.inl) (u (swap_pair c j) ∘ Sum.inl)).1
          (((S _ hI none fun _ => nofun).2 _).1 (H none).2 j a) k
      · rw [(hI j).2.1 a]
    refine ⟨boolean_component_weight, fun j => funext ?_⟩
    rintro (k | ⟨r, i⟩)
    · exact hm j k
    by_cases b : u j (.inl (.inl r)) = 1
    · exact ((S _ hI _ fun _ e i => by cases e; exact hm i _).2 _).1 (H (some r)).2 j b i
    · rw [(z j).2 r i (element_is_zero_or_one.1 b), (z _).2 r i (element_is_zero_or_one.1 (by rwa [hm] at b))]
  · have T := S _ (involution_from_condition c boolean_component_weight) o fun _ _ i => congrFun (hu i) _
    exact ⟨T.1, (T.2 _).2 fun i _ k => by simp [extended_field_element, hu i]⟩

lemma invariance_with_parameterized_family (h : bounded_error_existence c π) {m : J → nested_sum_type_x x → F} (z : ∀ j, activation_weight_constraint (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (π j))
    (κ : bool_prod_fin_succ2 x) : mf_truncation (fun j k => indexed_c c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => indexed_c c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k := by
  exact invariant_family_equivalence h fun j => ⟨fun n => by simp [(z j).1 n], congrFun (e j) _⟩

lemma sigma_invariance_equivalence (h : bounded_error_existence c π) {m : J → nested_sum_type_x x → F} {σ : J → approx_condition_A x w → F}
    (z : ∀ j, activation_weight_constraint (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔
    ∀ κ : bool_prod_fin_succ2 x, ∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => indexed_c c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  refine ⟨fun H κ => ((invariance_with_parameterized_family h z e κ).2 _).2 fun i _ k => congrFun (H i) _,
    fun H j => funext fun ⟨b, c, k⟩ => ?_⟩
  by_cases a : m j (.inr (b, c)) = 1
  · exact ((invariance_with_parameterized_family h z e (b, c)).2 _).1 (H (b, c)) j a k
  · rw [z' j b c k (element_is_zero_or_one.1 a), z' _ b c k (element_is_zero_or_one.1 (by rwa [e j] at a))]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
