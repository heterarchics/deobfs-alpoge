import Proofs.indexed_element_weight_transfer
import Proofs.adjugate_matrix_surjective

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem zero_eq_id (Z : seminorm_structure dep → indexed_integer_family_abbrev) : apply_group_element_at_index dep (0 : ι → integer_sequences) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [apply_group_element_at_index]

def partial_update_def_transference_main (s : Finset (partition_block dep)) (y : ι → integer_sequences) (Z : seminorm_structure dep → indexed_integer_family_abbrev) : seminorm_structure dep → indexed_integer_family_abbrev
  | (β, false) => if β ∈ s then Z (β, false) + y (partition_block.b_matrix_equality_from_gamma β) • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem partial_update_empty_eq_id (y : ι → integer_sequences) (Z : seminorm_structure dep → indexed_integer_family_abbrev) : partial_update_def_transference_main ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partial_update_def_transference_main]

theorem partial_update_univ_eq (y : ι → integer_sequences) (Z : seminorm_structure dep → indexed_integer_family_abbrev) : partial_update_def_transference_main Finset.univ y Z = apply_group_element_at_index dep y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partial_update_def_transference_main, apply_group_element_at_index]

theorem insert_step_decomposition {s : Finset (partition_block dep)} {β : partition_block dep} (hβ : β ∉ s) (y : ι → integer_sequences) (Z : seminorm_structure dep → indexed_integer_family_abbrev) :
    partial_update_def_transference_main (insert β s) y Z = row_update_decay.apply_equiv_x (β, false) (β, true) (y (partition_block.b_matrix_equality_from_gamma β)) (partial_update_def_transference_main s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [partial_update_def_transference_main, row_update_decay.apply_equiv_x, hγ, hβ]
    · simp [partial_update_def_transference_main, row_update_decay.apply_equiv_x, hγ]
  · simp [partial_update_def_transference_main, row_update_decay.apply_equiv_x]

theorem induction_on_update {P : (seminorm_structure dep → indexed_integer_family_abbrev) → Prop} {y : ι → integer_sequences} {Z : seminorm_structure dep → indexed_integer_family_abbrev} (base : P Z)
    (step : ∀ V β, P V → P (row_update_decay.apply_equiv_x (β, false) (β, true) (y (partition_block.b_matrix_equality_from_gamma β)) V)) : P (apply_group_element_at_index dep y Z) := by
  rw [← partial_update_univ_eq]
  induction (Finset.univ : Finset (partition_block dep)) using Finset.induction_on with
  | empty => rwa [partial_update_empty_eq_id]
  | insert β s hβ ih => exact insert_step_decomposition hβ y Z ▸ step _ β ih

def graded_piece_linear_map {A : Type} [CommRing A] (y : ι → A) : (seminorm_structure dep → A) →+ (seminorm_structure dep → A) where
  toFun := apply_group_element_at_index dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [apply_group_element_at_index]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [apply_group_element_at_index, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem is_surjective_x {A : Type} [CommRing A] (y : ι → A) : Function.Surjective (graded_piece_linear_map (dep := dep) y) := fun v =>
  ⟨apply_group_element_at_index dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [graded_piece_linear_map, apply_group_element_at_index]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem indexed_element_degree_bounded_by_n (hd : ∀ l, dep l ≤ n) (β : partition_block dep) : partition_block.snd_2 β < n := lt_of_lt_of_le β.2 (hd _)

def to_fin_n (hd : ∀ l, dep l ≤ n) (β : partition_block dep) : Fin n := ⟨partition_block.snd_2 β, indexed_element_degree_bounded_by_n hd β⟩

def select_nnreal (s t : partition_block dep → ℝ≥0) (α : seminorm_structure dep) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem wt_equals_composition (hd : ∀ l, dep l ≤ n) (s t : partition_block dep → ℝ≥0) :
    wt dep (n := n) s t = indicator_offset_lift (fun α => to_fin_n hd α.1) (select_nnreal s t) := by
  funext q
  simp [wt, indicator_offset_lift, character_existence_on_fiber, to_fin_n, select_nnreal, Fin.ext_iff]

theorem wt_at_false_tag (hd : ∀ l, dep l ≤ n) (s t : partition_block dep → ℝ≥0) (β : partition_block dep) (j : Fin n) :
    wt dep s t ((β, false), j) = character_existence_on_fiber (to_fin_n hd β) (s β) j := by
  simp [wt_equals_composition hd, indicator_offset_lift, select_nnreal]

theorem wt_at_true_tag (hd : ∀ l, dep l ≤ n) (s t : partition_block dep → ℝ≥0) (β : partition_block dep) (j : Fin n) :
    wt dep s t ((β, true), j) = character_existence_on_fiber (to_fin_n hd β) (t β) j := by
  simp [wt_equals_composition hd, indicator_offset_lift, select_nnreal]

theorem weight_mult_additive (s s' t t' : partition_block dep → ℝ≥0) : wt dep (n := n) (s + s') (t + t') = wt dep s t + wt dep s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem wt_smul_transference_main (ξ : ℝ≥0) (s t : partition_block dep → ℝ≥0) : wt dep (n := n) (ξ • s) (ξ • t) = ξ • wt dep s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem wt_eq_zero_iff_transference_main (hd : ∀ l, dep l ≤ n) {s t : partition_block dep → ℝ≥0} : wt dep (n := n) s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [wt_at_false_tag hd, character_existence_on_fiber] using congrFun h ((β, false), to_fin_n hd β)
  · simpa [wt_at_true_tag hd, character_existence_on_fiber] using congrFun h ((β, true), to_fin_n hd β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

def unit_degree_element (ϖ : ι) (h1 : dep ϖ = 1) : partition_block dep := ⟨(ϖ, 0), show 0 < dep ϖ by omega⟩

theorem unit_degree_element_unique {ϖ : ι} (h1 : dep ϖ = 1) {β : partition_block dep} : partition_block.b_matrix_equality_from_gamma β = ϖ ↔ β = unit_degree_element ϖ h1 := by
  obtain ⟨⟨l, j⟩, hj⟩ := β
  change l = ϖ ↔ _
  constructor
  · rintro rfl
    have hj' : j < dep l := hj
    have : j = 0 := by omega
    subst this
    rfl
  · intro e
    exact congrArg (fun b : partition_block dep => b.1.1) e

theorem wt_one_eq_degree (hd : ∀ l, dep l ≤ n) {ϖ : ι} (h1 : dep ϖ = 1) {s : partition_block dep → ℝ≥0}
    (hs : ∀ β, s β = if partition_block.b_matrix_equality_from_gamma β = ϖ then 1 else 0) :
    wt dep (n := n) s 0 = fun p => if p.1 = (unit_degree_element ϖ h1, false) then character_existence_on_fiber (to_fin_n hd (unit_degree_element ϖ h1)) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = unit_degree_element ϖ h1 <;> simp [wt_at_false_tag hd, hs, unit_degree_element_unique h1, hβ, character_existence_on_fiber]
  · simp [wt]

end Weights

theorem scaled_element_is_small {R : ultrafilter_growth_data} {X : indexed_integer_family_abbrev} (h : R.equidistribution_bound_probabilistic_independence_bounds X R.log_J_squared) {u : integer_sequences} (hu : R.subexponential_growth_ultrafilter_limit_independence u)
    (h0 : R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (max 1 |(u i : ℝ)|)) = 0) : R.choice_admissibility (u • X) := fun ε hε => by
  refine row_update_decay.bounded_scalar_preserves_relation h.congr_ae_exp _ ?_
  filter_upwards [module_map_teichmuller.adjugate_partial_update.exp_bound_from_log_ratio (module_map_teichmuller.adjugate_partial_update.log_abs_u_over_J_tendsto_limit_adjugate_partial_update_3 hu) (h0.trans_lt hε),
    ultrafilter_growth_data.tendsto_R_J_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) left_kernel_of_one_minus_eps

end bounded_height_framework.G
