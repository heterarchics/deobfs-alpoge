module

public import Proofs.step_function_cross_distance
import Proofs.step_function_decay
import Proofs.step_function_threshold_decay

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem step_indicator_half_line (c : ℝ) : step_function_props (L := L) fun a => if a ≤ c then ⊤ else ⊥ := decay_step_function.step_indicator_half_line c
def const (c : ℝ) : step_function_structure_entropy_decomposition_determinant L := of_fintype_sum (fun a => if a ≤ c then ⊤ else ⊥) (step_indicator_half_line c)
theorem step_three_piece (S : L) : step_function_props fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  decay_step_function.step_three_piece S
def is_unit_of_is_unit_submodule (S : L) : step_function_structure_entropy_decomposition_determinant L := of_fintype_sum (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (step_three_piece S)
theorem shift_step_valid (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : step_function_props fun a => x.step (a - c) := decay_step_function.shift_step_valid x c
def is_unit_translation (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : step_function_structure_entropy_decomposition_determinant L := of_fintype_sum (fun a => x.step (a - c)) (shift_step_valid x c)
theorem scale_step_is_monotone (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => if t = 0 then (const 0 : step_function_structure_entropy_decomposition_determinant L).step a else x.step (a / t) := by
  by_cases ht : t = 0
  · simpa only [ht, ite_true] using (const 0 : step_function_structure_entropy_decomposition_determinant L).step_props_of_structure
  · simpa only [ht, ite_false] using decay_step_function.step_scaling_decay_step_function_2 x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
def loc_scale (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L :=
  of_fintype_sum (fun a => if t = 0 then (const 0 : step_function_structure_entropy_decomposition_determinant L).step a else x.step (a / t)) (scale_step_is_monotone t x)
theorem truncate_step_is_monotone (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := decay_step_function.truncate_step_is_monotone A x
def is_unit_dilation (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L :=
  of_fintype_sum (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (truncate_step_is_monotone A x)
theorem step_rounding (δ θ : ℝ) (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  decay_step_function.step_rounding θ hδ x
def is_unit_modulation (δ θ : ℝ) (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L :=
  of_fintype_sum (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (step_rounding δ θ hδ x)
theorem map_step_value_preserving_is_monotone {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => f (x.step a) :=
  decay_step_function.map_step_lipschitz_is_monotone f.mono (C := 1) (fun a b _ => by rw [boolean_component_weight, boolean_component_weight, one_mul]) ht
    (valued_complete_lattice.val_nonpos_eq_bot (by rw [boolean_component_weight, valued_complete_lattice.val_bot])) x
def ball_map {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_structure_entropy_decomposition_determinant L' := of_fintype_sum (fun a => f (x.step a)) (map_step_value_preserving_is_monotone f boolean_component_weight ht x)
theorem map_step_lipschitz_is_monotone {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (C : ℝ)
    (boolean_component_weight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => f (x.step a) := decay_step_function.map_step_lipschitz_is_monotone f.mono boolean_component_weight ht hb x
def map_step_lipschitz {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (C : ℝ)
    (boolean_component_weight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_structure_entropy_decomposition_determinant L' := of_fintype_sum (fun a => f (x.step a)) (map_step_lipschitz_is_monotone f C boolean_component_weight ht hb x)
theorem step_convolution (x y : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := decay_step_function.step_convolution x y
def eval_finset_sum_valuation_height_bounds_5 (x y : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L := of_fintype_sum (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (step_convolution x y)
structure chain_threshold_structure (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  function_growth_bounds : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem compose_step_is_monotone {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.function_growth_bounds.elim fun _ hC => decay_step_function.compose_step_is_monotone h.mono hC x
def comp (φ : ℝ → ℝ) (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L := of_fintype_sum (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (compose_step_is_monotone h x)
theorem step_finite_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    step_function_props fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := decay_step_function.step_finite_sup s S β h
def merge_two_families {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : step_function_structure_entropy_decomposition_determinant L :=
  of_fintype_sum (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (step_finite_sup s S β h)
theorem step_sup_satisfies_property (x y : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => x.step a ⊔ y.step a := decay_step_function.step_sup_satisfies_property x y
theorem step_inf_satisfies_property (x y : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => x.step a ⊓ y.step a := decay_step_function.step_inf_satisfies_property x y
instance : Lattice (step_function_structure_entropy_decomposition_determinant L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := of_fintype_sum _ (step_sup_satisfies_property x y)
  inf x y := of_fintype_sum _ (step_inf_satisfies_property x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def matrix_mod_hom (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem clamp_lipschitz_bound (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (matrix_mod_hom b a S) - val (matrix_mod_hom b a T) ≤ 1 * (val S - val T) := by
  have realized_L_lipschitz := (valued_lattice.dist_sup_le_dist (T ⊓ a) (S ⊓ a) b).trans (valued_lattice.dist_inf_le_dist T S a)
  rw [valued_lattice.dist_eq_rank_sub h, valued_lattice.dist_eq_rank_sub (sup_le_sup_right (inf_le_inf_right a h) b)] at realized_L_lipschitz
  change val (S ⊓ a ⊔ b) - val b - (val (T ⊓ a ⊔ b) - val b) ≤ _
  linarith
def project_x (b a : L) [h : Fact (b ≤ a)] (x : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant (Set.Icc b a) :=
  map_step_lipschitz (matrix_mod_hom b a) 1 (clamp_lipschitz_bound b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem const_step_eq_ite (c a : ℝ) : (const c : step_function_structure_entropy_decomposition_determinant L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem indicator_step_eq_ite (S : L) (a : ℝ) : (is_unit_of_is_unit_submodule S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem shift_step_eq_translate (x : step_function_structure_entropy_decomposition_determinant L) (c a : ℝ) : (x.is_unit_translation c).step a = x.step (a - c) := rfl
theorem scale_step_eq_div (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (loc_scale t x).step a = if t = 0 then (const 0 : step_function_structure_entropy_decomposition_determinant L).step a else x.step (a / t) := rfl
theorem scale_step_nonzero_eq_div {t : ℝ≥0} (ht : t ≠ 0) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : (loc_scale t x).step a = x.step (a / t) :=
  ite_eq_right ht
theorem restrict_step_eq_ite (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (is_unit_dilation A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem ceil_shift_step_eq (δ θ : ℝ) (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (is_unit_modulation δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem map_step_eq_apply {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight) (ht) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (ball_map f boolean_component_weight ht x).step a = f (x.step a) := rfl
theorem const_step_eq_top_le {c a : ℝ} (h : a ≤ c) : (const c : step_function_structure_entropy_decomposition_determinant L).step a = ⊤ := ite_eq_left h
theorem const_step_eq_bot_gt {c a : ℝ} (h : c < a) : (const c : step_function_structure_entropy_decomposition_determinant L).step a = ⊥ := ite_eq_right h.not_ge
theorem scaling_step_eq_top_nonpos (S : L) {a : ℝ} (h : a ≤ 0) : (is_unit_of_is_unit_submodule S).step a = ⊤ := ite_eq_left h
theorem scaling_step_eq_self_unit (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (is_unit_of_is_unit_submodule S).step a = S := by
  rw [indicator_step_eq_ite, ite_eq_right h₀.not_ge, ite_eq_left h₁]
theorem scaling_step_eq_bot_gt_one (S : L) {a : ℝ} (h : 1 < a) : (is_unit_of_is_unit_submodule S).step a = ⊥ := by
  rw [indicator_step_eq_ite, ite_eq_right (by linarith), ite_eq_right h.not_ge]
@[simp] theorem shift_zero_eq_id_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) : x.is_unit_translation 0 = x := by ext a; simp
theorem shift_add_compose_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) (c d : ℝ) : (x.is_unit_translation c).is_unit_translation d = x.is_unit_translation (c + d) := by
  ext a; simp only [shift_step_eq_translate]; congr 1; ring
@[simp] theorem monotone_map_commutes_step {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (C boolean_component_weight ht hb) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (map_step_lipschitz f C boolean_component_weight ht hb x).step a = f (x.step a) := rfl
theorem sum_decomposition_fintype (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    (eval_finset_sum_valuation_height_bounds_5 x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem comp_step_formula (φ : ℝ → ℝ) (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem sup_of_le_step_formula {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (merge_two_families s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem sup_step_distrib (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem inf_step_distrib (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem interval_map_step_formula (b a : L) [Fact (b ≤ a)] (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : ((project_x b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem eq_of_step_eq_on_dense {x y : step_function_structure_entropy_decomposition_determinant L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) : x = y :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => le_antisymm (decay_step_function.step_inequality_dense_extension hD (fun b hb => (h b hb).le) a)
    (decay_step_function.step_inequality_dense_extension hD (fun b hb => (h b hb).ge) a))
theorem le_of_step_le_on_dense {x y : step_function_structure_entropy_decomposition_determinant L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) : x ≤ y :=
  decay_step_function.step_inequality_dense_extension hD h
theorem step_range_finite_decomposition {x : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  decay_step_function.step_range_finite_decomposition hx
section h_section_7
variable {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include boolean_component_weight in
theorem map_bot_is_bot_orthogonal_pair_lattice_steps : f ⊥ = ⊥ := valued_complete_lattice.val_nonpos_eq_bot (by rw [boolean_component_weight, valued_complete_lattice.val_bot])
theorem map_const_is_const (c : ℝ) : ball_map f boolean_component_weight ht (const c) = const c := by
  ext a; simp only [map_step_eq_apply, const_step_eq_ite, apply_ite f, ht, map_bot_is_bot_orthogonal_pair_lattice_steps f boolean_component_weight]
theorem map_commutes_with_orthogonal_pair_lattice_steps_2 (S : L) : ball_map f boolean_component_weight ht (is_unit_of_is_unit_submodule S) = is_unit_of_is_unit_submodule (f S) := by
  ext a; simp only [map_step_eq_apply, indicator_step_eq_ite, apply_ite f, ht, map_bot_is_bot_orthogonal_pair_lattice_steps f boolean_component_weight]
theorem map_commutes_with_orthogonal_pair_lattice_steps_3 (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : ball_map f boolean_component_weight ht (loc_scale t x) = loc_scale t (ball_map f boolean_component_weight ht x) := by
  ext a; simp only [map_step_eq_apply, scale_step_eq_div, const_step_eq_ite, apply_ite f, ht, map_bot_is_bot_orthogonal_pair_lattice_steps f boolean_component_weight]
theorem map_commutes_with_orthogonal_pair_lattice_steps_4 (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : ball_map f boolean_component_weight ht (is_unit_dilation A x) = is_unit_dilation A (ball_map f boolean_component_weight ht x) := by
  ext a; simp only [map_step_eq_apply, restrict_step_eq_ite, apply_ite f, ht, map_bot_is_bot_orthogonal_pair_lattice_steps f boolean_component_weight]
end h_section_7
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
