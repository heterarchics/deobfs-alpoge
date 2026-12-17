module

public import Proofs.step_function_distance
import Proofs.step_function_decay
import Proofs.step_function_threshold

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem step_indicator_decay_step_function (c : ℝ) : step_function_props (L := L) fun a => if a ≤ c then ⊤ else ⊥ :=
  decay_step_function.step_indicator_decay_step_function c
def const (c : ℝ) : step_function_structure_entropy_decomposition_determinant L := of_exists_and_bound (fun a => if a ≤ c then ⊤ else ⊥) (step_indicator_decay_step_function c)
theorem windowed_step (S : L) : step_function_props fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  decay_step_function.windowed_step S
def lift_equiv (S : L) : step_function_structure_entropy_decomposition_determinant L := of_exists_and_bound (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (windowed_step S)
theorem step_translation_decay_step_function_3 (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : step_function_props fun a => x.step (a - c) :=
  decay_step_function.step_translation_decay_step_function_3 x c
def translate_step (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : step_function_structure_entropy_decomposition_determinant L := of_exists_and_bound (fun a => x.step (a - c)) (step_translation_decay_step_function_3 x c)
theorem step_function_scaling (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => if t = 0 then (const 0 : step_function_structure_entropy_decomposition_determinant L).step a else x.step (a / t) := by
  by_cases h : t = 0
  · simpa only [if_pos h] using (const 0 : step_function_structure_entropy_decomposition_determinant L).step_preserves_path_property
  · simpa only [if_neg h] using
      decay_step_function.step_scaling_decay_step_function_3 x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h))
def scaling (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L :=
  of_exists_and_bound (fun a => if t = 0 then (const 0 : step_function_structure_entropy_decomposition_determinant L).step a else x.step (a / t)) (step_function_scaling t x)
theorem step_function_truncation (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ :=
  decay_step_function.step_function_truncation A x
def is_rat_trunc (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L :=
  of_exists_and_bound (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (step_function_truncation A x)
theorem step_ceil_affine (δ θ : ℝ) (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  decay_step_function.step_ceil_affine θ hδ x
def quantize_step (δ θ : ℝ) (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L :=
  of_exists_and_bound (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (step_ceil_affine δ θ hδ x)
private theorem val_preserving_map_sends_bot_to_bot {L' : Type*} [valued_complete_lattice L'] {f : L →o L'} (boolean_component_weight : ∀ a, val (f a) = val a) :
    f ⊥ = ⊥ :=
  valued_complete_lattice.nonpositive_implies_bot ((boolean_component_weight ⊥).trans_le valued_complete_lattice.val_bot.le)
theorem map_preserves_step_condition {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => f (x.step a) :=
  decay_step_function.lipschitz_map_preserves_step_condition f.monotone (C := 1) (fun a b _ => by simp [boolean_component_weight]) ht
    (val_preserving_map_sends_bot_to_bot boolean_component_weight) x
def map_step_function {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L' := of_exists_and_bound (fun a => f (x.step a)) (map_preserves_step_condition f boolean_component_weight ht x)
theorem lipschitz_map_preserves_step_condition {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (C : ℝ)
    (boolean_component_weight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => f (x.step a) :=
  decay_step_function.lipschitz_map_preserves_step_condition f.monotone boolean_component_weight ht hb x
def lipschitz_map_step_function {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (C : ℝ)
    (boolean_component_weight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_structure_entropy_decomposition_determinant L' := of_exists_and_bound (fun a => f (x.step a)) (lipschitz_map_preserves_step_condition f C boolean_component_weight ht hb x)
theorem step_convolution_sup_inf (x y : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) :=
  decay_step_function.step_convolution_sup_inf x y
def height_sum_le_bounded_arithmetic_instances_3 (x y : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L :=
  of_exists_and_bound (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (step_convolution_sup_inf x y)
structure chain_threshold_structure (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  function_growth_bounds : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem compose_step_condition {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.function_growth_bounds.elim fun _ hC => decay_step_function.compose_step_condition h.mono hC x
def comp (φ : ℝ → ℝ) (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L :=
  of_exists_and_bound (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (compose_step_condition h x)
theorem shifted_family_is_valid {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    step_function_props fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i :=
  decay_step_function.shifted_family_is_valid s S β h
def min_add_x {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : step_function_structure_entropy_decomposition_determinant L :=
  of_exists_and_bound (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (shifted_family_is_valid s S β h)
theorem step_sup_decay_step_function_3 (x y : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => x.step a ⊔ y.step a :=
  decay_step_function.step_sup_decay_step_function_3 x y
theorem step_inf_decay_step_function_3 (x y : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => x.step a ⊓ y.step a :=
  decay_step_function.step_inf_decay_step_function_3 x y
instance : Lattice (step_function_structure_entropy_decomposition_determinant L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := of_exists_and_bound _ (step_sup_decay_step_function_3 x y)
  inf x y := of_exists_and_bound _ (step_inf_decay_step_function_3 x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def matrix_mod_hom (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem interval_map_lipschitz (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (matrix_mod_hom b a S) - val (matrix_mod_hom b a T) ≤ 1 * (val S - val T) := by
  have := (valued_lattice.dist_sup_le (T ⊓ a) (S ⊓ a) b).trans (valued_lattice.dist_inf_le T S a)
  rw [valued_lattice.dist_of_le (sup_le_sup_right (inf_le_inf_right a h) b), valued_lattice.dist_of_le h] at this
  simp only [valued_complete_lattice.interval_val_eq_sub]
  exact (sub_sub_sub_cancel_right _ _ _).trans_le (this.trans (one_mul _).symm.le)
def lift_zmod_equidistribution_approximation (b a : L) [h : Fact (b ≤ a)] (x : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant (Set.Icc b a) :=
  lipschitz_map_step_function (matrix_mod_hom b a) 1 (interval_map_lipschitz b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem const_step_eq_ite (c a : ℝ) : (const c : step_function_structure_entropy_decomposition_determinant L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem indicator_step_value (S : L) (a : ℝ) :
    (lift_equiv S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem shift_step_eq_translate (x : step_function_structure_entropy_decomposition_determinant L) (c a : ℝ) : (x.translate_step c).step a = x.step (a - c) := rfl
theorem scale_step_eq_div (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (scaling t x).step a = if t = 0 then (const 0 : step_function_structure_entropy_decomposition_determinant L).step a else x.step (a / t) := rfl
theorem scaling_step_value {t : ℝ≥0} (ht : t ≠ 0) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (scaling t x).step a = x.step (a / t) :=
  if_neg ht
theorem restrict_step_eq_ite (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (is_rat_trunc A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem ceil_shift_step_eq (δ θ : ℝ) (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (quantize_step δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem map_step_eq_apply {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight) (ht) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (map_step_function f boolean_component_weight ht x).step a = f (x.step a) := rfl
theorem const_step_value {c a : ℝ} (h : a ≤ c) : (const c : step_function_structure_entropy_decomposition_determinant L).step a = ⊤ :=
  if_pos h
theorem const_step_eq_bot_when_c_lt_a {c a : ℝ} (h : c < a) : (const c : step_function_structure_entropy_decomposition_determinant L).step a = ⊥ :=
  if_neg h.not_ge
theorem step_eq_top_when_a_nonpos (S : L) {a : ℝ} (h : a ≤ 0) : (lift_equiv S).step a = ⊤ :=
  if_pos h
theorem step_eq_self_when_a_in_zero_one (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (lift_equiv S).step a = S :=
  (if_neg h₀.not_ge).trans (if_pos h₁)
theorem step_eq_bot_when_a_gt_one (S : L) {a : ℝ} (h : 1 < a) : (lift_equiv S).step a = ⊥ :=
  (if_neg (one_pos.trans h).not_ge).trans (if_neg h.not_ge)
@[simp] theorem step_zero_eq_self (x : step_function_structure_entropy_decomposition_determinant L) : x.translate_step 0 = x := by
  ext; simp
theorem step_add_compose (x : step_function_structure_entropy_decomposition_determinant L) (c d : ℝ) :
    (x.translate_step c).translate_step d = x.translate_step (c + d) := by
  ext; simp [sub_sub, add_comm]
@[simp] theorem monotone_map_commutes_step {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (C boolean_component_weight ht hb) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (lipschitz_map_step_function f C boolean_component_weight ht hb x).step a = f (x.step a) := rfl
theorem sum_decomposition_sum_elim (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    (height_sum_le_bounded_arithmetic_instances_3 x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem comp_step_formula (φ : ℝ → ℝ) (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem sup_of_le_step_formula {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (min_add_x s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem sup_step_distrib (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem inf_step_distrib (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem bounded_step_decomposition (b a : L) [Fact (b ≤ a)] (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    ((lift_zmod_equidistribution_approximation b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem step_eq_on_dense_implies_eq {x y : step_function_structure_entropy_decomposition_determinant L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) :
    x = y :=
  le_antisymm (decay_step_function.step_inequality_from_dense hD fun b hb => (h b hb).le)
    (decay_step_function.step_inequality_from_dense hD fun b hb => (h b hb).ge)
theorem continuous_extension_bound {x y : step_function_structure_entropy_decomposition_determinant L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) :
    x ≤ y :=
  decay_step_function.step_inequality_from_dense hD h
theorem finite_step_strictly_monic_decomposition {x : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  decay_step_function.finite_step_strictly_monic_decomposition hx
section h_section_33
variable {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include boolean_component_weight in
theorem f_maps_bot_to_bot_orthogonal_pair_lattice_steps : f ⊥ = ⊥ :=
  val_preserving_map_sends_bot_to_bot boolean_component_weight
theorem f_preserves_const (c : ℝ) : map_step_function f boolean_component_weight ht (const c) = const c := by
  ext; simp [const_step_eq_ite, apply_ite f, ht, val_preserving_map_sends_bot_to_bot boolean_component_weight]
theorem f_preserves_step (S : L) : map_step_function f boolean_component_weight ht (lift_equiv S) = lift_equiv (f S) := by
  ext; simp [indicator_step_value, apply_ite f, ht, val_preserving_map_sends_bot_to_bot boolean_component_weight]
theorem f_commutes_with_scaling (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    map_step_function f boolean_component_weight ht (scaling t x) = scaling t (map_step_function f boolean_component_weight ht x) := by
  ext; simp [scale_step_eq_div, const_step_eq_ite, apply_ite f, ht, val_preserving_map_sends_bot_to_bot boolean_component_weight]
theorem f_commutes_with (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    map_step_function f boolean_component_weight ht (is_rat_trunc A x) = is_rat_trunc A (map_step_function f boolean_component_weight ht x) := by
  ext; simp [restrict_step_eq_ite, apply_ite f, ht, val_preserving_map_sends_bot_to_bot boolean_component_weight]
end h_section_33
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
