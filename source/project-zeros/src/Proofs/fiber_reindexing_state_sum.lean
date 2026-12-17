module
public import Proofs.boolean_approximation

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def fiber_sum_reindexing (c : S → C) (v : S → valuation_and_derivative_properties) (n : A → C) (v' : A → valuation_and_derivative_properties) : Prop :=
  ∀ k, ∑ s, of_submodule (c s = k) * v s = ∑ a, of_submodule (n a = k) * v' a

namespace fiber_sum_reindexing
variable {c : S → C} {v : S → valuation_and_derivative_properties} {n : A → C} {v' : A → valuation_and_derivative_properties}

private lemma pi_finset_product_sums_to_one (G : C → valuation_and_derivative_properties) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, of_submodule (c s = k) * v s := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s)]
  · rw [positive_eq_one rfl, one_mul]
  · intro k _ hk
    rw [negative_eq_zero (Ne.symm hk), zero_mul, mul_zero]

lemma action_2 (h : fiber_sum_reindexing c v n v') (G : C → valuation_and_derivative_properties) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [pi_finset_product_sums_to_one G (T := univ.image c ∪ univ.image n) fun s => mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
    pi_finset_product_sums_to_one (c := n) (v := v') G fun a => mem_union_right _ (mem_image_of_mem _ (mem_univ _))]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma iInf_mem_x {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → valuation_and_derivative_properties} {n : J → A → C}
    {v' : J → A → valuation_and_derivative_properties} (h : ∀ j, fiber_sum_reindexing (c j) (v j) (n j) (v' j)) :
    fiber_sum_reindexing (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  have e1 : ∀ s : ∀ j, S j, (of_submodule ((fun j => c j (s j)) = k) : valuation_and_derivative_properties) * ∏ j, v j (s j) =
      ∏ j, of_submodule (c j (s j) = k j) * v j (s j) := fun s => by
    rw [prod_mul_distrib, indicator_prod_eq_forall, prop_to_field_indicator_iff funext_iff]
  have e2 : ∀ a : J → A, (of_submodule ((fun j => n j (a j)) = k) : valuation_and_derivative_properties) * ∏ j, v' j (a j) =
      ∏ j, of_submodule (n j (a j) = k j) * v' j (a j) := fun a => by
    rw [prod_mul_distrib, indicator_prod_eq_forall, prop_to_field_indicator_iff funext_iff]
  rw [sum_congr rfl fun s _ => e1 s, sum_congr rfl fun a _ => e2 a,
    sum_prod_distrib_finite (fun j x => (of_submodule (c j x = k j) : valuation_and_derivative_properties) * v j x),
    sum_prod_distrib_finite (X := fun _ => A) (fun j x => (of_submodule (n j x = k j) : valuation_and_derivative_properties) * v' j x)]
  exact prod_congr rfl fun j _ => h j (k j)
end fiber_sum_reindexing
end

def count_true_states {U : Type} [Fintype U] (st : U → optional_bool) (c : Bool) : ℕ := #{v | st v = some c}

def polynomial_decomposition (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : valuation_and_derivative_properties) (w' : A → valuation_and_derivative_properties)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → valuation_and_derivative_properties) (I : Y → U → Prop) (g : Y → U → optional_bool → valuation_and_derivative_properties),
    (∀ y, support_in_range 0 i (L y)) ∧ ∑ y, norm_from_origin D (L y) ≤ 2 ^ m ∧ (∀ y v, smoothness_data_structure D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, of_submodule (I y v) ∧
    ∀ G : (Bool → ℕ) → valuation_and_derivative_properties, ∑ y, L y * ∑ st : U → optional_bool, G (count_true_states st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma state_sum_invariant_under_equiv (e : U' ≃ U) (st : U → optional_bool) : count_true_states (fun v => st (e v)) = count_true_states st := by
  funext b
  simp only [count_true_states, card_filter]
  exact e.sum_comp fun v => if st v = some b then 1 else 0
lemma state_sum_invariant_under_sum_elim (st : U → optional_bool) : count_true_states (Sum.elim st fun _ : U' => none) = count_true_states st := by
  funext b
  simp only [count_true_states, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte,
    sum_const_zero, add_zero]
  exact sum_congr rfl fun a _ => by congr
lemma state_sum_decompose_by_first_component (st : J × U → optional_bool) : count_true_states st = ∑ j, count_true_states fun v => st (j, v) := by
  funext b
  simp only [count_true_states, card_filter, Finset.sum_apply, Fintype.sum_prod_type]

lemma swap_sum_product_state (L : Y → valuation_and_derivative_properties) (g : Y → U → optional_bool → valuation_and_derivative_properties) (G : (Bool → ℕ) → valuation_and_derivative_properties) :
    ∑ y, L y * ∑ st : U → optional_bool, G (count_true_states st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → optional_bool), G (count_true_states t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun st _ => mul_left_comm _ _ _
end

namespace polynomial_decomposition
variable {D i u m m' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : valuation_and_derivative_properties} {w' : A → valuation_and_derivative_properties} {n : A → Bool → ℕ}

lemma rename (h : polynomial_decomposition D i p U m w w' n) (e : U' ≃ U) : polynomial_decomposition D i p U' m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y v => I y (e v), fun y v => g y (e v), hL, hN, fun y v => hT y (e v), ?_, ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => (of_submodule (I y v) : valuation_and_derivative_properties)]
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl optional_bool)) _ _ fun st => ?_
    show _ = G (count_true_states fun v => st (e.symm v)) * ∏ v, g y v (st (e.symm v))
    rw [state_sum_invariant_under_equiv e.symm st, ← e.prod_comp fun v => g y v (st (e.symm v))]
    simp

lemma box_expand (h : polynomial_decomposition D i p U m w w' n) (U' : Type) [Fintype U'] : polynomial_decomposition D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y => Sum.elim (I y) fun _ => True,
    fun y => Sum.elim (g y) fun _ s => of_submodule (s = none), hL, hN, fun y v => ?_, ?_, ?_⟩
  · cases v with
    | inl u => exact hT y u
    | inr _ => exact smoothness_data_structure.entropy_weight p
  · rw [hw]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.prod_sum_type]
    simp
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    rw [sum_split_sum_type_circuit_complexity_encoding_2]
    refine sum_congr rfl fun s _ => ?_
    have key : ∀ t : U' → optional_bool,
        G (count_true_states (Sum.elim s t)) * ∏ v, Sum.elim (g y) (fun _ (x : optional_bool) => (of_submodule (x = none) : valuation_and_derivative_properties)) v (Sum.elim s t v)
          = of_submodule (t = fun _ => none) * (G (count_true_states (Sum.elim s t)) * ∏ u, g y u (s u)) := fun t => by
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [indicator_prod_eq_forall, prop_to_field_indicator_iff (p := ∀ x, t x = none) (q := t = fun _ => none)
        ⟨fun h => funext h, fun h x => by rw [h]⟩]
      ring
    refine (sum_congr rfl fun t _ => key t).trans ?_
    rw [indicator_delta_right, state_sum_invariant_under_sum_elim]

lemma fin (h : polynomial_decomposition D i p U m w w' n) (hu : card U ≤ u) : polynomial_decomposition D i p (Fin u) m w w' n := by
  exact (h.box_expand (Fin (u - card U))).rename
    (Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; omega))

lemma prod_finite {w : J → valuation_and_derivative_properties} {w' : J → A → valuation_and_derivative_properties} {n : J → A → Bool → ℕ} (h : ∀ j, polynomial_decomposition D i p U m (w j) (w' j) (n j)) :
    polynomial_decomposition D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ j, Fintype (Y j) := hY
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => support_in_range.prod_finite fun j _ => hL j (y j), ?_, fun y v => hT v.1 (y v.1) v.2, ?_, ?_⟩
  · calc ∑ y : (∀ j, Y j), norm_from_origin D (∏ j, L j (y j)) ≤ ∑ y : (∀ j, Y j), ∏ j, norm_from_origin D (L j (y j)) :=
          sum_le_sum fun y _ => norm_finset_prod_le_circuit_complexity_encoding _ _
      _ = ∏ j, ∑ y, norm_from_origin D (L j y) := sum_prod_distrib_finite fun j y => norm_from_origin D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => norm_nonneg_normed_cone_structure_3 _ _) fun j _ => hN j
      _ = 2 ^ (card J * m) := by rw [prod_const, card_univ, ← pow_mul, mul_comm m]
  · rw [prod_congr rfl fun j _ => hw j, ← sum_prod_distrib_finite fun j y => L j y * ∏ v, (of_submodule (I j y v) : valuation_and_derivative_properties)]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, Fintype.prod_prod_type]
  · intro G
    have ht : ∀ j, fiber_sum_reindexing (fun t : Y j × (U → optional_bool) => count_true_states t.2) (fun t => L j t.1 * ∏ u, g j t.1 u (t.2 u))
        (n j) (w' j) := fun j k => by
      have hk := hG j fun x => of_submodule (x = k)
      rw [swap_sum_product_state (L j) (g j) fun x => of_submodule (x = k)] at hk
      exact hk
    have exists_lift_with_decomposition := (fiber_sum_reindexing.iInf_mem_x ht).action_2 fun f => G (∑ j, f j)
    let e : (∀ j, Y j × (U → optional_bool)) ≃ (∀ j, Y j) × (J × U → optional_bool) :=
      { toFun := fun s => (fun j => (s j).1, fun v => (s v.1).2 v.2)
        invFun := fun t j => (t.1 j, fun u => t.2 (j, u))
        left_inv := fun s => rfl
        right_inv := fun t => rfl }
    rw [swap_sum_product_state]
    refine (Fintype.sum_equiv e _ _ fun s => ?_).symm.trans exists_lift_with_decomposition
    show _ = G (count_true_states fun v : J × U => (s v.1).2 v.2) *
      ((∏ j, L j (s j).1) * ∏ v : J × U, g v.1 (s v.1).1 v.2 ((s v.1).2 v.2))
    rw [state_sum_decompose_by_first_component, prod_mul_distrib, Fintype.prod_prod_type]

lemma derivative_region {w : B → valuation_and_derivative_properties} {w' : B → A → valuation_and_derivative_properties} {n : B → A → Bool → ℕ} (h : ∀ b, polynomial_decomposition D i p U m (w b) (w' b) (n b))
    (M : B → valuation_and_derivative_properties) (he : ∀ b, support_in_range 0 i (M b)) (hM : ∑ b, norm_from_origin D (M b) ≤ 2 ^ m') :
    polynomial_decomposition D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ b, Fintype (Y b) := hY
  refine ⟨Σ b, Y b, inferInstance, fun x => M x.1 * L x.1 x.2, fun x => I x.1 x.2, fun x => g x.1 x.2,
    fun x => (he x.1).mul (hL x.1 x.2), ?_, fun x => hT x.1 x.2, ?_, ?_⟩
  · calc ∑ x : (Σ b, Y b), norm_from_origin D (M x.1 * L x.1 x.2) ≤ ∑ x : (Σ b, Y b), norm_from_origin D (M x.1) * norm_from_origin D (L x.1 x.2) :=
          sum_le_sum fun x _ => norm_mul_le_circuit_complexity_encoding
      _ = ∑ b, norm_from_origin D (M b) * ∑ y, norm_from_origin D (L b y) := by rw [Fintype.sum_sigma]; simp_rw [mul_sum]
      _ ≤ ∑ b, norm_from_origin D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hN b) (norm_nonneg_normed_cone_structure_3 _ _)
      _ = (∑ b, norm_from_origin D (M b)) * 2 ^ m := (sum_mul ..).symm
      _ ≤ 2 ^ m' * 2 ^ m := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 ^ (m' + m) := (pow_add ..).symm
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ => ?_
    rw [hw b, mul_sum]
    simp only [mul_assoc]
  · intro G
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    calc ∑ y, M b * L b y * ∑ st : U → optional_bool, G (count_true_states st) * ∏ v, g b y v (st v)
        = M b * ∑ y, L b y * ∑ st : U → optional_bool, G (count_true_states st) * ∏ v, g b y v (st v) := by
          rw [mul_sum]; simp only [mul_assoc]
      _ = ∑ a, G (n b a) * (M b * w' b a) := by
          rw [hG b G, mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
end polynomial_decomposition

end
end entropy_decomposition_determinant.circuit_complexity_encoding
