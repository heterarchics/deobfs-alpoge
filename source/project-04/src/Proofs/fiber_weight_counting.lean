module

public import Proofs.fiber_count_approximation

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def fiber_sum_reindexing (c : S → C) (v : S → main_structure_valuation_derivation_bounds_2) (n : A → C) (v' : A → main_structure_valuation_derivation_bounds_2) : Prop :=
  ∀ k, ∑ s, ite_one_zero (c s = k) * v s = ∑ a, ite_one_zero (n a = k) * v' a

namespace fiber_sum_reindexing
variable {c : S → C} {v : S → main_structure_valuation_derivation_bounds_2} {n : A → C} {v' : A → main_structure_valuation_derivation_bounds_2}

private lemma fiber_sum_reindexing_2 (G : C → main_structure_valuation_derivation_bounds_2) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, ite_one_zero (c s = k) * v s := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s) fun k _ hk => by rw [indicator_of_false hk.symm, zero_mul, mul_zero], indicator_of_true rfl,
    one_mul]

lemma action_2 (h : fiber_sum_reindexing c v n v') (G : C → main_structure_valuation_derivation_bounds_2) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [fiber_sum_reindexing_2 G (T := univ.image c ∪ univ.image n) (by simp),
    fiber_sum_reindexing_2 G (T := univ.image c ∪ univ.image n) (by simp)]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma Sub_prod {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → main_structure_valuation_derivation_bounds_2} {n : J → A → C}
    {v' : J → A → main_structure_valuation_derivation_bounds_2} (h : ∀ j, fiber_sum_reindexing (c j) (v j) (n j) (v' j)) :
    fiber_sum_reindexing (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  simp only [funext_iff, ← prod_ite_eq_ite_all, ← prod_mul_distrib]
  rw [sum_prod_distrib_finite fun j s => ite_one_zero (c j s = k j) * v j s, sum_prod_distrib_finite fun j a => ite_one_zero (n j a = k j) * v' j a]
  exact prod_congr rfl fun j _ => h j (k j)
end fiber_sum_reindexing
end

def count_true_states {U : Type} [Fintype U] (st : U → optional_bool) (c : Bool) : ℕ := #{v | st v = some c}

def polynomial_decomposition (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : main_structure_valuation_derivation_bounds_2) (w' : A → main_structure_valuation_derivation_bounds_2)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → main_structure_valuation_derivation_bounds_2) (I : Y → U → Prop) (g : Y → U → optional_bool → main_structure_valuation_derivation_bounds_2),
    (∀ y, support_in_range 0 i (L y)) ∧ ∑ y, norm_from_origin D (L y) ≤ 2 ^ m ∧ (∀ y v, derivation_on_polynomial_ring D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, ite_one_zero (I y v) ∧
    ∀ G : (Bool → ℕ) → main_structure_valuation_derivation_bounds_2, ∑ y, L y * ∑ st : U → optional_bool, G (count_true_states st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma count_true_states_equiv (e : U' ≃ U) (st : U → optional_bool) : count_true_states (fun v => st (e v)) = count_true_states st := by
  funext c
  simp only [count_true_states, card_filter]
  exact e.sum_comp fun v => if st v = some c then 1 else 0
lemma count_true_states_sum_elim (st : U → optional_bool) : count_true_states (Sum.elim st fun _ : U' => none) = count_true_states st := by
  funext c
  simp only [count_true_states, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    sum_const_zero, add_zero]
  rfl
lemma count_true_states_prod (st : J × U → optional_bool) : count_true_states st = ∑ j, count_true_states fun v => st (j, v) := by
  funext c
  simp only [count_true_states, card_filter, Fintype.sum_prod_type, Finset.sum_apply]

lemma decomposition_sum_rearrange (L : Y → main_structure_valuation_derivation_bounds_2) (g : Y → U → optional_bool → main_structure_valuation_derivation_bounds_2) (G : (Bool → ℕ) → main_structure_valuation_derivation_bounds_2) :
    ∑ y, L y * ∑ st : U → optional_bool, G (count_true_states st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → optional_bool), G (count_true_states t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_left_comm]
end

namespace polynomial_decomposition
variable {D i u m m' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : main_structure_valuation_derivation_bounds_2} {w' : A → main_structure_valuation_derivation_bounds_2} {n : A → Bool → ℕ}

lemma rename (h : polynomial_decomposition D i p U m w w' n) (e : U' ≃ U) : polynomial_decomposition D i p U' m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y v => I y (e v), fun y v => g y (e v), hL, hn, fun y v => hg y (e v), ?_, fun G => ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => ite_one_zero (I y v)]
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun st => ?_)
    rw [← count_true_states_equiv e, ← e.prod_comp]
    simp

lemma pad_to_width (h : polynomial_decomposition D i p U m w w' n) (U' : Type) [Fintype U'] : polynomial_decomposition D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y => Sum.elim (I y) fun _ => True, fun y => Sum.elim (g y) fun _ s => ite_one_zero (s = none), hL, hn,
    ?_, ?_, fun G => ?_⟩
  · rintro y (v | v)
    exacts [hg y v, derivation_on_polynomial_ring.entropy_weight p]
  · simpa [Fintype.prod_sum_type] using hw
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [sum_split_sum_type_circuit_complexity_encoding_2]
    refine sum_congr rfl fun st _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_ite_eq_ite_all, ← funext_iff, ← mul_assoc,
      mul_comm _ (ite_one_zero _)]
    simp only [mul_assoc]
    rw [sum_ite_eq_right (fun _ => none) fun st' : U' → optional_bool => G (count_true_states (Sum.elim st st')) * ∏ v, g y v (st v),
      count_true_states_sum_elim]

lemma fin (h : polynomial_decomposition D i p U m w w' n) (hu : card U ≤ u) : polynomial_decomposition D i p (Fin u) m w w' n :=
  (h.pad_to_width (Fin (u - card U))).rename (Fintype.equivOfCardEq (by simp; omega))

lemma finset_prod_x {w : J → main_structure_valuation_derivation_bounds_2} {w' : J → A → main_structure_valuation_derivation_bounds_2} {n : J → A → Bool → ℕ} (h : ∀ j, polynomial_decomposition D i p U m (w j) (w' j) (n j)) :
    polynomial_decomposition D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => support_in_range.finset_prod_x fun j _ => hL j _, ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : ∀ j, Y j, ∏ j, norm_from_origin D (L j (y j)) := sum_le_sum fun y _ => weight_finset_prod_le_circuit_complexity_encoding _ _
      _ = ∏ j, ∑ y, norm_from_origin D (L j y) := sum_prod_distrib_finite fun j y => norm_from_origin D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => norm_nonneg_normed_cone_structure_2 _ _) fun j _ => hn j
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · simp only [hw, ← sum_prod_distrib_finite, prod_mul_distrib, Fintype.prod_prod_type]
  · have h_fiber_reindex j : fiber_sum_reindexing (fun t : Y j × (U → optional_bool) => count_true_states t.2) (fun t => L j t.1 * ∏ v, g j t.1 v (t.2 v))
        (n j) (w' j) :=
      fun k => (decomposition_sum_rearrange (L j) (g j) fun c => ite_one_zero (c = k)).symm.trans (hG j fun c => ite_one_zero (c = k))
    rw [← (fiber_sum_reindexing.Sub_prod h_fiber_reindex).action_2 fun k => G (∑ j, k j), decomposition_sum_rearrange]
    refine Fintype.sum_equiv ⟨fun t j => (t.1 j, fun v => t.2 (j, v)),
      fun t => (fun j => (t j).1, fun v => (t v.1).2 v.2), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk, count_true_states_prod t.2, Fintype.prod_prod_type, prod_mul_distrib]

lemma derivative_region {w : B → main_structure_valuation_derivation_bounds_2} {w' : B → A → main_structure_valuation_derivation_bounds_2} {n : B → A → Bool → ℕ} (h : ∀ b, polynomial_decomposition D i p U m (w b) (w' b) (n b))
    (M : B → main_structure_valuation_derivation_bounds_2) (he : ∀ b, support_in_range 0 i (M b)) (hM : ∑ b, norm_from_origin D (M b) ≤ 2 ^ m') :
    polynomial_decomposition D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun y => M y.1 * L y.1 y.2, fun y => I y.1 y.2, fun y => g y.1 y.2,
    fun y => (he _).mul (hL _ _), ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : Σ b, Y b, norm_from_origin D (M y.1) * norm_from_origin D (L y.1 y.2) := sum_le_sum fun y _ => weight_mul_le_circuit_complexity_encoding
      _ = ∑ b, norm_from_origin D (M b) * ∑ y, norm_from_origin D (L b y) := by simp only [Fintype.sum_sigma, mul_sum]
      _ ≤ ∑ b, norm_from_origin D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hn b) (norm_nonneg_normed_cone_structure_2 _ _)
      _ ≤ _ := by
          rw [← sum_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hM (by positivity)
  · simp only [hw, Fintype.sum_sigma, mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, mul_left_comm _ (M _), ← mul_sum, hG]
end polynomial_decomposition

end
end entropy_decomposition_determinant.circuit_complexity_encoding
