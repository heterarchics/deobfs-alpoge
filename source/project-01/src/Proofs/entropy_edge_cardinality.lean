module

public import Proofs.integer_representable_equivalence

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.subadditive_monotone_functional

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

theorem existence_of_specialization_with_unit_value {κ : Type} [Fintype κ] [DecidableEq κ] {T : (∀ v, X v) → ℚ} (y₀ : ∀ v, X v) (h₀ : T y₀ = 1)
    {m : ℕ} (hm : Fintype.card κ ≤ m) : integer_representable (indexed_mul (X := fun _ : κ => X) fun _ => T) (power_sum_product_bound m T) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin m) (by simpa using hm)
  refine integer_representable.sub' (fun v x => Function.extend e x fun _ => y₀ v) fun x => ?_
  refine Fintype.prod_of_injective e e.injective _ _ (fun i hi => ?_) fun k => ?_
  · simp only [Function.extend_apply' _ _ _ hi, h₀]
  · simp only [e.injective.extend_apply]

variable {W : Type} [Fintype W] [DecidableEq W] (A : W → Type) [∀ w, Fintype (A w)]

theorem config_surjectivity_onto_table (s : Finset W) {B : Type} [Fintype B] (h : ∏ w ∈ s, Fintype.card (A w) ≤ Fintype.card B) :
    ∃ c : (∀ w, A w) → B, ∀ x y, c x = c y ↔ ∀ w ∈ s, x w = y w := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ∀ w : s, A w) (β := B)
    (by rwa [Fintype.card_pi, prod_coe_sort s fun w => Fintype.card (A w)])
  refine ⟨fun x => e fun w => x w, fun x y => ?_⟩
  simp [funext_iff]

def edge_set_from_boolean_assignment (en : W → Bool → V) (e : V × V) : Finset W :=
  {w | en w false ≠ en w true ∧ (en w false, en w true) = e}

private theorem edge_indicator_pair_eq_ite {B : Type} [DecidableEq B] (u v : V) (y : V → B) :
    constant_on_finset_indicator {u, v} y = if y u = y v then 1 else 0 := by
  by_cases h : y u = y v <;> simp [constant_on_finset_indicator, h]

theorem entropy_bound_via_product_sets [∀ w, DecidableEq (A w)] (en : W → Bool → V) (E : Finset (V × V)) (m N : E → ℕ)
    (hE : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E)
    (h : ∀ e : E, ∏ w ∈ edge_set_from_boolean_assignment en e, Fintype.card (A w) ≤ N e ^ m e) :
    integer_representable (edge_indicator en A) (indexed_mul (ι := Σ e : E, Fin (m e)) (X := fun k _ => Fin (N k.1))
      fun k => constant_on_finset_indicator {k.1.1.1, k.1.1.2}) := by
  choose c hc using fun e : E => config_surjectivity_onto_table A (edge_set_from_boolean_assignment en e) (B := Fin (m e) → Fin (N e)) (by simpa using h e)
  refine integer_representable.sub' (fun _ x k => c k.1 x k.2) fun z => ?_
  have key : (∀ w, z (en w false) w = z (en w true) w) ↔ ∀ e : E, c e (z e.1.1) = c e (z e.1.2) := by
    simp only [hc, edge_set_from_boolean_assignment, mem_filter, mem_univ, true_and]
    refine ⟨fun H e w hw => ?_, fun H w => ?_⟩
    · rw [← hw.2]
      exact H w
    · by_cases hw : en w false = en w true
      · rw [hw]
      · exact H ⟨_, (hE w).resolve_left hw⟩ w ⟨hw, rfl⟩
  by_cases hz : ∀ e : E, c e (z e.1.1) = c e (z e.1.2)
  · rw [edge_indicator, ite_eq_left (key.2 hz)]
    exact (prod_eq_one fun k _ => (edge_indicator_pair_eq_ite _ _ _).trans (ite_eq_left (congrFun (hz k.1) k.2))).symm
  · rw [edge_indicator, ite_eq_right (mt key.1 hz)]
    simp only [funext_iff, not_forall] at hz
    obtain ⟨e, i, hi⟩ := hz
    exact (prod_eq_zero (mem_univ (Sigma.mk e i)) ((edge_indicator_pair_eq_ite _ _ _).trans (ite_eq_right hi))).symm

theorem product_card_le_exp_pow [∀ w, Nonempty (A w)] (s : Finset W) {x : ℝ} {m : ℕ}
    (h : ∑ w ∈ s, Real.log (Fintype.card (A w)) ≤ m * x) :
    ∏ w ∈ s, Fintype.card (A w) ≤ ⌈Real.exp x⌉₊ ^ m := by
  have hpos : ∀ w ∈ s, (0 : ℝ) < Fintype.card (A w) := fun w _ => Nat.cast_pos.2 Fintype.card_pos
  have h1 : (∏ w ∈ s, (Fintype.card (A w) : ℝ)) ≤ Real.exp x ^ m := by
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (prod_pos hpos), Real.log_prod fun w hw => (hpos w hw).ne']
    exact h
  exact_mod_cast h1.trans (pow_le_pow_left₀ (Real.exp_pos x).le (Nat.le_ceil _) m)

theorem edge_sum_le_total_sum_fiber_card_integral_bound_2 (en : W → Bool → V) (E : Finset (V × V)) {f : W → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ∑ e : E, ∑ w ∈ edge_set_from_boolean_assignment en e, f w ≤ ∑ w, f w := by
  rw [sum_coe_sort E fun e => ∑ w ∈ edge_set_from_boolean_assignment en e, f w, ← sum_biUnion]
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hf w
  · intro e _ e' _ kernel_nonzero
    exact disjoint_left.2 fun w hw hw' => kernel_nonzero ((mem_filter.1 hw).2.2.symm.trans (mem_filter.1 hw').2.2)

end entropy_decomposition_determinant.subadditive_monotone_functional
