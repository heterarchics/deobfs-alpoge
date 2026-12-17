module

public import Proofs.weighted_indicator_encoding
import Proofs.height_log_correction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem entropy_monotonicity_under_map (φ : valuation_structure_indexed_norm_entropy_fiber V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v)) (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) : φ.sup_valuation_ratio S ws ≤ φ.sup_valuation_ratio T wt := by
  have h : mv_polynomial_weight_bounded S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (mv_polynomial_weight_bounded.Le_refl _ _).reindex_T f p h1 h2 fun _ _ => sum_le_sum fun _ _ => hw _ _
  refine φ.optimal_height_leq_s h0 fun n τ hp => φ.valuation_bound_by_optimal_height (mv_polynomial_weight_bounded.color_indicator (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.power_2 n

structure embedding_data_embedding_scheme_construction (V : Type) : Type 1 where
  U : Type
  X : Type
  [h_fintype_8 : Fintype U]
  [mul_fintype : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] embedding_data_embedding_scheme_construction.h_fintype_8 embedding_data_embedding_scheme_construction.mul_fintype

namespace embedding_data_embedding_scheme_construction
variable (N : embedding_data_embedding_scheme_construction V)

def to_function (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem embedding_weight_at_image (u : N.U) : N.to_function (N.l u) = N.c u := by
  rw [to_function, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp), ite_eq_left rfl]

variable {N} in
theorem nonzero_weight_implies_in_range {z : V → N.X} (h : N.to_function z ≠ 0) : ∃ u, z = N.l u := by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, ite_ne_zero_implies_condition_embedding_scheme_construction_2 hu⟩

variable {N} in
theorem to_function_ne_zero (h : ∃ u, N.c u ≠ 0) : N.to_function ≠ 0 :=
  let ⟨u, hu⟩ := h
  Function.ne_iff.2 ⟨N.l u, N.embedding_weight_at_image u ▸ hu⟩

def val (φ : valuation_structure_indexed_norm_entropy_fiber V) (o : V) (w : N.X → ℝ) : ℝ := φ.sup_valuation_ratio N.to_function fun v a => if v = o then w a else 0

variable {N} {N' : embedding_data_embedding_scheme_construction V} (φ : valuation_structure_indexed_norm_entropy_fiber V) (o : V)

private theorem sum_ite_singleton_eq_value {A : Type} (w : A → ℝ) (x : V → A) : ∑ v, (if v = o then w (x v) else 0) = w (x o) := by
  simp

theorem val_monotone_additive_bound (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ} (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.entropy_weight_monotonicity (to_function_ne_zero h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := nonzero_weight_implies_in_range hx
  rw [sum_ite_singleton_eq_value, sum_ite_singleton_eq_value]
  exact h u

theorem tensor_val_log_bound (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) : N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))
  set A : V → N'.X → N.X → ℤ := fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0 with hA
  have v_le_bound_expr (x : V → N'.X) (u : N.U) : (∀ v, A v (x v) (N.l u v) ≠ 0) ↔ ∃ u', e u' = u ∧ x = N'.l u' := by
    simp only [hA, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h' => h'.2
      refine ⟨u', rfl, funext fun v => ?_⟩
      obtain ⟨u'', h1, h2⟩ := h v
      exact h1.symm.trans (hl _ _ v h2)
    · rintro ⟨u', rfl, rfl⟩ v
      exact ⟨u', rfl, rfl⟩
  have H_product_rule (x : V → N'.X) (u : N.U) :
      ∏ v, (A v (x v) (N.l u v) : ℚ) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun v _ => by
        have := (v_le_bound_expr x u).2 h v
        simp only [hA] at this ⊢
        rw [ite_eq_left (ite_ne_right_iff.1 this).1, Int.cast_one]
    · obtain ⟨v, boolean_component_weight⟩ := not_forall.1 (mt (v_le_bound_expr x u).1 h)
      exact prod_eq_zero (mem_univ v) (by rw [not_not.1 boolean_component_weight, Int.cast_zero])
  refine φ.entropy_transfer_via_matrix A (fun x => ?_) (to_function_ne_zero h0) fun x z hz hx => ?_
  · have h1 : tensor_contraction (fun v a b => (A v a b : ℚ)) N.to_function x = ∑ u, (∏ v, (A v (x v) (N.l u v) : ℚ)) * N.c u := by
      simp only [tensor_contraction, to_function, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    rw [h1, to_function]
    refine Fintype.sum_of_injective e he _ _ (fun u hu => ?_) fun u => ?_
    · rw [H_product_rule, ite_eq_right (fun ⟨u', h, _⟩ => hu ⟨u', h⟩), zero_mul]
    · simp only [H_product_rule, he.eq_iff, exists_eq_left, hc, ite_mul, one_mul, zero_mul]
  · obtain ⟨u, rfl⟩ := nonzero_weight_implies_in_range hz
    obtain ⟨u', rfl, rfl⟩ := (v_le_bound_expr x u).1 hx
    rw [sum_ite_singleton_eq_value, sum_ite_singleton_eq_value]
    exact hw u'

theorem basic_pair_val_eq_real (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  have hinv := Function.surjInv_eq hs
  refine le_antisymm (tensor_val_log_bound φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0 fun u => (hw u).le)
    (tensor_val_log_bound φ o (Function.surjInv hs) (fun u => by rw [← hc, hinv]) (fun u u' v h => ?_)
      (fun u _ => ⟨e u, he (hinv _)⟩) (h0.elim fun u hu => ⟨e u, hc u ▸ hu⟩) fun u => by rw [hw, hinv])
  simpa only [hinv] using (hl _ _ v).2 h

theorem val_eq_under_partial_embedding (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  let N₀ : embedding_data_embedding_scheme_construction V := ⟨N'.U, N.X, N'.c, fun u => N.l (e u), N.inj.comp he⟩
  have h_pow_le : N₀.to_function = N.to_function := funext fun z =>
    Fintype.sum_of_injective e he _ _ (fun u hu => by rw [hs u hu, ite_self]) fun u => by rw [hc]
  exact (basic_pair_val_eq_real (N := N₀) (N' := N') φ o (fun u => u) Function.surjective_id (fun _ => rfl) hl h0 hw).trans
    (congrArg (φ.sup_valuation_ratio · _) h_pow_le)

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V} (ho : o ∈ S) (m₀ : M)

include ho in
theorem cat_inj_map_injective : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}) (v : V) =>
    (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := fun p q h => by
  refine Subtype.ext (Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v))) ?_)
  simpa [ho] using congrArg Prod.snd (congrFun h o)

def cat : embedding_data_embedding_scheme_construction V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.cat_inj_map_injective b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

private theorem cat_l_coefficient_identity (p : (N.cat b ho m₀).U) :
    weighted_indicator_product (fun _ => b) o S m₀ N.to_function ((N.cat b ho m₀).l p) = N.c p.1.1 := by
  obtain ⟨⟨u, m⟩, hp⟩ := p
  change N.to_function (N.l u) * (if b (N.l u o) then constant_on_finset_indicator S fun v => if v ∈ S then m else m₀
    else if ∀ v, (if v ∈ S then m else m₀) = m₀ then 1 else 0) = N.c u
  rw [embedding_weight_at_image]
  split_ifs with h1 h2
  · rw [constant_on_finset_indicator, ite_eq_left fun u hu v boolean_component_weight => by simp [hu, boolean_component_weight], mul_one]
  · exact mul_one _
  · obtain rfl : m = m₀ := hp.resolve_left h1
    simp at h2

include hb in
private theorem cat_val_eq (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).to_function x = weighted_indicator_product (fun _ => b) o S m₀ N.to_function x := by
  by_cases h : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := h
    rw [cat_l_coefficient_identity, embedding_weight_at_image]
    rfl
  have h1 : (N.cat b ho m₀).to_function x = 0 := by_contra fun h' => h (nonzero_weight_implies_in_range h')
  refine h1.trans (Eq.symm (by_contra fun kernel_nonzero_3 => h ?_))
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 kernel_nonzero_3
  obtain ⟨u, hu⟩ := nonzero_weight_implies_in_range h2
  have hu' (v : V) : (x v).1 = N.l u v := congrFun hu v
  by_cases hm : b (x o).1
  · rw [ite_eq_left hm] at h3
    refine ⟨⟨(u, (x o).2), .inl (hu' o ▸ hm)⟩, funext fun v => Prod.ext (hu' v) ?_⟩
    change _ = if v ∈ S then (x o).2 else m₀
    split_ifs with boolean_component_weight
    · exact ite_ne_zero_implies_condition_embedding_scheme_construction_2 h3 v boolean_component_weight o ho
    · exact hx v boolean_component_weight (by rw [hu', hb, ← hu', hm])
  · rw [ite_eq_right hm] at h3
    exact ⟨⟨(u, m₀), .inr rfl⟩, funext fun v => Prod.ext (hu' v) ((ite_ne_zero_implies_condition_embedding_scheme_construction_2 h3 v).trans (ite_self _).symm)⟩

include hb in
theorem cat_val_formula (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hb' (x : V → N.X) (hx : N.to_function x ≠ 0) (v : V) : b (x v) = b (x o) := by
    obtain ⟨u, rfl⟩ := nonzero_weight_implies_in_range hx
    exact hb u v
  have h1 := entropy_equality_transform (b := fun _ => b) (o := o) (S := S) (m₀ := m₀) φ (to_function_ne_zero h0) hb'
    fun v a => if v = o then w a else 0
  refine Eq.trans (le_antisymm ?_ ?_) (h1.trans ?_)
  · obtain ⟨u, hu⟩ := h0
    refine entropy_monotonicity_under_map φ (fun _ a => a) (fun v (a : N.X × M) => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => cat_val_eq ho m₀ hb x hx) (fun x hx => by_contra fun kernel_nonzero_3 => hx ?_)
      (to_function_ne_zero ⟨⟨(u, m₀), .inr rfl⟩, hu⟩) fun _ _ => le_rfl
    obtain ⟨p, rfl⟩ := nonzero_weight_implies_in_range kernel_nonzero_3
    exact fun v boolean_component_weight _ => ite_eq_right boolean_component_weight
  · refine φ.entropy_transfer_via_map (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
      (transform_nonzero (to_function_ne_zero h0)) fun _ _ => le_rfl
    rw [cat_val_eq ho m₀ hb _ fun v boolean_component_weight hm => ite_eq_left ⟨boolean_component_weight, hm⟩]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun kernel_nonzero_3 => ?_)
    have h2 := hb' _ kernel_nonzero_3
    by_cases hm : b (x o).1
    · rw [ite_eq_left hm, ite_eq_left hm]
      exact ite_congr_of_iff_setoid_quotient_action (forall₂_congr fun u hu => forall₂_congr fun v boolean_component_weight => by simp [hu, boolean_component_weight])
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact ite_congr_of_iff_setoid_quotient_action (forall_congr' fun v => by simp [h2 v, hm])
  · congr 1
    funext v a
    by_cases boolean_component_weight : v = o <;> simp [boolean_component_weight]

end cat
end embedding_data_embedding_scheme_construction
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
