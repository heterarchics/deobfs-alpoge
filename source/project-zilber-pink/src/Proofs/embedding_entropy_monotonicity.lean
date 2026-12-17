module

public import Proofs.boolean_weight_encoding
import Proofs.schwarz_lemma_log_correction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem entropy_monotone_under_fiberwise_map (φ : height_function_structure_indexed_norm_entropy_fiber V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v))
    (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.sup_valuation_ratio S ws ≤ φ.sup_valuation_ratio T wt := by
  have h : mv_polynomial_weight_bounded S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (mv_polynomial_weight_bounded.identity_2 _ _).preimage_2 f p h1 h2 fun x _ => sum_le_sum fun v _ => hw v (x v)
  refine φ.invariant_le_s_of_bound h0 fun n τ hp => φ.val_bound_by_invariant (mv_polynomial_weight_bounded.index_var (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.nat_poly_bound_growth_bound_predicates n

structure embedding_data_embedding_scheme_construction (V : Type) : Type 1 where
  U : Type
  X : Type
  [h_fintype_11 : Fintype U]
  [mul_fintype : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] embedding_data_embedding_scheme_construction.h_fintype_11 embedding_data_embedding_scheme_construction.mul_fintype

namespace embedding_data_embedding_scheme_construction
variable (N : embedding_data_embedding_scheme_construction V)

def to_function (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem l_composition_equals_c (u : N.U) : N.to_function (N.l u) = N.c u := by
  rw [to_function, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp)]
  exact ite_eq_left rfl

variable {N} in
theorem nonzero_coeff_implies_label_exists {z : V → N.X} (h : N.to_function z ≠ 0) : ∃ u, z = N.l u := by
  rw [to_function] at h
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, ite_ne_zero_implies_condition_embedding_scheme_construction_3 hu⟩

variable {N} in
theorem nonzero_coeff_implies_total_nonzero (h : ∃ u, N.c u ≠ 0) : N.to_function ≠ 0 := by
  obtain ⟨u, hu⟩ := h
  exact fun h0 => hu ((N.l_composition_equals_c u).symm.trans (congrFun h0 _))

def val (φ : height_function_structure_indexed_norm_entropy_fiber V) (o : V) (w : N.X → ℝ) : ℝ := φ.sup_valuation_ratio N.to_function fun v a => if v = o then w a else 0

variable {N} {N' : embedding_data_embedding_scheme_construction V} (φ : height_function_structure_indexed_norm_entropy_fiber V) (o : V)

theorem val_bound_from_pointwise_bound (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ}
    (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.complexity_weight_comparison (nonzero_coeff_implies_total_nonzero h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := nonzero_coeff_implies_label_exists hx
  simpa using h u

private theorem label_injection_implies_map_injective {e : N'.U → N.U}
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v) :
    Function.Injective e :=
  fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))

theorem valuation_norm_le_scaled (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) :
    N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he := label_injection_implies_map_injective hl
  have key : ∀ x u, (∀ v, ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v) ↔
      ∃ u', e u' = u ∧ x = N'.l u' := by
    refine fun x u => ⟨fun h => ?_, fun ⟨u', hu, hx⟩ v => ⟨u', by rw [hx], by rw [hu]⟩⟩
    obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h => h.2
    refine ⟨u', rfl, funext fun v => ?_⟩
    obtain ⟨u'', h1, h2⟩ := h v
    rw [← h1]
    exact hl _ _ v h2
  refine φ.entropy_le_of_integer_matrix_domination (fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0)
    (fun x => ?_) (nonzero_coeff_implies_total_nonzero h0) fun x z hz hA => ?_
  · have hp : ∀ u, (∏ v, ((if ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v then 1 else 0 : ℤ)
        : ℚ)) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := fun u => by
      push_cast
      rw [Fintype.prod_boole]
      exact ite_congruence (key x u)
    simp only [factor_sum_product, to_function, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true, hp]
    refine Fintype.sum_of_injective e he _ _
      (fun u hu => by rw [ite_eq_right fun ⟨u', h1, _⟩ => hu ⟨u', h1⟩, zero_mul]) fun u' => ?_
    by_cases hx : x = N'.l u' <;> simp [hx, he.eq_iff, hc]
  · obtain ⟨u, rfl⟩ := nonzero_coeff_implies_label_exists hz
    obtain ⟨u', rfl, rfl⟩ := (key x u).1 fun v => (ite_ne_right_iff.1 (hA v)).1
    simpa using hw u'

theorem val_eq_real (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := label_injection_implies_map_injective fun u u' v => (hl u u' v).1
  have hi := Function.surjInv_eq hs
  refine le_antisymm (valuation_norm_le_scaled φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0
    fun u => (hw u).le) (valuation_norm_le_scaled φ o (Function.surjInv hs) (fun u => by rw [← hc, hi])
    (fun u u' v h => ?_) (fun u _ => ⟨e u, he (hi _)⟩) ?_ fun u => le_of_eq (by rw [hw, hi]))
  · rw [← hi u, ← hi u']
    exact (hl _ _ v).2 h
  · obtain ⟨u, hu⟩ := h0
    exact ⟨e u, by rwa [hc]⟩

theorem val_equality_via_partial_embedding (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0)
    (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := label_injection_implies_map_injective fun u u' v => (hl u u' v).1
  let N₀ : embedding_data_embedding_scheme_construction V := { U := N'.U, X := N.X, c := N'.c, l := N.l ∘ e, inj := N.inj.comp he }
  have ht : N₀.to_function = N.to_function := funext fun z => by
    unfold to_function
    exact Fintype.sum_of_injective e he _ _ (fun u hu => by simp [hs u hu])
      fun u => by simp [N₀, hc]
  rw [val_eq_real φ o (N := N₀) (N' := N') id Function.surjective_id (fun _ => rfl) hl h0 hw]
  exact congrArg (fun T => φ.sup_valuation_ratio T _) ht

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V}
  (ho : o ∈ S) (m₀ : M)

include ho in
theorem cat_injective_construction : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀})
    (v : V) => (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := by
  intro p q h
  have h' := fun v => Prod.ext_iff.1 (congrFun h v)
  exact Subtype.ext (Prod.ext (N.inj (funext fun v => (h' v).1)) (by simpa [ho] using (h' o).2))

def cat : embedding_data_embedding_scheme_construction V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.cat_injective_construction b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

private theorem cat_coefficient_identity (p : (N.cat b ho m₀).U) :
    conditional_restriction (fun _ => b) o S m₀ N.to_function ((N.cat b ho m₀).l p) = N.c p.1.1 := by
  obtain ⟨⟨u, m⟩, hp⟩ := p
  dsimp only at hp
  simp only [conditional_restriction, cat, l_composition_equals_c]
  split_ifs with h1 h2
  · rw [of_finset_x, ite_eq_left fun a ha c hc => by simp [ha, hc], mul_one]
  · rw [mul_one]
  · exact absurd (fun v => by simp [hp.resolve_left h1]) h2

include hb in
private theorem cat_total_coefficient_rewrite (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).to_function x = conditional_restriction (fun _ => b) o S m₀ N.to_function x := by
  by_cases hc : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := hc
    rw [l_composition_equals_c, cat_coefficient_identity]
    rfl
  have h1 : (N.cat b ho m₀).to_function x = 0 := by_contra fun h => hc (nonzero_coeff_implies_label_exists h)
  rw [h1, eq_comm]
  by_contra hm
  apply hc
  simp only [conditional_restriction] at hm
  obtain ⟨u, hu⟩ := nonzero_coeff_implies_label_exists (left_ne_zero_of_mul hm)
  have h2 := right_ne_zero_of_mul hm
  have hxv : ∀ v, (x v).1 = N.l u v := fun v => congrFun hu v
  split_ifs at h2 with corollary_Q hm0
  · refine ⟨⟨(u, (x o).2), Or.inl (by rw [← hxv]; exact corollary_Q)⟩,
      funext fun v => Prod.ext (hxv v) ?_⟩
    unfold of_finset_x at h2
    by_cases boolean_component_weight : v ∈ S
    · simpa [cat, boolean_component_weight] using (ite_ne_zero_implies_condition_embedding_scheme_construction_3 h2) v boolean_component_weight o ho
    · simpa [cat, boolean_component_weight] using hx v boolean_component_weight (by rw [hxv v, hb u v, ← hxv o]; exact corollary_Q)
  · exact ⟨⟨(u, m₀), Or.inr rfl⟩, funext fun v => Prod.ext (hxv v) (by simp [cat, hm0 v])⟩
  · exact absurd rfl h2

include hb in
theorem cat_valuation_formula (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hT := nonzero_coeff_implies_total_nonzero h0
  obtain ⟨u₀, h_u0_le_u⟩ := h0
  have e1 : (N.cat b ho m₀).val φ o (fun a => w a.1) =
      φ.sup_valuation_ratio (conditional_restriction (fun _ => b) o S m₀ N.to_function) fun v a => if v = o then w a.1 else 0 := by
    refine le_antisymm (entropy_monotone_under_fiberwise_map φ (fun _ a => a) (fun v a => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => cat_total_coefficient_rewrite ho m₀ hb x hx) (fun x hx => by_contra fun h => hx ?_)
      (nonzero_coeff_implies_total_nonzero ⟨⟨(u₀, m₀), Or.inr rfl⟩, h_u0_le_u⟩) fun _ _ => le_rfl)
      (φ.entropy_le_of_pointwise_function_domination (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
        (transform_nonzero hT) fun _ _ => le_rfl)
    · obtain ⟨p, rfl⟩ := nonzero_coeff_implies_label_exists h
      intro v boolean_component_weight _
      simp [cat, boolean_component_weight]
    rw [cat_total_coefficient_rewrite ho m₀ hb _ fun v boolean_component_weight hbv => by simp_all]
    simp only [conditional_restriction]
    by_cases h : N.to_function (fun v => (x v).1) = 0
    · simp [h]
    obtain ⟨u, hu⟩ := nonzero_coeff_implies_label_exists h
    have hbx : ∀ v, b (x v).1 = b (x o).1 := fun v => by rw [congrFun hu v, congrFun hu o, hb]
    cases hbo : b (x o).1
    · simp [fun v => (hbx v).trans hbo]
    · simp (config := {contextual := true}) [hbo, of_finset_x]
  refine e1.trans ((entropy_weighted_boolean_decomposition φ hT (b := fun _ => b) (S := S) (m₀ := m₀)
    (fun x hx v => by obtain ⟨u, rfl⟩ := nonzero_coeff_implies_label_exists hx; exact hb u v)
    fun v a => if v = o then w a else 0).trans ?_)
  exact congrArg (φ.sup_valuation_ratio N.to_function)
    (funext fun v => funext fun a => by by_cases boolean_component_weight : v = o <;> simp [boolean_component_weight])

end cat
end embedding_data_embedding_scheme_construction
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
