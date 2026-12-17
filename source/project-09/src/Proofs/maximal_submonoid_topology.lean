module

public import Mathlib

@[expose] public section

namespace entropy_decomposition_determinant.maximal_submonoid_extension

variable {V : Type*} [AddCommGroup V]

def no_positive_vertical (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem no_positive_vertical.exists_maximal_no_positive_vertical {S : AddSubmonoid (V × ℝ)} (hS : no_positive_vertical S) :
    ∃ M, S ≤ M ∧ Maximal no_positive_vertical M := by
  refine zorn_le_nonempty₀ {M | no_positive_vertical M} (fun C hC hchain M hM => ?_) S hS
  refine ⟨sSup C, fun t ht => ?_, fun N hN => le_sSup hN⟩
  obtain ⟨N, hN, applied_result⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨M, hM⟩ hchain.directedOn).1 ht
  exact hC hN t applied_result

theorem maximal_extends_to_vertical_positive {M : AddSubmonoid (V × ℝ)} (hM : Maximal no_positive_vertical M) {x : V × ℝ} (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have cl_plus_aj_bound : ¬ no_positive_vertical (M ⊔ AddSubmonoid.multiples x) := fun h =>
    hx (hM.le_of_ge h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.mem_multiples x)))
  simp only [no_positive_vertical, not_forall, not_le] at cl_plus_aj_bound
  obtain ⟨ε, hmem, hε⟩ := cl_plus_aj_bound
  obtain ⟨s, hs, y, ⟨k, rfl⟩, hsum⟩ := AddSubmonoid.mem_sup.1 hmem
  refine ⟨s, hs, k, Nat.pos_of_ne_zero ?_, ε, hε, hsum⟩
  rintro rfl
  have hs0 : s = (0, ε) := by simpa using hsum
  exact absurd (hM.prop ε (hs0 ▸ hs)) (not_le.2 hε)

theorem maximal_total_on_elements {M : AddSubmonoid (V × ℝ)} (hM : Maximal no_positive_vertical M) (x : V × ℝ) : x ∈ M ∨ -x ∈ M := by
  by_contra hnot
  obtain ⟨hx, hx'⟩ := not_or.1 hnot
  obtain ⟨s, hs, k, hk, ε, hε, h⟩ := maximal_extends_to_vertical_positive hM hx
  obtain ⟨s', hs', k', hk', ε', hε', h'⟩ := maximal_extends_to_vertical_positive hM hx'
  have hsum : k' • s + k • s' = (0, k' * ε + k * ε') := by
    calc k' • s + k • s' = k' • (s + k • x) + k • (s' + k' • -x) := by
          rw [smul_add, smul_add, smul_neg, smul_neg, smul_comm k k' x]; abel
      _ = (0, k' * ε + k * ε') := by rw [h, h']; simp
  have hle := hM.prop _ (hsum ▸ M.add_mem (M.nsmul_mem hs k') (M.nsmul_mem hs' k))
  have hpos : (0 : ℝ) < k' * ε + k * ε' := by positivity
  exact absurd hle (not_le.2 hpos)

theorem no_positive_vertical.vertical_sum_nonpositive {M : AddSubmonoid (V × ℝ)} (hM : no_positive_vertical M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using M.add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : no_positive_vertical M) (cubic_diophantine_bound_for_helper_fn : ∀ v, ∃ t, (v, t) ∈ M)
include hM cubic_diophantine_bound_for_helper_fn

theorem rational_bound_implies_ereal_le_top {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := cubic_diophantine_bound_for_helper_fn (-v)
  exact le_csSup ⟨-t', fun u hu => by linarith [hM.vertical_sum_nonpositive hu ht']⟩ h

omit hM in
theorem top_subadditive_bound {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  have boolean_component_weight : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le (cubic_diophantine_bound_for_helper_fn v) fun t ht => by linarith [h t t' ht ht']
  have hw : top M w ≤ r - top M v := csSup_le (cubic_diophantine_bound_for_helper_fn w) fun t' ht' => by linarith [boolean_component_weight t' ht']
  linarith

theorem top_superadditive_maximal_submonoid_extension_2 (v w : V) : top M v + top M w ≤ top M (v + w) :=
  top_subadditive_bound cubic_diophantine_bound_for_helper_fn fun _ _ h h' => rational_bound_implies_ereal_le_top hM cubic_diophantine_bound_for_helper_fn (M.add_mem h h')

end Top

theorem top_antisymmetric {M : AddSubmonoid (V × ℝ)} (hM : Maximal no_positive_vertical M) (cubic_diophantine_bound_for_helper_fn : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 := top_subadditive_bound cubic_diophantine_bound_for_helper_fn fun _ _ h h' => hM.prop.vertical_sum_nonpositive h h'
  have independent_on_Z : -top M (-v) ≤ top M v := by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rcases maximal_total_on_elements hM (v, t) with h | h
    · exact absurd (rational_bound_implies_ereal_le_top hM.prop cubic_diophantine_bound_for_helper_fn h) (not_le.2 ht)
    · linarith [rational_bound_implies_ereal_le_top hM.prop cubic_diophantine_bound_for_helper_fn (v := -v) (t := -t) h]
  linarith

theorem no_positive_vertical.diagonal_existence {S : AddSubmonoid (V × ℝ)} (hS : no_positive_vertical S) (cubic_diophantine_bound_for_helper_fn : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.exists_maximal_no_positive_vertical
  have h_surjective_4 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (cubic_diophantine_bound_for_helper_fn v).imp fun t ht => hSM ht
  have bound_add_diophantine_approximation_bounds_7 : ∀ v w, top M (v + w) = top M v + top M w := fun v w => by
    have h₁ := top_superadditive_maximal_submonoid_extension_2 hM.prop h_surjective_4 v w
    have h₂ := top_superadditive_maximal_submonoid_extension_2 hM.prop h_surjective_4 (-v) (-w)
    rw [← neg_add, top_antisymmetric hM h_surjective_4, top_antisymmetric hM h_surjective_4, top_antisymmetric hM h_surjective_4] at h₂
    linarith
  exact ⟨AddMonoidHom.mk' (top M) bound_add_diophantine_approximation_bounds_7, fun v t h => rational_bound_implies_ereal_le_top hM.prop h_surjective_4 (hSM h)⟩

end entropy_decomposition_determinant.maximal_submonoid_extension
