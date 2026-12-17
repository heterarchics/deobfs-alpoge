module

public import Mathlib

@[expose] public section

namespace entropy_decomposition_determinant.maximal_submonoid_extension

variable {V : Type*} [AddCommGroup V]

def no_positive_vertical (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem no_positive_vertical.maximal_extension_existence {S : AddSubmonoid (V × ℝ)} (hS : no_positive_vertical S) :
    ∃ M, S ≤ M ∧ Maximal no_positive_vertical M := by
  refine zorn_le_nonempty₀ {M : AddSubmonoid (V × ℝ) | no_positive_vertical M} ?_ S hS
  intro c hc hch N hN
  refine ⟨sSup c, fun t ht => ?_, fun _ hP => le_sSup hP⟩
  obtain ⟨P, hP, htP⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨N, hN⟩ hch.directedOn).1 ht
  exact hc hP t htP

theorem maximal_addsubmonoid_extension {M : AddSubmonoid (V × ℝ)} (hM : Maximal no_positive_vertical M) {x : V × ℝ}
    (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have hng : ¬ no_positive_vertical (M ⊔ AddSubmonoid.closure {x}) := fun h =>
    hx (hM.2 h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)))
  simp only [no_positive_vertical, not_forall, not_le] at hng
  obtain ⟨t, ht, hpos⟩ := hng
  obtain ⟨s, hs, y, hy, hsum⟩ := AddSubmonoid.mem_sup.1 ht
  obtain ⟨k, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 hy
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_smul, add_zero] at hsum
    exact absurd (hM.1 t (hsum ▸ hs)) (not_le.2 hpos)
  · exact ⟨s, hs, k, hk, t, hpos, hsum⟩

theorem maximal_addsubmonoid_total {M : AddSubmonoid (V × ℝ)} (hM : Maximal no_positive_vertical M) (x : V × ℝ) :
    x ∈ M ∨ -x ∈ M := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨s, hs, k, hk, ε, hε, h1⟩ := maximal_addsubmonoid_extension hM hc.1
  obtain ⟨s', hs', k', hk', ε', hε', h2⟩ := maximal_addsubmonoid_extension hM hc.2
  have hmem : k' • s + k • s' ∈ M := add_mem (nsmul_mem hs _) (nsmul_mem hs' _)
  have heq : k' • s + k • s' = ((0 : V), (k' * ε + k * ε' : ℝ)) := by
    have : k' • (s + k • x) + k • (s' + k' • -x) = k' • s + k • s' := by
      simp only [smul_add, smul_neg]
      rw [smul_comm k' k x]
      abel
    rw [← this, h1, h2]
    ext <;> simp
  have hle := hM.1 _ (heq ▸ hmem)
  have from_membership : (0 : ℝ) < k := by exact_mod_cast hk
  have transfer_prop_a : (0 : ℝ) < k' := by exact_mod_cast hk'
  nlinarith [mul_pos transfer_prop_a hε, mul_pos from_membership hε']

theorem no_positive_vertical.maximal_addsubmonoid_neg_pair_bound {M : AddSubmonoid (V × ℝ)} (hM : no_positive_vertical M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : no_positive_vertical M) (cubic_diophantine_bound_for_helper_fn : ∀ v, ∃ t, (v, t) ∈ M)
include hM cubic_diophantine_bound_for_helper_fn

theorem top_lower_bound {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := cubic_diophantine_bound_for_helper_fn (-v)
  exact le_csSup ⟨-t', fun s (hs : (v, s) ∈ M) => by linarith [hM.maximal_addsubmonoid_neg_pair_bound hs ht']⟩ h

omit hM in
theorem top_add_le_of_pairwise_bound {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  obtain ⟨a, ha⟩ := cubic_diophantine_bound_for_helper_fn v
  obtain ⟨b, hb⟩ := cubic_diophantine_bound_for_helper_fn w
  have h1 : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le ⟨a, ha⟩ fun t (ht : (v, t) ∈ M) => by linarith [h t t' ht ht']
  have h2 : top M w ≤ r - top M v :=
    csSup_le ⟨b, hb⟩ fun t' (ht' : (w, t') ∈ M) => by linarith [h1 t' ht']
  linarith

theorem top_superadditive_maximal_submonoid_extension_3 (v w : V) : top M v + top M w ≤ top M (v + w) :=
  top_add_le_of_pairwise_bound cubic_diophantine_bound_for_helper_fn fun _ _ ht ht' => top_lower_bound hM cubic_diophantine_bound_for_helper_fn (add_mem ht ht')

end Top

theorem top_neg_of_maximal {M : AddSubmonoid (V × ℝ)} (hM : Maximal no_positive_vertical M)
    (cubic_diophantine_bound_for_helper_fn : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 :=
    top_add_le_of_pairwise_bound cubic_diophantine_bound_for_helper_fn fun _ _ ht ht' => hM.1.maximal_addsubmonoid_neg_pair_bound ht ht'
  refine le_antisymm (by linarith) (le_of_not_gt fun hlt => ?_)
  obtain ⟨t, h1, h2⟩ := exists_between (show top M v < -top M (-v) by linarith)
  rcases maximal_addsubmonoid_total hM (v, t) with h | h
  · linarith [top_lower_bound hM.1 cubic_diophantine_bound_for_helper_fn h]
  · linarith [top_lower_bound hM.1 cubic_diophantine_bound_for_helper_fn (show (-v, -t) ∈ M from h)]

theorem no_positive_vertical.exists_diagonal_extension {S : AddSubmonoid (V × ℝ)} (hS : no_positive_vertical S)
    (cubic_diophantine_bound_for_helper_fn : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.maximal_extension_existence
  have h_eval_zero_16 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (cubic_diophantine_bound_for_helper_fn v).imp fun _ h => hSM h
  have bound_add_diophantine_approximation_bounds_7 : ∀ v w, top M (v + w) = top M v + top M w := by
    intro v w
    have h1 := top_superadditive_maximal_submonoid_extension_3 hM.1 h_eval_zero_16 v w
    have h2 := top_superadditive_maximal_submonoid_extension_3 hM.1 h_eval_zero_16 (-v) (-w)
    rw [← neg_add, top_neg_of_maximal hM h_eval_zero_16, top_neg_of_maximal hM h_eval_zero_16, top_neg_of_maximal hM h_eval_zero_16] at h2
    linarith
  exact ⟨AddMonoidHom.mk' (top M) bound_add_diophantine_approximation_bounds_7, fun v t h => top_lower_bound hM.1 h_eval_zero_16 (hSM h)⟩

end entropy_decomposition_determinant.maximal_submonoid_extension
