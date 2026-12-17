import Proofs.composite_algebraic_frame

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

private lemma pairwise_filter_split {d : ℕ} (col : Fin d → ℕ) (t : ℕ) :
    ∀ l : List (Fin d), l.Pairwise (fun i j => col i ≤ col j) →
      l.filter (fun i => decide (col i ≤ t)) =
        l.filter (fun i => decide (col i < t)) ++ l.filter (fun i => decide (col i = t))
  | [], _ => rfl
  | i :: l, hl => by
    rw [List.pairwise_cons] at hl
    have ih := pairwise_filter_split col t l hl.2
    rcases lt_trichotomy (col i) t with h | h | h
    · have h1 : col i ≤ t := h.le
      have h2 : col i ≠ t := h.ne
      simp [h, h1, h2, ih]
    · have hnil : l.filter (fun i => decide (col i < t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        have := hl.1 j hj
        simp only [decide_eq_true_eq, not_lt]
        omega
      rw [hnil] at ih
      simp [h, hnil, ih]
    · have h1 : ¬col i ≤ t := by omega
      have h2 : col i ≠ t := by omega
      have h3 : ¬col i < t := by omega
      simp [h1, h2, h3, ih]

private lemma card_split_monotone {d : ℕ} (col : Fin d → ℕ) (hcol : Monotone col) (t : ℕ) :
    involution_of_finset ({i | col i ≤ t} : Finset (Fin d)) =
      involution_of_finset ({i | col i < t} : Finset (Fin d)) * involution_of_finset ({i | col i = t} : Finset (Fin d)) := by
  unfold involution_of_finset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [pairwise_filter_split col t _ ((List.pairwise_lt_finRange d).imp fun h => hcol h.le)]
  simp [product_eval, List.map_append, List.prod_append]

theorem cond_a_implies_k_root_continuity_and_factorization_3 : cond_a_implies_k_root_continuity_and_factorization_2 := by
  intro forall_transfer d R x L a col φ ha hx hcols h_col_exists hφ t
  have key : ∀ s : ℕ, φ (involution_of_finset ({i | col i ≤ s} : Finset (Fin d))) = involution_of_finset {i | col i ≤ s} := by
    intro s
    have avoid : ∀ θ i, (R.y (x θ) i).re ≠ a (s + 1) := by
      intro θ i heq
      obtain ⟨col', hc'⟩ := hcols θ
      have hb := (hc'.2 i).2
      rw [heq] at hb
      have h1 := ha.lt_iff_lt.mp hb.1
      have h2 := ha.lt_iff_lt.mp hb.2
      omega
    have h := (forall_transfer.std_index_map d R x (a (s + 1)) φ hx avoid hφ).2
    have h_set_eq_singleton : (Finset.univ.filter fun i => (R.y (x 0) i).re < a (s + 1)) =
        Finset.univ.filter fun i => col i ≤ s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hb := (h_col_exists.2 i).2
      constructor
      · intro hi
        by_contra hc
        have : a (s + 1) ≤ a (col i) := ha.monotone (by omega)
        linarith [hb.1]
      · intro hi
        have : a (col i + 1) ≤ a (s + 1) := ha.monotone (by omega)
        linarith [hb.2]
    rwa [h_set_eq_singleton] at h
  have hlt : φ (involution_of_finset ({i | col i < t} : Finset (Fin d))) = involution_of_finset {i | col i < t} := by
    cases t with
    | zero =>
      have : (Finset.univ.filter fun i : Fin d => col i < 0) = ∅ := by ext i; simp
      rw [this]
      have h1 : involution_of_finset (∅ : Finset (Fin d)) = 1 := by simp [involution_of_finset, product_eval]
      rw [h1, map_one]
    | succ s =>
      have : (Finset.univ.filter fun i => col i < s + 1) = Finset.univ.filter fun i => col i ≤ s := by
        ext i; simp
      rw [this]
      exact key s
  refine ⟨key t, ?_⟩
  have h := key t
  rw [card_split_monotone col h_col_exists.1 t, map_mul, hlt] at h
  exact mul_left_cancel h

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
