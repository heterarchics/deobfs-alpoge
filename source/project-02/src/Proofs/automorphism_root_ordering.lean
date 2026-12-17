import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.root_factor_ordering

open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms Complex

private lemma root_factor_membership {d : ℕ} {u v : Fin d → ℂ}
    (h : ∏ i, (X - C (u i)) = ∏ i, (X - C (v i))) (p : Fin d) : ∃ i, u p = v i := by
  have h1 : (∏ i, (X - C (v i))).eval (u p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, -, hi⟩ := h1
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

private lemma real_part_monotone_in_index {d : ℕ} (R : braid_monodromy_data d) (b : finite_dg_structure d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re :=
  (Prod.Lex.toLex_le_toLex'.1 ((R.sorted b).monotone h)).1

private lemma pairwise_filter_split {d : ℕ} : ∀ (L : List (Fin d)) (p : Fin d), L.Pairwise (· < ·) →
    p ∈ L → L.filter (fun q => decide (q ≤ p)) = L.filter (fun q => decide (q < p)) ++ [p]
  | [], p, _, hp => by simp at hp
  | a :: L, p, hL, hp => by
    rw [List.pairwise_cons] at hL
    rcases lt_trichotomy a p with h | h | h
    · have hp' : p ∈ L := by
        rcases List.mem_cons.1 hp with h' | h'
        · exact absurd h' (ne_of_gt h)
        · exact h'
      simp [h.le, h, pairwise_filter_split L p hL.2 hp']
    · subst h
      have h1 : L.filter (fun q => decide (q ≤ a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using hL.1 q hq
      have h2 : L.filter (fun q => decide (q < a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using (hL.1 q hq).le
      simp [h1, h2]
    · exfalso
      rcases List.mem_cons.1 hp with h' | h'
      · exact (ne_of_gt h) h'.symm
      · exact lt_asymm (hL.1 p h') h

private lemma leq_factorization {d : ℕ} (p : Fin d) :
    involution_of_finset (Finset.univ.filter (· ≤ p)) = involution_of_finset (Finset.univ.filter (· < p)) * gen p := by
  unfold involution_of_finset product_eval
  have e1 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· ≤ p))) =
      (List.finRange d).filter (fun q => decide (q ≤ p)) := by
    apply List.filter_congr; intro q _; simp
  have e2 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· < p))) =
      (List.finRange d).filter (fun q => decide (q < p)) := by
    apply List.filter_congr; intro q _; simp
  rw [e1, e2, pairwise_filter_split _ p (List.pairwise_lt_finRange d) (List.mem_finRange p)]
  simp

theorem automorphism_triviality_root_factor_ordering (hC : matrix_data_bundle) {d : ℕ} (R : braid_monodromy_data d) (x : ℝ → finite_dg_structure d)
    (Z : ℝ → Fin d → ℂ) (c : Fin d → ℂ) (ρ : Fin d → ℝ) (g : MulAut (Order.involution_group d)) (hx : Continuous x)
    (morphism_evaluation_at_points : ∀ θ, pad_with_N (x θ).1 = ∏ i, (X - C (Z θ i))) (hρ : ∀ θ i, ‖Z θ i - c i‖ ≤ ρ i)
    (hsep : ∀ i j, i ≠ j → (c i).re + ρ i < (c j).re - ρ j ∨ (c j).re + ρ j < (c i).re - ρ i)
    (hg : monodromy_around_circle R.K x g) : g = 1 := by
  have opaque_X_property_from_group_data : ∀ θ p, ∃ i, R.y (x θ) p = Z θ i := fun θ p =>
    root_factor_membership ((R.prod (x θ)).symm.trans (morphism_evaluation_at_points θ)) p
  have h_norm_bound_5 : ∀ θ k, (c k).re - ρ k ≤ (Z θ k).re ∧ (Z θ k).re ≤ (c k).re + ρ k := by
    intro θ k
    have h1 := (abs_re_le_norm (Z θ k - c k)).trans (hρ θ k)
    rw [sub_re] at h1
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have h_delta_bound_3 : ∀ k, 0 ≤ ρ k := fun k => (norm_nonneg _).trans (hρ 0 k)
  choose τ hτ using opaque_X_property_from_group_data 0
  have h_coset_root : Function.Injective τ := fun p q h =>
    (R.sorted (x 0)).injective (by simp only [hτ, h])
  have h_injective_7 := Finite.injective_iff_surjective.1 h_coset_root
  have h_det_norm_lower_bound : ∃ a : ℝ, ∀ θ q, (R.y (x θ) q).re ≠ a := by
    refine ⟨1 + ∑ k, (|(c k).re| + |ρ k|), fun θ q hq => ?_⟩
    obtain ⟨k, hk⟩ := opaque_X_property_from_group_data θ q
    have h1 := (h_norm_bound_5 θ k).2
    have h2 : |(c k).re| + |ρ k| ≤ ∑ k, (|(c k).re| + |ρ k|) :=
      Finset.single_le_sum (f := fun k => |(c k).re| + |ρ k|) (fun k _ => by positivity)
        (Finset.mem_univ k)
    rw [hk] at hq
    linarith [le_abs_self (c k).re, le_abs_self (ρ k)]
  have hfix : ∀ p : Fin d, g (involution_of_finset (Finset.univ.filter (· ≤ p))) =
      involution_of_finset (Finset.univ.filter (· ≤ p)) := by
    intro p
    by_cases hp : (p : ℕ) + 1 < d
    · set p' : Fin d := ⟨p + 1, hp⟩ with h_p_def_3
      have hpp' : p < p' := Fin.lt_def.2 (by simp [p'])
      have kernel_nonzero : τ p ≠ τ p' := h_coset_root.ne (ne_of_lt hpp')
      have hle := real_part_monotone_in_index R (x 0) hpp'.le
      have primrec_snd_unpair := h_norm_bound_5 0 (τ p)
      have witt_vector_generator_root_height_bounds_3_2 := h_norm_bound_5 0 (τ p')
      rw [← hτ] at primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2
      have h_strip_separation : (c (τ p)).re + ρ (τ p) < (c (τ p')).re - ρ (τ p') := by
        rcases hsep _ _ kernel_nonzero with h | h
        · exact h
        · exfalso; linarith
      set a := ((c (τ p)).re + ρ (τ p) + ((c (τ p')).re - ρ (τ p'))) / 2 with ha
      have h_shift_degree_eq : ∀ θ q, (R.y (x θ) q).re ≠ a := by
        intro θ q hq
        obtain ⟨k, hk⟩ := opaque_X_property_from_group_data θ q
        rw [hk] at hq
        have from_membership := h_norm_bound_5 θ k
        obtain ⟨q', rfl⟩ := h_injective_7 k
        have tau_ne : τ q' ≠ τ p := by
          intro h; rw [h] at from_membership hq; linarith
        have h_tau_neq : τ q' ≠ τ p' := by
          intro h; rw [h] at from_membership hq; linarith
        have h1 : (c (τ p)).re + ρ (τ p) < (c (τ q')).re - ρ (τ q') := by
          rcases hsep _ _ tau_ne with h | h
          · exfalso; linarith [h_delta_bound_3 (τ p)]
          · exact h
        have h2 : (c (τ q')).re + ρ (τ q') < (c (τ p')).re - ρ (τ p') := by
          rcases hsep _ _ h_tau_neq with h | h
          · exact h
          · exfalso; linarith [h_delta_bound_3 (τ p')]
        have u1 := h_norm_bound_5 0 (τ q')
        rw [← hτ] at u1
        have integral_valued_implies_bounded_denominator : p < q' := by
          by_contra hh; have := real_part_monotone_in_index R (x 0) (not_lt.1 hh); linarith
        have norm_inv_two_rat_le_one : q' < p' := by
          by_contra hh; have := real_part_monotone_in_index R (x 0) (not_lt.1 hh); linarith
        rw [Fin.lt_def] at integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
        simp only [p'] at norm_inv_two_rat_le_one
        omega
      have h_set_eq_singleton : (Finset.univ.filter fun i => (R.y (x 0) i).re < a) =
          Finset.univ.filter (· ≤ p) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hq
          by_contra hh
          have h3 : p' ≤ q := Fin.le_def.2 (by have := Fin.lt_def.1 (not_le.1 hh); simp only [p']; omega)
          have := real_part_monotone_in_index R (x 0) h3
          linarith
        · intro hq
          have := real_part_monotone_in_index R (x 0) hq
          linarith
      have h := (hC d R x a g hx h_shift_degree_eq hg).2
      rw [h_set_eq_singleton] at h
      exact h
    · have hu : Finset.univ.filter (· ≤ p) = Finset.univ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [Fin.le_def]; omega
      obtain ⟨a, ha⟩ := h_det_norm_lower_bound
      rw [hu]
      exact (hC d R x a g hx ha hg).1
  have hgen : ∀ p : Fin d, g (gen p) = gen p := by
    intro p
    have hlt : g (involution_of_finset (Finset.univ.filter (· < p))) = involution_of_finset (Finset.univ.filter (· < p)) := by
      by_cases h0 : (p : ℕ) = 0
      · have he : Finset.univ.filter (· < p) = (∅ : Finset (Fin d)) := by
          ext q; simp [Fin.lt_def, h0]
        have h1 : involution_of_finset (∅ : Finset (Fin d)) = 1 := by simp [involution_of_finset, product_eval]
        rw [he, h1, map_one]
      · have he : Finset.univ.filter (· < p) =
            Finset.univ.filter (· ≤ (⟨p - 1, by omega⟩ : Fin d)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.lt_def, Fin.le_def]; omega
        rw [he]
        exact hfix _
    have h := hfix p
    rw [leq_factorization, map_mul, hlt] at h
    exact mul_left_cancel h
  have hm : g.toMonoidHom = (1 : MulAut (Order.involution_group d)).toMonoidHom :=
    PresentedGroup.ext fun i => by simpa [gen] using hgen i
  ext z
  exact DFunLike.congr_fun hm z

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.root_factor_ordering
