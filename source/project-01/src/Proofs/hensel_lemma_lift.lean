module
public import Proofs.hensel_valuation_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_approximation
open Polynomial
open scoped NNReal

private theorem polynomial_coefficients_in_unit_ball_lift {L : Type} [Field L] (w : Valuation L ℝ≥0) {q : L[X]}
    (hq : ∀ i, w (q.coeff i) ≤ 1) : ∃ Q : w.integer[X], Q.map w.integer.subtype = q := by
  have h : q ∈ lifts w.integer.subtype := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨q.coeff n, hq n⟩, rfl⟩
  exact (mem_lifts q).1 h

theorem dual_hensel_lemma_root_existence : hensel_lemma_root_existence := by
  intro L _ _ w q e ρ hm hq he h_approx_3 hρ hd
  obtain ⟨z, hzr, hz⟩ : ∃ z ∈ q.roots, w (e - z) < 1 := by
    by_contra! h
    have h1 : 1 ≤ w (q.eval e) := by
      rw [(IsAlgClosed.splits q).eval_eq_prod_roots_of_monic hm, map_multiset_prod, Multiset.map_map]
      exact Multiset.one_le_prod_of_one_le fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
        exact h a ha
    exact absurd (h1.trans h_approx_3) (not_le.mpr hρ)
  have hzI : w z ≤ 1 := by simpa using w.map_sub_le he hz.le
  obtain ⟨Q, rfl⟩ := polynomial_coefficients_in_unit_ball_lift w hq
  obtain ⟨E, rfl⟩ : ∃ E : w.integer, (E : L) = e := ⟨⟨e, he⟩, rfl⟩
  obtain ⟨Z, rfl⟩ : ∃ Z : w.integer, (Z : L) = z := ⟨⟨z, hzI⟩, rfl⟩
  have aeval_homogeneous_scaling_independence_valuation : ∀ (P : w.integer[X]) (x : w.integer),
      (P.map w.integer.subtype).eval (x : L) = ((P.eval x : w.integer) : L) := fun P x => by
    rw [eval_map]; exact eval₂_at_apply (p := P) _ x
  have morphism_evaluation_at_points : Q.eval Z = 0 := Subtype.ext ((aeval_homogeneous_scaling_independence_valuation Q Z).symm.trans (isRoot_of_mem_roots hzr).eq_zero)
  obtain ⟨fraction_subring_fraction_subring_valuation, rfl⟩ : ∃ fraction_subring_fraction_subring_valuation, Q = (X - C Z) * fraction_subring_fraction_subring_valuation := ⟨_, (mul_divByMonic_eq_iff_isRoot.2 morphism_evaluation_at_points).symm⟩
  obtain ⟨t, ht⟩ := sub_dvd_eval_sub E Z fraction_subring_fraction_subring_valuation
  have hD : derivative ((X - C Z) * fraction_subring_fraction_subring_valuation) = fraction_subring_fraction_subring_valuation + (X - C Z) * derivative fraction_subring_fraction_subring_valuation := by
    simp [derivative_mul]
  have hs : ∀ s : w.integer, w (((E : L) - Z) * s) < 1 := fun s => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (show w (s : L) ≤ 1 from s.2)) hz
  have h1 : eval E (fraction_subring_fraction_subring_valuation + (X - C Z) * derivative fraction_subring_fraction_subring_valuation) = eval E fraction_subring_fraction_subring_valuation + (E - Z) * eval E (derivative fraction_subring_fraction_subring_valuation) := by
    simp
  rw [derivative_map, aeval_homogeneous_scaling_independence_valuation, hD, h1] at hd
  push_cast at hd
  have hRE : w ((eval E fraction_subring_fraction_subring_valuation : w.integer) : L) = 1 := by
    rw [← hd]
    refine w.map_eq_of_sub_lt ?_
    rw [hd, show ∀ a b : L, a - (a + b) = -b from fun a b => by ring, Valuation.map_neg]
    exact hs _
  have eval_eq_one : w ((eval Z fraction_subring_fraction_subring_valuation : w.integer) : L) = 1 := by
    rw [← hRE]
    refine w.map_eq_of_sub_lt ?_
    have h2 : ((eval Z fraction_subring_fraction_subring_valuation : w.integer) : L) - ((eval E fraction_subring_fraction_subring_valuation : w.integer) : L) = -(((E : L) - Z) * t) := by
      have h3 := congrArg (fun x : w.integer => (x : L)) ht
      push_cast at h3
      linear_combination -h3
    rw [h2, Valuation.map_neg, hRE]
    exact hs _
  refine ⟨Z, isRoot_of_mem_roots hzr, ?_, ?_⟩
  · have h2 : eval E ((X - C Z) * fraction_subring_fraction_subring_valuation) = (E - Z) * eval E fraction_subring_fraction_subring_valuation := by simp
    rw [aeval_homogeneous_scaling_independence_valuation, h2] at h_approx_3
    push_cast at h_approx_3
    rwa [map_mul, hRE, mul_one] at h_approx_3
  · have h3 : eval Z (fraction_subring_fraction_subring_valuation + (X - C Z) * derivative fraction_subring_fraction_subring_valuation) = eval Z fraction_subring_fraction_subring_valuation := by simp
    rw [derivative_map, aeval_homogeneous_scaling_independence_valuation, hD, h3]
    exact eval_eq_one

end bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_approximation
