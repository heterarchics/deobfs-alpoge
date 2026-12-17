import Proofs.vanishing_order_bump_functions

open MeasureTheory Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core

section
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma vanishing_on_open_set_analytic_approximation_and_vanishing {U : structure_with_polynomial_data X n} {f : X → ℂ} {x : X} {m : ℕ} (hx : x ∈ U.Ω)
    (hm : 0 < m) (h : U.integral_element_at_point f x m) : f x = 0 := by
  obtain ⟨C, hC⟩ := h
  have hle := hC.self_of_nhdsWithin hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at hle
  exact norm_le_zero_iff.mp hle

private lemma nonzero_section_on_positive_measure_set (f_is_additive : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.connected_branch_chart)
    {φ : X → ℝ} {σ : X → ℂ} (hσ : σ ∈ U.bounded_function_subalgebra φ) (h_sigma_exists_2 : σ ≠ 0) {S : Set X} (hS : S ⊆ U.Ω)
    (hvol : volume (U.p '' S) ≠ 0) : ∃ w ∈ S, σ w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hx : ∃ x ∈ U.Ω, σ x ≠ 0 := by
    by_contra h
    push Not at h
    apply h_sigma_exists_2
    funext x
    by_cases hx : x ∈ U.Ω
    · exact h x hx
    · exact hσ.2.1 x hx
  have h_ideal_membership_5 := ((f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hx).2
  exact hvol (measure_mono_null (image_mono (t := {x ∈ U.Ω | σ x = 0}) fun w hw => ⟨hS hw, hcon w hw⟩) h_ideal_membership_5)

end

theorem main_theorem_prop_o : prop_o_analytic_approximation_and_vanishing := by
  classical
  intro f_is_additive _ hbound n c μ t X _ U Λ hU hΛ hμ ht hvol
  let Chain : ℕ → Prop := fun r => ∃ x : Fin r → X, ∀ i, x i ∈ U.Ω ∧ U.combinatorial_structure_probabilistic_independence_bounds_2 c (x i) (t * μ) ∧
    ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.bounded_function_subalgebra ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.integral_element_at_point σ (x j) (k * μ)
  set N := ⌈U.atom_2 (Λ + (c / t : ℝ) • U.α)⌉₊
  have hle : ∀ r, Chain r → r ≤ N := by
    rintro r ⟨x, hx⟩
    have hb := hbound n c μ t r X U Λ x hU hΛ ht hx
    have house_pow_le_pow_house : (1 : ℝ) ≤ (μ : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast hμ)
    have hr : (r : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg r) house_pow_le_pow_house) (hb.trans (Nat.le_ceil _))
    exact_mod_cast hr
  have h0 : Chain 0 := ⟨Fin.elim0, fun i => i.elim0⟩
  obtain ⟨r, h_def_4⟩ : ∃ r, r = Nat.findGreatest Chain N := ⟨_, rfl⟩
  have hr : Chain r := h_def_4 ▸ Nat.findGreatest_spec (Nat.zero_le N) h0
  obtain ⟨x, hx⟩ := hr
  refine ⟨r, x, ?_, fun i => (hx i).1, hbound n c μ t r X U Λ x hU hΛ ht hx, ?_⟩
  · intro i j hij
    by_contra kernel_nonzero
    have key : ∀ a b : Fin r, a < b → x a ≠ x b := by
      intro a b hab heq
      obtain ⟨-, -, k, hk, σ, -, decomp_partition, h_homogeneous_in_set⟩ := hx b
      have := vanishing_on_open_set_analytic_approximation_and_vanishing (hx a).1 (Nat.mul_pos hk hμ) (h_homogeneous_in_set a hab)
      exact decomp_partition (heq ▸ this)
    rcases lt_or_gt_of_ne kernel_nonzero with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ cubic_diophantine_bound_for_helper_fn
    by_contra h_sigma_exists_2
    obtain ⟨w, ⟨hf_witness_2, h_pos_weight⟩, hw⟩ :=
      nonzero_section_on_positive_measure_set f_is_additive hU hσ h_sigma_exists_2 (fun w hw => hw.1) hvol
    have hnext : Chain (r + 1) := by
      refine ⟨fun i => if h : (i : ℕ) < r then x ⟨i, h⟩ else w, fun i => ?_⟩
      by_cases hi : (i : ℕ) < r
      · obtain ⟨hm, hj, k', hk', σ', hσ', kernel_nonzero, h_homogeneous_in_set⟩ := hx ⟨i, hi⟩
        simp only [hi, ↓reduceDIte]
        refine ⟨hm, hj, k', hk', σ', hσ', kernel_nonzero, fun j hj => ?_⟩
        have hji : (j : ℕ) < i := hj
        have iterated_ratio_eq_g : (j : ℕ) < r := hji.trans hi
        simp only [iterated_ratio_eq_g, ↓reduceDIte]
        exact h_homogeneous_in_set ⟨j, iterated_ratio_eq_g⟩ hji
      · simp only [hi, ↓reduceDIte]
        refine ⟨hf_witness_2, h_pos_weight, k, hk, σ, hσ, hw, fun j hj => ?_⟩
        have iterated_ratio_eq_g : (j : ℕ) < r := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp i.isLt)
        simp only [iterated_ratio_eq_g, ↓reduceDIte]
        exact cubic_diophantine_bound_for_helper_fn ⟨j, iterated_ratio_eq_g⟩
    exact Nat.findGreatest_is_greatest (h_def_4 ▸ Nat.lt_succ_self r) (hle _ hnext) hnext

end bounded_height_framework.height_bound_conjectures_2.Core
