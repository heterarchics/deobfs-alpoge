import Mathlib
import Proofs.analytic_local_solutions
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

section Shift

variable {κ : Type}

private def mv_to_poly_shift_eval (z : κ → ℂ) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial (MvPolynomial κ ℂ) :=
  MvPolynomial.aeval fun i =>
    Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.C (z i)) * Polynomial.X

private lemma eval_shift_composition (z y : κ → ℂ) (t : ℂ) (c : MvPolynomial κ ℂ) :
    MvPolynomial.eval (y + t • z) c = ((mv_to_poly_shift_eval z c).map (MvPolynomial.eval y)).eval t := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [mv_to_poly_shift_eval]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, ← hp]
    congr 1
    simp [mv_to_poly_shift_eval]
    ring

private def pushforward_coefficients (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (k : ℕ) :
    Polynomial (MvPolynomial κ ℂ) :=
  ∑ n ∈ Finset.range (P.natDegree + 1),
    Polynomial.C ((mv_to_poly_shift_eval z (P.coeff n)).coeff k) * Polynomial.X ^ n

private def shift_degree_bound_symmetric_matrix_foundation (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) : ℕ :=
  (Finset.range (P.natDegree + 1)).sup fun n => (mv_to_poly_shift_eval z (P.coeff n)).natDegree + 1

private lemma coeff_degree_lt_bound (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) {n : ℕ}
    (hn : n ∈ Finset.range (P.natDegree + 1)) :
    (mv_to_poly_shift_eval z (P.coeff n)).natDegree < shift_degree_bound_symmetric_matrix_foundation z P :=
  Nat.lt_of_succ_le
    (Finset.le_sup (f := fun n => (mv_to_poly_shift_eval z (P.coeff n)).natDegree + 1) hn)

private lemma eval_coefficient_expansion (z y : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (k : ℕ) (Y : ℂ) :
    eval_mod_p (pushforward_coefficients z P k) y Y = ∑ n ∈ Finset.range (P.natDegree + 1),
      MvPolynomial.eval y ((mv_to_poly_shift_eval z (P.coeff n)).coeff k) * Y ^ n := by
  simp [eval_mod_p, pushforward_coefficients, Polynomial.map_sum, Polynomial.eval_finsetSum]

private lemma coeff_vanishes_beyond_bound_symmetric_matrix_foundation (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) {k : ℕ}
    (hk : shift_degree_bound_symmetric_matrix_foundation z P ≤ k) : pushforward_coefficients z P k = 0 := by
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_lt_of_le (coeff_degree_lt_bound z P hn) hk), map_zero, zero_mul]

private lemma taylor_expansion_in_shift (z y : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (t Y : ℂ) :
    eval_mod_p P (y + t • z) Y =
      ∑ k ∈ Finset.range (shift_degree_bound_symmetric_matrix_foundation z P), t ^ k * eval_mod_p (pushforward_coefficients z P k) y Y := by
  have h1 : eval_mod_p P (y + t • z) Y = ∑ n ∈ Finset.range (P.natDegree + 1),
      MvPolynomial.eval (y + t • z) (P.coeff n) * Y ^ n := by
    rw [eval_mod_p, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    simp [Polynomial.coeff_map]
  have h2 : ∀ n ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval (y + t • z) (P.coeff n) =
      ∑ k ∈ Finset.range (shift_degree_bound_symmetric_matrix_foundation z P),
        MvPolynomial.eval y ((mv_to_poly_shift_eval z (P.coeff n)).coeff k) * t ^ k := by
    intro n hn
    rw [eval_shift_composition, Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (coeff_degree_lt_bound z P hn))]
    simp [Polynomial.coeff_map]
  rw [h1, Finset.sum_congr rfl fun n hn => by rw [h2 n hn]]
  simp only [eval_coefficient_expansion, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => by ring

end Shift

theorem poincare_implication_alias : poincare_implication := by
  intro symmetric_matrix_foundation_3 κ _ W T x φ hW hx hinj hφ hP T_sub h_t_bound_2
  obtain ⟨P, hP0, hP⟩ := hP
  obtain ⟨v0, cons_le_sum_pairs⟩ := h_t_bound_2
  obtain ⟨n, hn⟩ : ∃ n, P.coeff n ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (Polynomial.ext fun m => by simpa using h m)
  obtain ⟨w, hw⟩ : ∃ w, MvPolynomial.eval w (P.coeff n) ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (MvPolynomial.funext fun w => by simpa using h w)
  obtain ⟨z, hz⟩ : ∃ z : κ → ℂ, x v0 + z = w := ⟨w - x v0, add_sub_cancel _ _⟩
  have hex : ∃ k, ∃ v ∈ T, (pushforward_coefficients z P k).map (MvPolynomial.eval (x v)) ≠ 0 := by
    by_contra h
    push Not at h
    have hw0 : ∀ Y, (P.map (MvPolynomial.eval w)).eval Y = 0 := by
      intro Y
      have h1 := taylor_expansion_in_shift z (x v0) P 1 Y
      rw [one_smul, hz] at h1
      rw [← eval_mod_p, h1]
      exact Finset.sum_eq_zero fun k _ => by simp [eval_mod_p, h k v0 cons_le_sum_pairs]
    have h0 : P.map (MvPolynomial.eval w) = 0 := Polynomial.funext fun Y => by simp [hw0 Y]
    exact hw (by simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff n) h0)
  classical
  refine ⟨pushforward_coefficients z P (Nat.find hex), Nat.find_spec hex, fun v boolean_component_weight => ?_⟩
  set k := Nat.find hex with hk
  have diag_conjugator_low_eigenvalue : ∀ j < k, ∀ Y, eval_mod_p (pushforward_coefficients z P j) (x v) Y = 0 := by
    intro j hj Y
    have h1 := Nat.find_min hex hj
    push Not at h1
    simp [eval_mod_p, h1 v boolean_component_weight]
  have h_degree_bound_28 : k < shift_degree_bound_symmetric_matrix_foundation z P := by
    by_contra h
    push Not at h
    obtain ⟨v', _, kernel_nonzero⟩ := Nat.find_spec hex
    exact kernel_nonzero (by rw [← hk, coeff_vanishes_beyond_bound_symmetric_matrix_foundation z P h, Polynomial.map_zero])
  have h_t_sub := T_sub boolean_component_weight
  obtain ⟨ψ, hψ, psi_eq_aeval, h_last_17⟩ := symmetric_matrix_foundation_3 κ x v (hx v h_t_sub) (hinj v h_t_sub)
  have has_deriv_at_smul_single : Tendsto (fun t : ℂ => x v + t • z) (𝓝 0) (𝓝 (x v)) := by
    have hc : Continuous fun t : ℂ => x v + t • z := by fun_prop
    simpa using hc.tendsto 0
  have hγ : Tendsto (fun t : ℂ => ψ (x v + t • z)) (𝓝 0) (𝓝 v) := by
    have h1 := hψ.continuousAt.tendsto.comp has_deriv_at_smul_single
    rwa [psi_eq_aeval.self_of_nhds] at h1
  have eventually_in_w : ∀ᶠ t in 𝓝 (0 : ℂ), ψ (x v + t • z) ∈ W := hγ.eventually (hW.mem_nhds h_t_sub)
  have h_sep_property : ∀ᶠ t in 𝓝 (0 : ℂ), x (ψ (x v + t • z)) = x v + t • z := has_deriv_at_smul_single.eventually h_last_17
  have tendsto_composed : Tendsto (fun t : ℂ => φ (ψ (x v + t • z))) (𝓝 0) (𝓝 (φ v)) :=
    (hφ v h_t_sub).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hγ, eventually_in_w⟩)
  let h : ℂ → ℂ := fun t => ∑ j ∈ Finset.Ico k (shift_degree_bound_symmetric_matrix_foundation z P),
    t ^ (j - k) * eval_mod_p (pushforward_coefficients z P j) (x v) (φ (ψ (x v + t • z)))
  have hmul : ∀ᶠ t in 𝓝 (0 : ℂ), t ^ k * h t = 0 := by
    filter_upwards [eventually_in_w, h_sep_property] with t ht hxt
    have h1 := hP _ ht
    rw [hxt, taylor_expansion_in_shift] at h1
    rw [← h1, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) h_degree_bound_28.le,
      Finset.sum_eq_zero fun j hj => by simp [diag_conjugator_low_eigenvalue j (Finset.mem_Ico.1 hj).2], zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.1 hj).1]
  have hcont : Tendsto h (𝓝 0) (𝓝 (∑ j ∈ Finset.Ico k (shift_degree_bound_symmetric_matrix_foundation z P),
      (0 : ℂ) ^ (j - k) * eval_mod_p (pushforward_coefficients z P j) (x v) (φ v))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    refine ((continuous_pow _).tendsto 0).mul ?_
    exact ((Polynomial.continuous _).tendsto (φ v)).comp tendsto_composed
  have hsum : ∑ j ∈ Finset.Ico k (shift_degree_bound_symmetric_matrix_foundation z P),
      (0 : ℂ) ^ (j - k) * eval_mod_p (pushforward_coefficients z P j) (x v) (φ v) =
        eval_mod_p (pushforward_coefficients z P k) (x v) (φ v) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      have hpos : j - k ≠ 0 := by
        have := (Finset.mem_Ico.1 hj).1
        omega
      simp [zero_pow hpos]
    · intro hk'
      exact absurd (Finset.mem_Ico.2 ⟨le_rfl, h_degree_bound_28⟩) hk'
  have house_zero_eq_zero_house_function_and_theta_polynomials : h =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
    filter_upwards [nhdsWithin_le_nhds hmul, self_mem_nhdsWithin] with t ht height_of_finite_family_nonneg
    exact (mul_eq_zero.1 ht).resolve_left (pow_ne_zero _ height_of_finite_family_nonneg)
  have hlim := tendsto_nhds_unique (hcont.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' house_zero_eq_zero_house_function_and_theta_polynomials.symm)
  rw [hsum] at hlim
  exact hlim

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
