import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.truncated_exp_approximation

namespace invariant_function_structure
namespace Core
namespace gamma_log_derivative

open Complex Filter Topology MeasureTheory

theorem log_deriv_gamma_seq (n : ℕ) (hn : n ≠ 0) (s : ℂ) (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    logDeriv (fun z => GammaSeq z n) s =
      (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), 1 / (s + j) := by
  have hsj : ∀ j : ℕ, s + (j : ℂ) ≠ 0 := fun j h => hs j (by linear_combination h)
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hP : ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hsj j
  have house_pow_le_pow_house : (n : ℂ) ^ s ≠ 0 := by
    rw [cpow_def_of_ne_zero hn']; exact exp_ne_zero _
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h_degree_mono : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl hn')
  have hA : logDeriv (fun z : ℂ => (n : ℂ) ^ z) s = (Real.log n : ℂ) := by
    have hd := (hasDerivAt_id s).const_cpow (c := (n : ℂ)) (Or.inl hn')
    simp only [id] at hd
    rw [logDeriv_apply, hd.deriv]
    rw [ofReal_log (Nat.cast_nonneg n)]
    simp only [id, mul_one]
    push_cast
    field_simp
  have H_product_rule : logDeriv (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) s =
      ∑ j ∈ Finset.range (n + 1), 1 / (s + j) := by
    rw [logDeriv_fun_prod (fun j _ => hsj j) (fun j _ => by fun_prop)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [logDeriv_apply, deriv_add_const, deriv_id'']
  have h_sum_elim_eq : (fun z => GammaSeq z n) = fun z =>
      (n : ℂ) ^ z * ((n.factorial : ℕ) : ℂ) / ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ)) := by
    funext z; rfl
  rw [h_sum_elim_eq, logDeriv_fun_div (f := fun z : ℂ => (n : ℂ) ^ z * ((n.factorial : ℕ) : ℂ))
      (g := fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) s (mul_ne_zero house_pow_le_pow_house hfac) hP
      (h_degree_mono.mul_const _) (by fun_prop),
    logDeriv_mul_const (f := fun z : ℂ => (n : ℂ) ^ z) s _ hfac, hA, H_product_rule]

theorem gamma_seq_log_deriv_tends_to_digamma (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), 1 / (s + j)) atTop
      (𝓝 (digamma s)) := by
  set U : Set ℂ := {z : ℂ | s.re / 2 < z.re ∧ z.re < s.re + 1} with submatrix_def
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hsU : s ∈ U := ⟨by linarith, by linarith⟩
  have hunif := (gamma_seq_uniform_convergence (s.re / 2) (s.re + 1) (by linarith)).mono
    (fun z (hz : z ∈ U) => ⟨hz.1.le, hz.2.le⟩)
  have hnot : ∀ z ∈ U, ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro z hz m h
    have h1 := hz.1
    rw [h] at h1
    simp at h1
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun z => GammaSeq z n) U := by
    intro n z hz
    have norm_nonneg_z : z ≠ 0 := by
      intro h; have := hz.1; rw [h] at this; simp at this; linarith
    have hP : ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ h => hnot z hz j (by linear_combination h)
    have hd : DifferentiableAt ℂ (fun w : ℂ =>
        (n : ℂ) ^ w * ((n.factorial : ℕ) : ℂ) / ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) z :=
      ((differentiableAt_id.const_cpow (Or.inr norm_nonneg_z)).mul_const _).div (by fun_prop) hP
    exact hd.differentiableWithinAt
  have homogeneous_poly_deriv_at_zero := (hunif.tendstoLocallyUniformlyOn.deriv (Eventually.of_forall hdiff) hU).tendsto_at hsU
  have complex_sign_to_zmod2 := GammaSeq_tendsto_Gamma s
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hlim := homogeneous_poly_deriv_at_zero.div complex_sign_to_zmod2 hG
  rw [digamma_def, logDeriv_apply]
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [← log_deriv_gamma_seq n hn s (hnot s hsU)]
  rfl

end gamma_log_derivative
end Core
end invariant_function_structure
