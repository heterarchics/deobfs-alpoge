import Mathlib
import Proofs.gamma_transform_vanishing
import Proofs.frechet_derivative_ideal
import Proofs.mobius_upper_half_plane_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I.frechet_derivative_ideal_properties

open MvPolynomial Filter Topology
open scoped MatrixGroups

noncomputable section

theorem int_matrix_det_cast_real (g : SL(2, ℤ)) :
    (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem sl2_lower_entry_nonzero_on_upper_half_plane (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hasFDeriv_im_of_hasDerivAt : ((g 1 0 : ℤ) : ℝ) * z.im = 0 := by
    have h2 := congrArg Complex.im h
    simpa using h2
  have hc : (g 1 0 : ℂ) = 0 := by
    rcases mul_eq_zero.1 hasFDeriv_im_of_hasDerivAt with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  have hd : (g 1 1 : ℂ) = 0 := by
    rw [hc, zero_mul, zero_add] at h
    exact h
  have h3 := int_matrix_det_cast_real g
  rw [hc, hd] at h3
  simp at h3

theorem eval_mv_polynomial_cont_diff {n : ℕ} {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ => eval (fun k : S0 => z k) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have h_sum_elim_eq : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p + q)) =
        fun z => eval (fun k : S0 => z k) p + eval (fun k : S0 => z k) q := by
      funext z; simp
    rw [h_sum_elim_eq]
    exact hp.add hq
  | mul_X p k hp =>
    have h_sum_elim_eq : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p * X k)) =
        fun z => eval (fun k : S0 => z k) p * z k := by
      funext z; simp
    rw [h_sum_elim_eq]
    exact hp.mul (differentiable_apply (k : Fin n))

theorem eval_vanishes_iff_in_ideal_frechet_derivative_ideal_properties {n : ℕ} {α0 : abc_analytic_foundation.analytic_data_structure n} {α : ℂ → Fin n → ℂ} (hg : abc_analytic_foundation.I.good_basis_data α0 α)
    {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    (∀ u ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation, eval (fun k : S0 => α u k) Q = 0) ↔ Q ∈ abc_analytic_foundation.I.ideal_of_variety α0 S0 :=
  hg _ (eval_mv_polynomial_cont_diff Q).differentiableOn

theorem mv_poly_rational_clearing_denominators {σ : Type} (Nf is_eigenform_under_fixing_subgroup : σ → Polynomial ℂ) (Q : MvPolynomial σ ℂ) :
    ∃ P E : Polynomial ℂ, ∀ s : ℂ, (∀ k, (is_eigenform_under_fixing_subgroup k).eval s ≠ 0) →
      E.eval s ≠ 0 ∧ eval (fun k => (Nf k).eval s / (is_eigenform_under_fixing_subgroup k).eval s) Q * E.eval s = P.eval s := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 1, fun s _ => ⟨by simp, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨poly_q, weighted_finsupp_sum_def, h1⟩ := hp
    obtain ⟨lie_adjoint_and_bilinear_forms, E2, h2⟩ := hq
    refine ⟨poly_q * E2 + lie_adjoint_and_bilinear_forms * weighted_finsupp_sum_def, weighted_finsupp_sum_def * E2, fun s hs => ?_⟩
    obtain ⟨e1, f1⟩ := h1 s hs
    obtain ⟨e2, f2⟩ := h2 s hs
    refine ⟨by simp [e1, e2], ?_⟩
    simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, ← f1, ← f2]
    ring
  | mul_X p k hp =>
    obtain ⟨P, E, h⟩ := hp
    refine ⟨P * Nf k, E * is_eigenform_under_fixing_subgroup k, fun s hs => ?_⟩
    obtain ⟨e, f⟩ := h s hs
    refine ⟨by simp [e, hs k], ?_⟩
    simp only [map_mul, eval_X, Polynomial.eval_mul, ← f]
    field_simp
    rw [mul_div_assoc, div_self (hs k), mul_one]

theorem mv_poly_chain_rule_derivative {σ : Type} (w : σ → MvPolynomial σ ℂ) (x : ℂ → σ → ℂ) (v : σ → ℂ)
    (s0 : ℂ) (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) s0)
    (hw : ∀ k, eval (x s0) (w k) = v k) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (eval (x s0) (MvPolynomial.mkDerivation ℂ w Q)) s0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.derivation_C] using hasDerivAt_const s0 a
  | add p q hp hq =>
    have h_sum_elim_eq : (fun s => eval (x s) (p + q)) = fun s => eval (x s) p + eval (x s) q := by
      funext s; simp
    rw [h_sum_elim_eq]
    exact (hp.add hq).congr_deriv (by simp [map_add])
  | mul_X p k hp =>
    have h_sum_elim_eq : (fun s => eval (x s) (p * X k)) = fun s => eval (x s) p * x s k := by
      funext s; simp
    rw [h_sum_elim_eq]
    refine (hp.mul (hx k)).congr_deriv ?_
    rw [Derivation.leibniz, MvPolynomial.mkDerivation_X]
    simp only [map_mul, eval_X, smul_eq_mul, map_add, hw k]
    ring

theorem beta_add_integer_shift {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (u : ℂ) (k : Fin n) (m : ℕ) :
    P.β (u + m) k = P.β u k + (m : ℂ) * (P.e k : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := abc_analytic_foundation.analytic_data_structure.beta_shift_by_one P (u + m) k
    push_cast
    rw [← add_assoc, h, ih]
    ring

end

end abc_analytic_foundation.I.frechet_derivative_ideal_properties

namespace abc_analytic_foundation.I

open MvPolynomial Filter Topology
open scoped MatrixGroups

theorem scaled_vector_in_lie_algebra_subspace : abc_analytic_foundation.I.scaled_vector_in_subalgebra := by
  intro n X γ P h_p_exists cone_satisfaction_2 Q hQ
  have hQa := (frechet_derivative_ideal_properties.eval_vanishes_iff_in_ideal_frechet_derivative_ideal_properties cone_satisfaction_2 Q).2 hQ
  apply (frechet_derivative_ideal_properties.eval_vanishes_iff_in_ideal_frechet_derivative_ideal_properties cone_satisfaction_2 _).1
  intro u hu
  have h_im_lower_bound_3 : ∀ k : Fin n, 0 < (P.β u k).im := fun k => abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu k
  let Nf : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 0 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 0 1 : ℤ) : ℂ)
  let is_eigenform_under_fixing_subgroup : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 1 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 1 1 : ℤ) : ℂ)
  have hN : ∀ k s, (Nf k).eval s = (γ k 0 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 0 1 : ℂ) := by
    intro k s; simp [Nf]
  have hD : ∀ k s, (is_eigenform_under_fixing_subgroup k).eval s = (γ k 1 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 1 1 : ℂ) := by
    intro k s; simp [is_eigenform_under_fixing_subgroup]
  have h_d_nonempty : ∀ (m : ℕ) k, (is_eigenform_under_fixing_subgroup k).eval (m : ℂ) ≠ 0 := by
    intro m k
    rw [hD]
    apply frechet_derivative_ideal_properties.sl2_lower_entry_nonzero_on_upper_half_plane
    simpa using h_im_lower_bound_3 k
  obtain ⟨eigenvector_equation, E, h_one_le_prod⟩ := frechet_derivative_ideal_properties.mv_poly_rational_clearing_denominators Nf is_eigenform_under_fixing_subgroup Q
  have p_eq_maximal_ideal : ∀ m : ℕ, eigenvector_equation.eval (m : ℂ) = 0 := by
    intro m
    have hum : u + m ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation := by
      have hu' : 0 < u.im := hu
      show 0 < (u + m).im
      simpa using hu'
    have h0 := hQa (u + m) hum
    obtain ⟨_, h1⟩ := h_one_le_prod m (h_d_nonempty m)
    rw [← h1]
    have h_sum_elim_eq : (fun k : X.S0 => (Nf k).eval (m : ℂ) / (is_eigenform_under_fixing_subgroup k).eval (m : ℂ)) =
        fun k : X.S0 => abc_analytic_foundation.I.apply_gamma_to_path γ P (u + m) k := by
      funext k
      simp only [abc_analytic_foundation.I.apply_gamma_to_path, abc_analytic_foundation.H_det_one, abc_analytic_foundation.F_gl_action_compat, frechet_derivative_ideal_properties.beta_add_integer_shift, hN, hD]
    rw [h_sum_elim_eq, h0, zero_mul]
  have hP0 : eigenvector_equation = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective
    intro m
    exact p_eq_maximal_ideal m
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ k, (is_eigenform_under_fixing_subgroup k).eval s ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    exact (Polynomial.continuous (is_eigenform_under_fixing_subgroup k)).continuousAt.eventually_ne (by simpa using h_d_nonempty 0 k)
  let x : ℂ → X.S0 → ℂ := fun s k => (Nf k).eval s / (is_eigenform_under_fixing_subgroup k).eval s
  have rational_in_zmultiples_implies_zero : (fun s => eval (x s) Q) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [aeval_homogeneous_scaling_independence_valuation] with s hs
    obtain ⟨hE, h1⟩ := h_one_le_prod s hs
    rw [hP0, Polynomial.eval_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hE
  let v : X.S0 → ℂ := fun k => (P.e k : ℂ) / ((γ k 1 0 : ℂ) * P.β u k + (γ k 1 1 : ℂ)) ^ 2
  have hx : ∀ k, HasDerivAt (fun s => x s k) (v k) 0 := by
    intro k
    have hD0 := h_d_nonempty 0 k
    have h := (Polynomial.hasDerivAt (Nf k) 0).div (Polynomial.hasDerivAt (is_eigenform_under_fixing_subgroup k) 0) (by simpa using hD0)
    refine h.congr_deriv ?_
    have det_bound_divisibility := frechet_derivative_ideal_properties.int_matrix_det_cast_real (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [v, Nf, is_eigenform_under_fixing_subgroup, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, zero_mul, add_zero, zero_add, one_mul]
    field_simp
    linear_combination (P.e k : ℂ) * det_bound_divisibility
  have hw : ∀ k, eval (x 0) (abc_analytic_foundation.I.to_mv_polynomial_single_var (abc_analytic_foundation.I.scaled_quadratic_vector γ P X.S0 k) k) = v k := by
    intro k
    have hD0 := h_d_nonempty 0 k
    have det_bound_divisibility := frechet_derivative_ideal_properties.int_matrix_det_cast_real (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [x, v, hN, hD, abc_analytic_foundation.I.to_mv_polynomial_single_var, abc_analytic_foundation.I.scaled_quadratic_vector, abc_analytic_foundation.I.c_smul_formula, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, add_zero]
    push_cast
    field_simp
    linear_combination (P.e k : ℂ) * ((γ k 0 0 : ℂ) * (γ k 1 1 : ℂ) - (γ k 0 1 : ℂ) * (γ k 1 0 : ℂ) + 1) * det_bound_divisibility
  have fderiv_of_smooth_map_differentiable := frechet_derivative_ideal_properties.mv_poly_chain_rule_derivative _ x v 0 hx hw Q
  have h_val_bound_12 : HasDerivAt (fun s => eval (x s) Q) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq rational_in_zmultiples_implies_zero
  have complex_sign_to_zmod2 := fderiv_of_smooth_map_differentiable.unique h_val_bound_12
  have hx0 : x 0 = fun k : X.S0 => abc_analytic_foundation.I.apply_gamma_to_path γ P u k := by
    funext k
    simp [x, hN, hD, abc_analytic_foundation.I.apply_gamma_to_path, abc_analytic_foundation.H_det_one, abc_analytic_foundation.F_gl_action_compat]
  rw [hx0] at complex_sign_to_zmod2
  exact complex_sign_to_zmod2

end abc_analytic_foundation.I
