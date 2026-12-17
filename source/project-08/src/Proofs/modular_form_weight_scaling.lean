module
public import Proofs.modular_form_slash_action

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open MvPolynomial UpperHalfPlane

namespace modular_form_weight_scaling

theorem weighted_homogeneous_eval_scaling_modular_form_weight_scaling {d : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsWeightedHomogeneous ![4, 6] d)
    (a : Fin 2 → ℂ) (μ : ℂ) :
    eval (fun i => μ ^ (![4, 6] : Fin 2 → ℕ) i * a i) P = μ ^ d * eval a P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, (![4, 6] : Fin 2 → ℕ) i * m i = d := by
    rw [← hP (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul, mul_comm]
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem aeval_eq_eval_on_E4_E6 (P : MvPolynomial (Fin 2) ℂ) (x : ℍ × ℂ) :
    aeval ![slash_weight_k 4 ModularForm.E₄, slash_weight_k 6 ModularForm.E₆] P x =
      eval (fun i => (![slash_weight_k 4 ModularForm.E₄, slash_weight_k 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) P := by
  change Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) x (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval, ← coe_aeval_eq_eval]
  rfl

theorem modular_form_as_polynomial_in_E4_E6 {w : ℕ} {f : ℍ → ℂ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsWeightedHomogeneous ![4, 6] w)
    (hf : ∀ τ, f τ = eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P) :
    slash_weight_k w f = aeval ![slash_weight_k 4 ModularForm.E₄, slash_weight_k 6 ModularForm.E₆] P := by
  funext x
  have boolean_component_weight : (fun i => (![slash_weight_k 4 ModularForm.E₄, slash_weight_k 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) =
      fun i => x.2 ^ (![4, 6] : Fin 2 → ℕ) i * ![ModularForm.E₄ x.1, ModularForm.E₆ x.1] i := by
    funext i
    fin_cases i <;> rfl
  rw [aeval_eq_eval_on_E4_E6, boolean_component_weight, weighted_homogeneous_eval_scaling_modular_form_weight_scaling hP, slash_weight_k, hf]

end modular_form_weight_scaling

open modular_form_weight_scaling in
theorem main_theorem_11 : modular_form_weight_scaling := by
  intro hLP destructured_hyp N ι _ k g hN F hF hinv
  obtain ⟨W, f, hFf⟩ := destructured_hyp N ι k g hN F hF hinv
  have h_f_eq_enreal : F = ∑ w ∈ Finset.range (W + 1), slash_weight_k w (f w) := by
    funext x
    rw [hFf x, Finset.sum_apply]
    rfl
  rw [h_f_eq_enreal, ← Matrix.range_cons_cons_empty (slash_weight_k 4 ModularForm.E₄) (slash_weight_k 6 ModularForm.E₆) ![],
    Algebra.adjoin_range_eq_range_aeval]
  refine Subalgebra.sum_mem _ fun w _ => ?_
  obtain ⟨P, hP, hPf⟩ := hLP w (f w)
  exact ⟨P, (modular_form_as_polynomial_in_E4_E6 hP hPf).symm⟩

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
