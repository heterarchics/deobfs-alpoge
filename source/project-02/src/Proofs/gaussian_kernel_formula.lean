import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace gaussian_kernel_formula

theorem kernel_exp_formula {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) (m : ℕ) (x : X) :
    U.integrand (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 m x =
      ENNReal.ofReal (Real.exp (-(((m : ℕ) : ℝ) • U.α) x)) := by
  have hpos : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by
    have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  simp only [structure_with_polynomial_data.integrand, neg_zero, ENNReal.rpow_zero, one_mul, Pi.smul_apply, smul_eq_mul,
    structure_with_polynomial_data.α]
  congr 1
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]

end gaussian_kernel_formula

theorem gaussian_kernel_formula : separation_condition_noetherian_fiberwise_analysis := by
  intro l hP n X _ U hU
  obtain ⟨C, hC⟩ := hP n
  obtain ⟨E, c', hE⟩ := l.pointwise n X U Unit (fun _ => U.α) hU
    (fun _ => Submodule.subset_span (l.weakly_differentiable_of_norm_bounded n X U hU).2.2.2.2.2.2.1)
  refine ⟨n + 1 + c', fun x₀ hx₀ => ?_⟩
  have hg : 0 < max_abs_value (fun (_ : Unit) (_ : X) => (1 : ℂ)) x₀ := by
    simp [max_abs_value, squared_norm_sum_main_multivariable_approximation]
  obtain ⟨F, hF, hF0, spectrum_map_composition_2, -⟩ := hC X U Unit (fun _ _ => 1) 0 hU
    (fun _ O _ _ => (differentiableOn_const (1 : ℂ) : DifferentiableOn ℂ (fun _ => (1 : ℂ)) O))
    le_rfl x₀ hx₀ hg
  set φ : X → ℝ := ((n + 1 : ℕ) : ℝ) • U.α with hφ
  have h_adjoin_2 : F ∈ U.submatrix_adjugate_row φ := by
    have hd : U.integrand (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 (n + 1) =
        fun x => ENNReal.ofReal (Real.exp (-φ x)) :=
      funext (gaussian_kernel_formula.kernel_exp_formula U (n + 1))
    show F ∈ U.degree_submodule _
    rw [← hd]
    exact hF
  have phi_comp_i_eq_s : φ ∈ Submodule.span ℝ (range fun (_ : Unit) => U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  have hh := hE φ phi_comp_i_eq_s F h_adjoin_2
  set h : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * F x with h_sum_eq_14
  set k : ℂ := (MvPolynomial.eval (U.p x₀) U.Δ ^ E)⁻¹ with hk
  have kernel_nonzero : MvPolynomial.eval (U.p x₀) U.Δ ^ E ≠ 0 := pow_ne_zero _ (hU.2.1 x₀ hx₀)
  have h_deformation := (l.mass n X U hU).2.2.1 (φ + (c' : ℝ) • U.α)
  have hf : k • h ∈ U.bounded_function_subalgebra (φ + (c' : ℝ) • U.α) := by
    rw [← h_deformation]
    exact Submodule.smul_mem _ k (Submodule.subset_span hh)
  have hψ : (((n + 1 + c' : ℕ) : ℝ) • U.α) = φ + (c' : ℝ) • U.α := by
    funext x
    simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine ⟨k • h, hψ ▸ hf, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, h_sum_eq_14, hF0, mul_one, hk]
    exact inv_mul_cancel₀ kernel_nonzero
  · intro x hx coord_ne_zero
    simp only [Pi.smul_apply, smul_eq_mul, h_sum_eq_14, spectrum_map_composition_2 x hx coord_ne_zero, mul_zero]

end bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition
