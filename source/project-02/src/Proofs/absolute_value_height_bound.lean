module
public import Proofs.fast_growing_dependence_bounds
public import Proofs.absval_poly_eval_bound
public import Proofs.multiplicative_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem absolute_value_sup_ge_one {F κ : Type} [Field F] [Finite κ] (v : AbsoluteValue F ℝ)
    (b : κ → F) : 1 ≤ ⨆ o : Option κ, v (o.elim 1 b) := by
  simpa using bounded_height_framework.V.homogeneous_aeval_and_localization.abs_val_le_supr v (fun o : Option κ => o.elim 1 b) none

private theorem eval_bound_via_coefficient_bound {F κ : Type} [Field F] [Finite κ] {L S : ℕ} (v : AbsoluteValue F ℝ)
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (b : κ → F) (c : ℝ)
    (h : ∀ j, ∀ R : ℝ, 1 ≤ R → (∀ i, v (b i) ≤ R) → v (aeval b (Q j)) ≤ c * R ^ S) :
    (⨆ j, v (aeval b (Q j))) ≤
      c * ((⨆ k : Unit, v ((fun _ : Unit => (1 : F)) k)) *
        ∏ _j : Unit, (⨆ o : Option κ, v (o.elim 1 b)) ^ S) := by
  simp only [map_one, ciSup_const, one_mul, Finset.univ_unique, Finset.prod_singleton]
  exact ciSup_le fun j => h j _ (absolute_value_sup_ge_one v b) fun i =>
    bounded_height_framework.V.homogeneous_aeval_and_localization.abs_val_le_supr v (fun o : Option κ => o.elim 1 b) (some i)

theorem log_height_bound_schmidt_bunnell_jacobian_2 {F κ : Type} [Field F] [NumberField F] [Finite κ] {L S : ℕ}
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (hQ : ∀ j, bounded_height_number_field_structure S (Q j)) (b : κ → F) :
    logHeight (fun j => aeval b (Q j)) ≤
      S * logHeight (fun o : Option κ => o.elim 1 b) + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have house_one_le_one_house_function_and_theta_polynomials : (fun _ : Unit => (1 : F)) ≠ 0 := fun h => one_ne_zero (congrFun h ())
  have hb : ∀ _j : Unit, (fun o : Option κ => o.elim 1 b) ≠ 0 :=
    fun _ h => one_ne_zero (congrFun h none)
  have key := bounded_height_framework.V.homogeneous_aeval_and_localization.logHeight_bound_from_valuation_bounds (fun j => aeval b (Q j))
    (fun _ : Unit => (1 : F)) house_one_le_one_house_function_and_theta_polynomials (fun _ : Unit => fun o : Option κ => o.elim 1 b) hb (fun _ => S)
    (c := 2 ^ S) (one_le_pow₀ one_le_two)
    (fun v _ => eval_bound_via_coefficient_bound v Q b _ fun j _R hR h_ceil_bound_3 => by
      simpa [mul_pow] using aeval_bound_by_degree v (hQ j) b hR h_ceil_bound_3)
    (fun v frame_derivative_formula => (eval_bound_via_coefficient_bound (S := S) v Q b 1 fun j _R hR h_ceil_bound_3 => by
      simpa using absval_mv_poly_eval_bound_nonarch v
        (AdmissibleAbsValues.isNonarchimedean v frame_derivative_formula) (hQ j) b hR h_ceil_bound_3).trans_eq (one_mul _))
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h_log_height_one : logHeight (fun _ : Unit => (1 : F)) = 0 := logHeight_one
  rw [hcard, h_log_height_one, Real.log_pow] at key
  simp only [Finset.univ_unique, Finset.sum_singleton, zero_add] at key
  linarith

end valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian
