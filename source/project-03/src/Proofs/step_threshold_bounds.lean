import Proofs.coeff_degree_bounds
import Proofs.algebraic_conjugate_height_bound
import Proofs.house_bound_properties

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

def step_count_bound_exponential_and_computability_lemmas (s D₀ E : ℕ) : ℕ :=
  (2 * linear_bound_s_D0 s D₀) ^ s * ((bound_s_D0 s D₀ + 1) * E)

def aux_bound_param_computation (s m D₀ E h : ℕ) : ℕ :=
  coeff_bound_formula (step_count_bound_exponential_and_computability_lemmas s D₀ E) (bound_N_T_hA ((2 * linear_bound_s_D0 s D₀) ^ s)
    (bound_s_D0 s D₀) (bound_s_m_D0_h s m D₀ (eval_bound_formula E h (step_count_bound_exponential_and_computability_lemmas s D₀ E))))

def threshold_bound_exponential_and_computability_lemmas (d s m D₀ E h : ℕ) : ℕ :=
  (step_count_bound_exponential_and_computability_lemmas s D₀ E + 1) * 3 ^ (2 * d * aux_bound_param_computation s m D₀ E h)

theorem nonvanishing_evaluation_exponential_and_computability_lemmas {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {s m : ℕ} (D₀ E h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (total_coeff_degree : ∀ i, (c i).natDegree ≤ E)
    (hh : ∀ i l, log_height_single_element ((c i).coeff l) ≤ h) {x : ℝ}
    (hx : (threshold_bound_exponential_and_computability_lemmas (Module.finrank ℚ K) s m D₀ E h : ℝ) < x) :
    (resultant_discriminant_poly D₀ c e).eval₂ σ (x : ℂ) ≠ 0 := by
  have hn : (resultant_discriminant_poly D₀ c e).natDegree ≤ step_count_bound_exponential_and_computability_lemmas s D₀ E :=
    final_polynomial_natDegree_bound D₀ E c e total_coeff_degree
  have complex_sign_to_zmod2 : ∀ j ≤ step_count_bound_exponential_and_computability_lemmas s D₀ E, log_height_single_element ((resultant_discriminant_poly D₀ c e).eval (j : K)) ≤
      (bound_N_T_hA ((2 * linear_bound_s_D0 s D₀) ^ s) (bound_s_D0 s D₀)
        (bound_s_m_D0_h s m D₀ (eval_bound_formula E h (step_count_bound_exponential_and_computability_lemmas s D₀ E))) : ℕ) := fun j hj =>
    height_bound_of_determinant_construction D₀ _ c e he (j : K) fun i =>
      eval_house_bound (total_coeff_degree i) (hh i) hj
  have hcoeff : ∀ t, log_height_single_element ((resultant_discriminant_poly D₀ c e).coeff t) ≤
      (aux_bound_param_computation s m D₀ E h : ℕ) := fun t => coeff_house_bound_from_evals hn complex_sign_to_zmod2 t
  refine nonvanishing_beyond_height_bound σ (resultant_discriminant_nonzero D₀ c e) hcoeff (lt_of_le_of_lt ?_ hx)
  unfold threshold_bound_exponential_and_computability_lemmas
  push_cast
  gcongr

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
