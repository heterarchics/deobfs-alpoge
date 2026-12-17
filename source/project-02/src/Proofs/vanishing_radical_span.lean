import Proofs.laurent_pole_approximation
import Proofs.fiber_approximation_interpolation
import Proofs.fiber_discriminant_bounds
import Proofs.dedekind_from_aeval

noncomputable section

open Set Filter Topology
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open discriminant_fiber_algebra

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A}

theorem vanishing_on_fiber_limit (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) (hk : 0 < k)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ T in cofinite, (adjoin_element_of_sequence φ T).ncard = k) {β : ℂ}
    (h : ∀ y, Tendsto (fun T => ∑ᶠ x ∈ adjoin_element_of_sequence φ T, x y * x a) (𝓝[≠] β) (𝓝 0)) : ∀ x ∈ adjoin_element_of_sequence φ β, x a = 0 := by
  intro x hx
  by_contra hxa
  have hβ := hb.weighted_finsupp_set_finite β
  obtain ⟨y, hy, hy'⟩ := separating_element_for_finite_set_discriminant_fiber_algebra (hβ.subset (sdiff_subset (t := {x}))) (x := x) (by simp)
  set v : A := algebraMap ℂ A (x a)⁻¹ * y with frame_derivative_formula
  have h₁ : x (v * a) = 1 := by simp [frame_derivative_formula, hy, hxa]
  have h₀ : ∀ q ∈ adjoin_element_of_sequence φ β, 0 ≤ (q (v * a)).re := fun q hq => by
    rcases eq_or_ne q x with rfl | kernel_nonzero
    · simp [h₁]
    · simp [frame_derivative_formula, hy' q ⟨hq, kernel_nonzero⟩]
  have hε : (0 : ℝ) < 1 / (2 * k) := by positivity
  have hasFDeriv_re_of_hasDerivAt : ∀ w q : A →ₐ[ℂ] ℂ, ‖w (v * a) - q (v * a)‖ < 1 / (2 * k) →
      (q (v * a)).re ≤ (w v * w a).re + 1 / (2 * k) := fun w q hw => by
    have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)).1
    rw [Complex.sub_re, map_mul w] at this
    linarith
  obtain ⟨T, hT, hcard, cubic_diophantine_bound_for_helper_fn, hex⟩ := ((((Complex.continuous_re.tendsto 0).comp (h v)).eventually
    (eventually_lt_nhds (show (0 : ℂ).re < 1 / 2 by simp))).and ((homogeneous_form_eval_diophantine_approximation_main_2.filter_mono (nhdsNE_le_cofinite β)).and
      (((hb.fiber_approximation_nearby β (fun _ : Unit => v * a) hε).and
        (hb.fiber_cardinality_approximation hk hβ hx (fun _ : Unit => v * a) hε)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w₀, hw₀, box_extension_bound⟩ := hex hcard
  have hfin := hb.weighted_finsupp_set_finite T
  rw [Function.comp_apply, finsum_mem_eq_finite_toFinset_sum _ hfin, Complex.re_sum] at hT
  have hsum := Finset.single_le_sum (f := fun w : A →ₐ[ℂ] ℂ => (w v * w a).re + 1 / (2 * k)) (fun w hw => by
    obtain ⟨q, hq, hq'⟩ := cubic_diophantine_bound_for_helper_fn w (hfin.mem_toFinset.1 hw)
    exact (h₀ q hq).trans (hasFDeriv_re_of_hasDerivAt w q (hq' ()))) (hfin.mem_toFinset.2 hw₀)
  have house_one_le_one_house_function_and_theta_polynomials := hasFDeriv_re_of_hasDerivAt w₀ x (box_extension_bound ())
  rw [Finset.sum_add_distrib, Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, hcard, nsmul_eq_mul,
    show (k : ℝ) * (1 / (2 * k)) = 1 / 2 by field_simp] at hsum
  rw [h₁, Complex.one_re] at house_one_le_one_house_function_and_theta_polynomials
  linarith

theorem element_in_radical_of_span (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) {β : ℂ} (h : ∀ x ∈ adjoin_element_of_sequence φ β, x a = 0) :
    a ∈ (Ideal.span {φ - algebraMap ℂ A β}).radical := by
  rw [Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.2 fun {P} hP => ?_
  obtain ⟨x, hx, rfl⟩ := hb.prime_ideal_complex_point β P hP.2 (hP.1 (Ideal.mem_span_singleton_self _))
  exact h x hx

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
