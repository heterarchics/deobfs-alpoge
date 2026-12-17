import Proofs.homogeneous_cone_polynomial
import Proofs.linear_form_homogeneous_poly
import Proofs.lattice_basis_function
import Proofs.theta_function_lattice_2
import Proofs.local_analytic_section

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix bounded_height_framework.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds Filter Topology

variable {g M r : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem theta_structure_matrix_quadratic_forms.exists_scalar_proportionality (h : theta_structure_matrix_quadratic_forms f Λ) (dep : ∀ L : (ι → ℂ) →ₗ[ℂ] (Option (Option (Fin g)) → ℂ),
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous r ∧ ∀ z, eval (L (f z)) Q = 0) {p : ι → ℂ}
    (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous r → (∀ z, eval (f z) G = 0) → eval p G = 0) :
    ∃ z, ∃ a : ℂ, p = a • f z := by
  rcases eq_or_ne p 0 with rfl | p₀
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne_zero 0)
  let φ (x : ℂ × (Fin g → ℂ)) : ι → ℂ := x.1 • f x.2
  have cone_eval_polynomial_analytic (x) : AnalyticAt ℂ φ x := analyticAt_fst.smul
    ((analytic_on_nhd_of_differentiable isOpen_univ h.differentiable.differentiableOn x.2 trivial).comp analyticAt_snd)
  have of_target {x : ℂ × (Fin g → ℂ)} (hx : x.1 ≠ 0) : ∀ᶠ y in 𝓝 x, φ y ∈ φ '' {x | x.1 ≠ 0} :=
    (continuous_fst.continuousAt.eventually_ne hx).mono fun y hy => ⟨y, hy, rfl⟩
  have closed : closure (φ '' {x | x.1 ≠ 0}) ⊆ {x | ∃ z, ∃ a : ℂ, x = a • f z} :=
    closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact ⟨x.2, x.1, rfl⟩) h.span_of_f_is_closed
  obtain ⟨w, hw⟩ := existence_of_linear_map_with_homogeneous_zero_set (τ := Option (Fin g)) (E := ℂ × (Fin g → ℂ)) (by simp [add_comm]) (r := r)
    (T := φ '' {x | x.1 ≠ 0}) (χ := fun _ : Unit => i)
    (by rintro _ ⟨x, hx, rfl⟩ c hc; exact ⟨(c * x.1, x.2), mul_ne_zero hc hx, mul_smul _ _ _⟩)
    (by
      rintro _ ⟨⟨c, z⟩, hc, rfl⟩
      refine ⟨φ, (c, z), cone_eval_polynomial_analytic _, rfl, of_target hc, ?_⟩
      rintro ⟨a, t⟩ boolean_component_weight
      rw [show fderiv ℂ φ (c, z) = _ from ((hasFDerivAt_fst (𝕜 := ℂ) (p := (c, z))).smul
        ((h.differentiable z).hasFDerivAt.comp (c, z) hasFDerivAt_snd)).fderiv] at boolean_component_weight
      have e : c • fderiv ℂ f z t + a • f z = 0 := by simpa using boolean_component_weight
      have ht : t = 0 := h.fderiv_condition z t (c⁻¹ * -a) (by
        rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left e, inv_smul_smul₀ hc])
      have ha : a = 0 := by simpa [ht, h.ne_zero z] using e
      rw [ha, ht, Prod.mk_zero_zero])
    (fun _ => ⟨_, ⟨(1, 0), one_ne_zero, rfl⟩, by simpa [φ] using hi⟩)
    (fun q hq k => by
      obtain ⟨z, a, rfl⟩ := closed hq
      exact ⟨(a, z), left_ne_zero_of_mul (k ()), rfl⟩)
    (by
      rintro G _ ⟨x, hx, rfl⟩ hG _ ⟨y, -, rfl⟩
      exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun x => eval (φ x) G)
        (fun x _ => (AnalyticOnNhd.eval_mvPolynomial G _ trivial).comp (cone_eval_polynomial_analytic x)) isPreconnected_univ (z₀ := x) trivial
        ((tendsto_nhdsWithin_iff.2 ⟨(cone_eval_polynomial_analytic x).continuousAt, of_target hx⟩).eventually hG) trivial)
    fun L => (dep L).imp fun Q k => ⟨k.1, k.2.1, by
      rintro _ ⟨x, -, rfl⟩
      rw [map_smul, matrix_quadratic_forms.eval_homogeneous_scalar_mul_gaussian_theta_transformations k.2.1, k.2.2, mul_zero]⟩
  exact closed (closure_membership_via_homogeneous_vanishing hw p₀ fun G hG k =>
    hp G hG fun z => k _ ⟨(1, z), one_ne_zero, one_smul _ _⟩)

private theorem theta_structure_matrix_quadratic_forms.comp (h : theta_structure_matrix_quadratic_forms f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : theta_structure_matrix_quadratic_forms (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.fderiv_condition z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem existence_homogeneous_vanishing_polynomial (h : symmetric_positive_definite_imaginary Ω) (hM : M ≠ 0) (h₂ : Even M)
    (L : (connected_decomposition_group_action (Fin g) M → ℂ) →ₗ[ℂ] (Option (Option (Fin g)) → ℂ)) : ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (tower_exponent_bound_matrix_quadratic_forms g M) ∧ ∀ a, eval (L (lift_to_away_den M Ω a)) Q = 0 := by
  obtain ⟨R, hR, hi⟩ := homogeneous_vanishing_height.linear_independent_homogeneous_option_polynomials (κ := Option (Fin g)) (((g + 1) * M ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hR
  refine homogeneous_vanishing_height.dependent_eval_yields_common_vanishing_polynomial (fun a => L (lift_to_away_den M Ω a)) hR hi fun hi => ?_
  have e := periodic_eigenform_structure.plus_two_bounded_by_l h h₂ hM (by positivity) (fun u => periodic_eigenform_structure.eval (x := fun a => L (lift_to_away_den M Ω a)) (w := 1)
    (fun v => by
      have e : (fun a => L (lift_to_away_den M Ω a) v) =
          ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => lift_to_away_den M Ω a b := by
        funext x
        rw [LinearMap.pi_apply_eq_sum_univ]
        simp [mul_comm]
      rw [e]
      exact Finset.sum_induction _ _ (fun _ _ => periodic_eigenform_structure.add) periodic_eigenform_structure.zero_2 fun b _ =>
        (periodic_eigenform_structure.const _).mul (theta_weighted_homogeneous h h₂ b)) (hR u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem homogeneous_poly_vanishing_implies_scalar (h : symmetric_positive_definite_imag Ω) (hM : M ≠ 0) (h₂ : Even M) {p : derivation_rank_kernel_structure g M → ℂ}
    (hp : ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (tower_exponent_bound_matrix_quadratic_forms g M) → (∀ z, eval (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z) G = 0) →
      eval p G = 0) : ∃ z, ∃ a : ℂ, p = a • theta_series_with_shift_gaussian_theta_transformations_3 M Ω z := by
  obtain ⟨P, hP⟩ := symmetric_positive_definite_imaginary.lift_equiv_from_images h
  let L : (connected_decomposition_group_action (Fin g) M → ℂ) ≃L[ℂ] (connected_decomposition_group_action (Fin g) M → ℂ) := .piCongrRight fun b =>
    .unitsEquivAut ℂ (Units.mk0 (bilinear_form_evaluation_matrix_quadratic_forms b) (complex_exp_ne_zero_complex_exponential_fundamentals _))
  have link (w) : ∃ (a : V (Fin g)) (c d : ℂ), c ≠ 0 ∧ d ≠ 0 ∧ affine_transform Ω a = (M : ℂ) • w ∧ lift_to_away_den M Ω a = c • discrete_gaussian_lattice M Ω w ∧
      theta_series_with_shift_gaussian_theta_transformations_3 M Ω ((M : ℂ) • w) = d • L (discrete_gaussian_lattice M Ω w) := by
    obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
    have e₁ : affine_transform Ω ((M : ℝ) • a) = (M : ℂ) • affine_transform Ω a := by rw [omega_form_smul, Complex.ofReal_natCast]
    have e₂ : lift_to_away_den M Ω ((M : ℝ) • a) = _ := Eq.trans (funext fun b => theta_shift_identity_matrix_quadratic_forms_2 h _ b) (symmetric_positive_definite_imaginary.gaussian_power_formula h M a)
    obtain ⟨d, d₀, hd⟩ := theta_function_proportional_to_lattice_sum (M := M) h ((M : ℝ) • a)
    refine ⟨_, _, _, complex_exp_ne_zero_complex_exponential_fundamentals _, mul_ne_zero d₀ (complex_exp_ne_zero_complex_exponential_fundamentals (M ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a))), e₁, e₂,
      funext fun b => ?_⟩
    rw [← e₁, hd, e₂]
    change _ = _ * (discrete_gaussian_lattice M Ω (affine_transform Ω a) b * bilinear_form_evaluation_matrix_quadratic_forms b)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨w, a, rfl⟩ := ((module_property_of_basis_function h h₂ hM).comp L).exists_scalar_proportionality (r := tower_exponent_bound_matrix_quadratic_forms g M) (p := p)
    (fun A => (existence_homogeneous_vanishing_polynomial h hM h₂ (A ∘ₗ L.toLinearEquiv.toLinearMap)).imp fun Q k => ⟨k.1, k.2.1, fun w => by
      obtain ⟨a, c, -, c₀, -, -, e, -⟩ := link w
      have := k.2.2 a
      rw [e, map_smul, matrix_quadratic_forms.eval_homogeneous_scalar_mul_gaussian_theta_transformations k.2.1] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c₀)⟩)
    fun G hG k => hp G hG fun z => by
      obtain ⟨-, -, d, -, -, -, -, e⟩ := link ((M : ℂ)⁻¹ • z)
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 hM)] at e
      rw [e, matrix_quadratic_forms.eval_homogeneous_scalar_mul_gaussian_theta_transformations hG]
      exact mul_eq_zero_of_right _ (k _)
  obtain ⟨-, -, d, -, d₀, -, -, e⟩ := link w
  exact ⟨_, a * d⁻¹, by rw [e, mul_smul, inv_smul_smul₀ d₀]; rfl⟩

end matrix_quadratic_forms
