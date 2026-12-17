import Proofs.spectral_lattice_embedding
import Proofs.theta_two_modular

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem membership_in_orbit_characterization {z : Fin g → ℂ} : z ∈ torsion_subgroup_M Ω ↔ ∃ l, affine_transform Ω (energy_vector l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      affine_transform Ω (energy_vector (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [affine_transform, energy_vector, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, boolean_component_weight⟩ => ⟨_, (e v).symm.trans boolean_component_weight⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem theta_two_differentiable (h : symmetric_positive_definite_imaginary Ω) (N : ℕ) : Differentiable ℂ (discrete_gaussian_lattice N Ω) :=
  differentiableOn_univ.1 (analytic_on_mth_order_derivative (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem exponential_power_identity (t x y : ℂ) (m : ℕ) : ex t * x * (ex t * y) ^ m = ex ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier, one_mul, ex, ex, ← Complex.exp_nat_mul, mul_left_comm (m : ℂ)]
  ring

private theorem polynomial_span_decomposition (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (N₀ : N ≠ 0) : ∃ m : ℕ, ∀ b b', ∃ u : connected_decomposition_group_action (Fin g) N → ℂ,
    ∀ z, discrete_gaussian_lattice 2 Ω z b * discrete_gaussian_lattice 2 Ω z b' ^ m = ∑ i, u i * discrete_gaussian_lattice N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : one_point_coords 2 Ω a b * one_point_coords 2 Ω a b' ^ m =
      ex (N ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)) * (discrete_gaussian_lattice 2 Ω (affine_transform Ω a) b * discrete_gaussian_lattice 2 Ω (affine_transform Ω a) b' ^ m) := by
    simp only [h.gaussian_power_formula, Pi.smul_apply, smul_eq_mul, exponential_power_identity]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => discrete_gaussian_lattice 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((theta_two_differentiable h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ := h.matrix_image (F := fun x => one_point_coords 2 Ω ((N : ℝ)⁻¹ • x) b * one_point_coords 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, omega_form_smul, Prod.smul_fst, real_to_complex_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [alg_ev_map, smul_add, inv_smul_smul₀ N₁, h.gaussian_even_power_shift even_two, Pi.smul_apply, smul_eq_mul, exponential_power_identity]
      rw [← mul_assoc, ← approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry,
        approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry]
      convert one_mul _
      convert approximation_hypotheses_valuation_definitions.ex_zero
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ => (congrArg _ (congrFun (h.gaussian_power_formula N a) i)).trans (mul_left_comm _ _ _)

theorem module_property_of_basis_function (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (N₀ : N ≠ 0) : theta_structure_matrix_quadratic_forms (discrete_gaussian_lattice N Ω) (torsion_subgroup_M Ω) := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  have e : ∀ a, discrete_gaussian_lattice N Ω (P a) = ex (-((N : ℂ) ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a))) • one_point_coords N Ω a := fun a => by
    rw [h.gaussian_power_formula, smul_smul, ← approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier, neg_add_cancel, approximation_hypotheses_valuation_definitions.ex_zero, one_smul, hP]
  have ne : ∀ z, discrete_gaussian_lattice N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _) (h.even_index_theta_nonzero hN N₀ a)
  obtain ⟨m, hm⟩ := polynomial_span_decomposition h hN N₀
  refine ⟨theta_two_differentiable h N, ne, fun z t κ k => ?_, fun z w => ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (theta_two_modular_property h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((theta_two_modular_property h).ne_zero z)
    have b₁ : discrete_gaussian_lattice 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.level2_theta_derivative_injective (z := z) (c := κ - m * discrete_gaussian_lattice 2 Ω z b' ^ (m - 1) * fderiv ℂ (discrete_gaussian_lattice 2 Ω) z t b' / discrete_gaussian_lattice 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (has_deriv_at_complex_shift_complex_exponential_fundamentals (theta_two_differentiable h 2) z 0 t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (has_deriv_at_complex_shift_complex_exponential_fundamentals (theta_two_differentiable h N) z 0 t) i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((theta_two_modular_property h).ne_zero w)
    have key (b) : discrete_gaussian_lattice 2 Ω z b * discrete_gaussian_lattice 2 Ω z b' ^ m = κ * (discrete_gaussian_lattice 2 Ω w b * discrete_gaussian_lattice 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : discrete_gaussian_lattice 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((theta_two_modular_property h).fibre z w).1 ⟨κ * discrete_gaussian_lattice 2 Ω w b' ^ m / discrete_gaussian_lattice 2 Ω z b' ^ m, funext fun b => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := membership_in_orbit_characterization.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.gaussian_even_power_shift hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _)]⟩

theorem integral_lattice_embedding.transfer_of_module_structure_via_transformation (sym_implies : symmetric_positive_definite_imaginary Ω) (h : integral_lattice_embedding Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • energy_vector l) = energy_vector l') : ∃ f L, theta_structure_matrix_quadratic_forms f L ∧
      (∀ a, affine_transform Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • energy_vector l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ f (affine_transform Ω' a) = κ • lift_to_away_den N Ω (T a) := by
  obtain ⟨P, hP⟩ := sym_implies.lift_equiv_from_images
  obtain ⟨Q, hQ⟩ := h.symm_implies.lift_equiv_from_images
  obtain ⟨A, hA⟩ := h.linear
  have E := module_property_of_basis_function sym_implies hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (affine_transform Ω' a) = affine_transform Ω ((N : ℝ)⁻¹ • T a) := by
    rw [omega_form_smul, hA]
    simp [B]
  have mem (a) : B (affine_transform Ω' a) ∈ torsion_subgroup_M Ω ↔ ∃ l, T a = (N : ℝ) • energy_vector l := by
    rw [hB, membership_in_orbit_characterization, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨discrete_gaussian_lattice N Ω ∘ B, (torsion_subgroup_M Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem,
    fun a => ⟨(ex ((N : ℂ) ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ affine_transform Ω ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.fderiv_condition _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [energy_vector]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _), ← sym_implies.gaussian_power_formula]
    funext b
    rw [theta_shift_identity_matrix_quadratic_forms_2 sym_implies, ring_automorphism_lifting.K.one_point_coords, smul_inv_smul₀ N₁]

end matrix_quadratic_forms
