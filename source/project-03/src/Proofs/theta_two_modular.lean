import Proofs.lattice_theta_classification
import Proofs.theta_series_deformation
import Proofs.gaussian_sum_height_bound
import Proofs.weighted_homogeneous_eval_4

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem membership_in_orbit_characterization {z : Fin g → ℂ} : z ∈ torsion_subgroup_M Ω ↔ ∃ l, affine_transform Ω (energy_vector l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      affine_transform Ω (energy_vector (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [affine_transform, energy_vector, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, boolean_component_weight⟩ => ⟨_, (e v).symm.trans boolean_component_weight⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem theta_two_differentiable (h : symmetric_positive_definite_imaginary Ω) : Differentiable ℂ (discrete_gaussian_lattice 2 Ω) :=
  differentiableOn_univ.1 (analytic_on_mth_order_derivative (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem theta_two_modular_property (h : symmetric_positive_definite_imaginary Ω) : theta_structure_matrix_quadratic_forms (discrete_gaussian_lattice 2 Ω) (torsion_subgroup_M Ω) := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  have e : ∀ a, discrete_gaussian_lattice 2 Ω (P a) = ex (-((2 : ℕ) ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a))) • one_point_coords 2 Ω a := fun a => by
    rw [h.gaussian_power_formula, smul_smul, ← complex_exp_add_complex_exponential_fundamentals, neg_add_cancel, complex_exp_at_zero_equals_one, one_smul, hP]
  refine ⟨theta_two_differentiable h, fun z => ?_, fun _ _ _ => h.level2_theta_derivative_injective, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (complex_exp_ne_zero_complex_exponential_fundamentals _) (h.even_index_theta_nonzero even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [membership_in_orbit_characterization, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (complex_exp_ne_zero_complex_exponential_fundamentals _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.theta_level2_proportional_lattice hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.gaussian_even_power_shift even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (complex_exp_ne_zero_complex_exponential_fundamentals _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      membership_in_orbit_characterization.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [energy_vector]

theorem theta_two_scaling_proportionality (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ lift_to_away_den 2 Ω ((2 : ℝ) • a) = c • discrete_gaussian_lattice 2 Ω (affine_transform Ω a) := by
  refine ⟨_, complex_exp_ne_zero_complex_exponential_fundamentals _, Eq.trans (funext fun b => ?_) (h.gaussian_power_formula 2 a)⟩
  rw [theta_shift_identity_matrix_quadratic_forms_2 h, ring_automorphism_lifting.K.one_point_coords, Nat.cast_ofNat]

private theorem singular_matrix_nontrivial_kernel {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v boolean_component_weight => by_contra fun v0 => hn v v0 boolean_component_weight)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem theta_two_derivative_formula (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) (b : connected_decomposition_group_action (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * build_frame 2 Ω a b (some i) = ex (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a) *
      (2 * Real.pi * Complex.I * a.1 i * discrete_gaussian_lattice 2 Ω ((2 : ℂ)⁻¹ • affine_transform Ω a) b +
        fderiv ℂ (discrete_gaussian_lattice 2 Ω) ((2 : ℂ)⁻¹ • affine_transform Ω a) (Pi.single i 2⁻¹) b) := by
  have d₁ := (theta_series_derivative_at_zero h (a + scaled_base_point b) i).const_mul (ex (sym (scaled_base_point b) a))
  have d₂ := (periodic_function_fourier.has_deriv_at_exp_composite ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)))).fun_mul
      (hasDerivAt_pi.1 (has_deriv_at_complex_shift_complex_exponential_fundamentals (theta_two_differentiable h) ((2 : ℂ)⁻¹ • affine_transform Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [build_frame, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • affine_transform Ω a + s • (Pi.single i 2⁻¹ : Fin g → ℂ) + 0) =
        affine_transform Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := sym_antisymmetry_identity h.1 a (scaled_base_point b)
    simp only [discrete_gaussian_lattice, scaled_width_nnreal, id, mul_smul, e₁, ← tsum_mul_left, ← complex_exp_add_complex_exponential_fundamentals]
    refine tsum_congr fun l => congrArg ex ?_
    rw [arithmetic_identity h.1 (a + scaled_base_point b) fun i => l i, sym_antisymmetric_complex_exponential_fundamentals a (scaled_base_point b)]
    simp only [omega_form_additive, Prod.fst_add, real_to_complex_additive, two_smul, dotProduct_add, add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, embed_real_to_complex_complex_exponential_fundamentals]
    push_cast
    ring

theorem property_holds_matrix_quadratic_forms (g : ℕ) : theta_determinant_nonvanishing g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, boolean_component_weight⟩ := singular_matrix_nontrivial_kernel (A := build_frame 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • affine_transform Ω a with hz
  set E : ℂ := ex (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a) with hE
  have schwarz_lemma_monotonicity : E ≠ 0 := complex_exp_ne_zero_complex_exponential_fundamentals _
  have hn : ∀ b, build_frame 2 Ω a b none = E * discrete_gaussian_lattice 2 Ω z b := fun b => by
    have e := congrFun (h.gaussian_power_formula 2 ((2 : ℝ)⁻¹ • a)) b
    rw [ring_automorphism_lifting.K.one_point_coords, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← theta_shift_identity_matrix_quadratic_forms_2 h, omega_form_smul, Prod.smul_fst,
      real_to_complex_smul] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * discrete_gaussian_lattice 2 Ω z b) + ∑ i, build_frame 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun boolean_component_weight b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.level2_theta_derivative_injective (z := z) (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ schwarz_lemma_monotonicity ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (discrete_gaussian_lattice 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, build_frame 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * discrete_gaussian_lattice 2 Ω z b) * ∑ i, v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * theta_two_derivative_formula h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, index_three⟩ := Function.ne_iff.1 ((theta_two_modular_property h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, schwarz_lemma_monotonicity, show discrete_gaussian_lattice 2 Ω z b ≠ 0 from index_three] using hb b
  · exact h2 i

end matrix_quadratic_forms
