import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Set

namespace theta_series_lie_algebra.block_matrix_decomposition

local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

variable {G : ℕ}

def cross_rel (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (period_domain_seminorm_axiom_bundle⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₂

theorem lower_right_block_zero_implies_delta_zero (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_extra_hypothesis_5 : period_domain_seminorm_axiom_bundle.det ≠ 0) (T₀ : Matrix (Fin G) (Fin G) ℂ)
    (hcol : ∀ a j, period_domain_seminorm_axiom_bundle a (Sum.inl j) = Matrix.fromRows T₀ 1 a j) (Δ : Matrix (Fin G) (Fin G) ℂ)
    (h : cross_rel period_domain_seminorm_axiom_bundle Δ = 0) : Δ = 0 := by
  have aux_result_2 : IsUnit period_domain_seminorm_axiom_bundle.det := isUnit_iff_ne_zero.2 h_extra_hypothesis_5
  set Y := period_domain_seminorm_axiom_bundle⁻¹ ⬝ₘ Matrix.fromRows Δ 0 with hY
  have h_bound_plus_kappa : Y = Matrix.fromRows Y.toRows₁ 0 := by
    rw [← h, cross_rel, ← hY, Matrix.fromRows_toRows]
  have e : Matrix.fromRows Δ 0 = period_domain_seminorm_axiom_bundle ⬝ₘ Y := by
    rw [hY, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ aux_result_2, Matrix.one_mul]
  rw [h_bound_plus_kappa] at e
  have e2 : period_domain_seminorm_axiom_bundle ⬝ₘ Matrix.fromRows Y.toRows₁ (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows T₀ 1 ⬝ₘ Y.toRows₁ := by
    ext a j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hcol]
  rw [e2] at e
  have g_inverse_lipschitz := congrArg Matrix.toRows₂ e
  simp only [Matrix.toRows₂_fromRows, Matrix.fromRows_mul, Matrix.one_mul] at g_inverse_lipschitz
  have eventually_property_c_at_top := congrArg Matrix.toRows₁ e
  simp only [Matrix.toRows₁_fromRows, Matrix.fromRows_mul] at eventually_property_c_at_top
  rw [← g_inverse_lipschitz, Matrix.mul_zero] at eventually_property_c_at_top
  exact eventually_property_c_at_top

def Ab (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (period_domain_seminorm_axiom_bundle⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₁
def q_expansion_image_ball (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (period_domain_seminorm_axiom_bundle⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₂

theorem mem_open_map_mul (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_extra_hypothesis_5 : period_domain_seminorm_axiom_bundle.det ≠ 0) (A k M : Matrix (Fin G) (Fin G) ℂ)
    (e : Matrix.fromRows A 1 ⬝ₘ k = period_domain_seminorm_axiom_bundle ⬝ₘ Matrix.fromRows 1 M) : Ab period_domain_seminorm_axiom_bundle A * k = 1 ∧ q_expansion_image_ball period_domain_seminorm_axiom_bundle A * k = M := by
  have aux_result_2 : IsUnit period_domain_seminorm_axiom_bundle.det := isUnit_iff_ne_zero.2 h_extra_hypothesis_5
  have e2 : (period_domain_seminorm_axiom_bundle⁻¹ ⬝ₘ Matrix.fromRows A 1) ⬝ₘ k = Matrix.fromRows 1 M := by
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ aux_result_2, Matrix.one_mul]
  rw [← Matrix.fromRows_toRows (period_domain_seminorm_axiom_bundle⁻¹ ⬝ₘ Matrix.fromRows A 1), Matrix.fromRows_mul] at e2
  exact ⟨by simpa [Ab] using congrArg Matrix.toRows₁ e2, by simpa [q_expansion_image_ball] using congrArg Matrix.toRows₂ e2⟩

theorem lower_right_block_linearity (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    q_expansion_image_ball period_domain_seminorm_axiom_bundle (T + t • Δ) = q_expansion_image_ball period_domain_seminorm_axiom_bundle T + t • cross_rel period_domain_seminorm_axiom_bundle Δ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [q_expansion_image_ball, cross_rel, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem upper_left_block_linearity (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    Ab period_domain_seminorm_axiom_bundle (T + t • Δ) = Ab period_domain_seminorm_axiom_bundle T + t • (period_domain_seminorm_axiom_bundle⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₁ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [Ab, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem has_deriv_at_t_mul_h {h : ℂ → ℂ} (hc : ContinuousAt h 0) : HasDerivAt (fun t => t * h t) (h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have e : ∀ t ∈ ({0}ᶜ : Set ℂ), slope (fun t => t * h t) 0 t = h t := by
    intro t ht
    rw [slope_def_field]
    simp only [zero_mul, sub_zero]
    field_simp [show t ≠ 0 from ht]
  exact (tendsto_nhdsWithin_of_tendsto_nhds hc).congr' (eventually_nhdsWithin_of_forall fun t ht => (e t ht).symm)

open MvPolynomial in
def iterated_twist (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) :
    Matrix (Fin G ⊕ Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (period_domain_seminorm_axiom_bundle⁻¹.map C) ⬝ₘ Matrix.fromRows (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin G × Fin G) ℂ)) 1

def generic_lower_right_block (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Matrix (Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (iterated_twist period_domain_seminorm_axiom_bundle).toRows₂ * ((iterated_twist period_domain_seminorm_axiom_bundle).toRows₁).adjugate

def eval_at_matrix (T : Matrix (Fin G) (Fin G) ℂ) : MvPolynomial (Fin G × Fin G) ℂ →+* ℂ := MvPolynomial.eval fun p => T p.1 p.2

theorem generic_matrix_eval_specializes (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (iterated_twist period_domain_seminorm_axiom_bundle).map (eval_at_matrix T) = period_domain_seminorm_axiom_bundle⁻¹ ⬝ₘ Matrix.fromRows T 1 := by
  ext a j
  simp only [iterated_twist, Matrix.map_apply, Matrix.mul_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  rcases k with k | k <;> simp [eval_at_matrix, Matrix.one_apply, apply_ite]
  all_goals (split_ifs <;> simp_all)

theorem generic_lower_right_eval_specializes (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (generic_lower_right_block period_domain_seminorm_axiom_bundle).map (eval_at_matrix T) = q_expansion_image_ball period_domain_seminorm_axiom_bundle T * (Ab period_domain_seminorm_axiom_bundle T).adjugate := by
  have h1 : ((iterated_twist period_domain_seminorm_axiom_bundle).toRows₁).map (eval_at_matrix T) = Ab period_domain_seminorm_axiom_bundle T := by
    rw [Ab, ← generic_matrix_eval_specializes]; rfl
  have h2 : ((iterated_twist period_domain_seminorm_axiom_bundle).toRows₂).map (eval_at_matrix T) = q_expansion_image_ball period_domain_seminorm_axiom_bundle T := by
    rw [q_expansion_image_ball, ← generic_matrix_eval_specializes]; rfl
  rw [generic_lower_right_block, Matrix.map_mul, ← h1, ← h2]
  congr 1
  exact (RingHom.map_adjugate (eval_at_matrix T) _)

theorem linear_map_matrix_expansion_block_matrix_decomposition_2 (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) (M : Matrix (Fin G) (Fin G) ℂ) :
    φ M = ∑ i, ∑ j, M i j * φ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

def transcendental_witness (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin G × Fin G) ℂ :=
  ∑ i, ∑ j, generic_lower_right_block period_domain_seminorm_axiom_bundle i j * MvPolynomial.C (φ (Matrix.single i j 1))

theorem eval_mv_poly_adjugate_identity (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ)
    (T : Matrix (Fin G) (Fin G) ℂ) : eval_at_matrix T (transcendental_witness period_domain_seminorm_axiom_bundle φ) = φ (q_expansion_image_ball period_domain_seminorm_axiom_bundle T * (Ab period_domain_seminorm_axiom_bundle T).adjugate) := by
  rw [linear_map_matrix_expansion_block_matrix_decomposition_2 φ, ← generic_lower_right_eval_specializes]
  simp only [transcendental_witness, map_sum, map_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [eval_at_matrix]

theorem upper_integral_scaling (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ Δ' : Matrix (Fin G) (Fin G) ℂ) :
    cross_rel period_domain_seminorm_axiom_bundle (Δ - Δ') = cross_rel period_domain_seminorm_axiom_bundle Δ - cross_rel period_domain_seminorm_axiom_bundle Δ' := by
  have e : Matrix.fromRows (Δ - Δ') (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows Δ 0 - Matrix.fromRows Δ' 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [cross_rel, e, Matrix.mul_sub]
  ext i j
  simp

theorem entry_formula (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (X : Matrix (Fin G) (Fin G) ℂ) (i j : Fin G) :
    cross_rel period_domain_seminorm_axiom_bundle X i j = ∑ k, period_domain_seminorm_axiom_bundle⁻¹ (Sum.inr i) (Sum.inl k) * X k j := by
  simp [cross_rel, Matrix.mul_apply, Fintype.sum_sum_type]

theorem right_inverse_implies_left_inverse {A k : Matrix (Fin G) (Fin G) ℂ} (h : A * k = 1) : k * A = 1 := by
  have hu : IsUnit A.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one this)
  rw [← Matrix.inv_eq_right_inv h]
  exact Matrix.nonsing_inv_mul _ hu

theorem ab_continuous_in_matrix (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Continuous fun X : Matrix (Fin G) (Fin G) ℂ => Ab period_domain_seminorm_axiom_bundle X := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Ab, Matrix.toRows₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]
  fun_prop

theorem analytic_family_tangent_space_characterization {m : ℕ} (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_extra_hypothesis_5 : period_domain_seminorm_axiom_bundle.det ≠ 0)
    (T₀ : Matrix (Fin G) (Fin G) ℂ) (hcol : ∀ a j, period_domain_seminorm_axiom_bundle a (Sum.inl j) = Matrix.fromRows T₀ 1 a j)
    {D' : Set (Fin m → ℂ)} (hD' : IsOpen D') (h0 : (0 : Fin m → ℂ) ∈ D')
    (Φ : (Fin m → ℂ) → Matrix (Fin G) (Fin G) ℂ) (Ξ : Fin m → Matrix (Fin G) (Fin G) ℂ)
    (h_stabilizer_15 : LinearIndependent ℂ Ξ) (han : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D') (phi_zero : Φ 0 = T₀)
    (log_height_rational_bound : ∀ c ∈ D', ∃ k : Matrix (Fin G) (Fin G) ℂ, k.det ≠ 0 ∧
      Matrix.fromRows (Φ c) 1 ⬝ₘ k = period_domain_seminorm_axiom_bundle ⬝ₘ Matrix.fromRows 1 (∑ i, c i • Ξ i))
    (V : Set (Matrix (Fin G) (Fin G) ℂ))
    (hV : ∀ Δ, Δ ∈ V ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) :
    ∃ 𝒬 : Set (MvPolynomial (Fin G × Fin G) ℂ),
      (∀ P ∈ 𝒬, ∀ T ∈ Φ '' D', MvPolynomial.eval (fun p => T p.1 p.2) P = 0) ∧
      ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => MvPolynomial.eval (fun p => (T₀ + t • Δ) p.1 p.2) P) 0 = 0) → Δ ∈ V := by
  classical
  refine ⟨{P | ∃ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ, (∀ i, φ (Ξ i) = 0) ∧ P = transcendental_witness period_domain_seminorm_axiom_bundle φ}, ?_, ?_⟩
  · rintro P ⟨φ, hφ, rfl⟩ T ⟨c, hc, rfl⟩
    change eval_at_matrix (Φ c) (transcendental_witness period_domain_seminorm_axiom_bundle φ) = 0
    rw [eval_mv_poly_adjugate_identity]
    obtain ⟨k, -, hk⟩ := log_height_rational_bound c hc
    obtain ⟨h1, h2⟩ := mem_open_map_mul period_domain_seminorm_axiom_bundle h_extra_hypothesis_5 (Φ c) k _ hk
    have h3 : k * Ab period_domain_seminorm_axiom_bundle (Φ c) = 1 := right_inverse_implies_left_inverse h1
    have e : q_expansion_image_ball period_domain_seminorm_axiom_bundle (Φ c) * (Ab period_domain_seminorm_axiom_bundle (Φ c)).adjugate = (Ab period_domain_seminorm_axiom_bundle (Φ c)).det • ∑ i, c i • Ξ i := by
      calc q_expansion_image_ball period_domain_seminorm_axiom_bundle (Φ c) * (Ab period_domain_seminorm_axiom_bundle (Φ c)).adjugate
          = q_expansion_image_ball period_domain_seminorm_axiom_bundle (Φ c) * (k * Ab period_domain_seminorm_axiom_bundle (Φ c)) * (Ab period_domain_seminorm_axiom_bundle (Φ c)).adjugate := by rw [h3, Matrix.mul_one]
        _ = (q_expansion_image_ball period_domain_seminorm_axiom_bundle (Φ c) * k) * (Ab period_domain_seminorm_axiom_bundle (Φ c) * (Ab period_domain_seminorm_axiom_bundle (Φ c)).adjugate) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [e, map_smul, map_sum]
    simp [hφ]
  · intro Δ hΔ
    obtain ⟨kappa_injective, -, transition_matrix_existence⟩ := log_height_rational_bound 0 h0
    rw [phi_zero] at transition_matrix_existence
    obtain ⟨h_poly_coeff_nonneg, hB0⟩ := mem_open_map_mul period_domain_seminorm_axiom_bundle h_extra_hypothesis_5 T₀ kappa_injective _ transition_matrix_existence
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hB0
    have h_left_inverse_2 : kappa_injective * Ab period_domain_seminorm_axiom_bundle T₀ = 1 := right_inverse_implies_left_inverse h_poly_coeff_nonneg
    have poly_eval_nonzero_2 : q_expansion_image_ball period_domain_seminorm_axiom_bundle T₀ = 0 := by
      calc q_expansion_image_ball period_domain_seminorm_axiom_bundle T₀ = q_expansion_image_ball period_domain_seminorm_axiom_bundle T₀ * (kappa_injective * Ab period_domain_seminorm_axiom_bundle T₀) := by rw [h_left_inverse_2, Matrix.mul_one]
        _ = (q_expansion_image_ball period_domain_seminorm_axiom_bundle T₀ * kappa_injective) * Ab period_domain_seminorm_axiom_bundle T₀ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hB0, Matrix.zero_mul]
    have normalized_cross_term : (Ab period_domain_seminorm_axiom_bundle T₀).det ≠ 0 := by
      have := congrArg Matrix.det h_poly_coeff_nonneg
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    have h_continuous_dual_pair : ∀ X : Matrix (Fin G) (Fin G) ℂ, Continuous fun t : ℂ => Ab period_domain_seminorm_axiom_bundle (T₀ + t • X) := by
      intro X
      simp only [upper_left_block_linearity]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have homogeneous_poly_deriv_at_zero : ∀ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ,
        deriv (fun t : ℂ => eval_at_matrix (T₀ + t • Δ) (transcendental_witness period_domain_seminorm_axiom_bundle φ)) 0 = φ (cross_rel period_domain_seminorm_axiom_bundle Δ * (Ab period_domain_seminorm_axiom_bundle T₀).adjugate) := by
      intro φ
      have e : ∀ t : ℂ, eval_at_matrix (T₀ + t • Δ) (transcendental_witness period_domain_seminorm_axiom_bundle φ) = t * φ (cross_rel period_domain_seminorm_axiom_bundle Δ * (Ab period_domain_seminorm_axiom_bundle (T₀ + t • Δ)).adjugate) := by
        intro t
        rw [eval_mv_poly_adjugate_identity, lower_right_block_linearity, poly_eval_nonzero_2, zero_add, Matrix.smul_mul, map_smul, smul_eq_mul]
      simp only [e]
      have hc : ContinuousAt (fun t : ℂ => φ (cross_rel period_domain_seminorm_axiom_bundle Δ * (Ab period_domain_seminorm_axiom_bundle (T₀ + t • Δ)).adjugate)) 0 :=
        ((LinearMap.continuous_of_finiteDimensional φ).comp
          (continuous_const.matrix_mul (h_continuous_dual_pair Δ).matrix_adjugate)).continuousAt
      have k := has_deriv_at_t_mul_h hc
      simp only [zero_smul, add_zero] at k
      exact k.deriv
    have htan : ∀ y : Fin m → ℂ, cross_rel period_domain_seminorm_axiom_bundle (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) =
        (∑ i, y i • Ξ i) * Ab period_domain_seminorm_axiom_bundle T₀ := by
      intro y
      have hdiff : DifferentiableAt ℂ (fun w i j => Φ w i j) 0 :=
        differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => (han i j 0 h0).differentiableAt
      have has_deriv_at_smul_single : HasDerivAt (fun s : ℂ => fun i j => Φ (s • y) i j) (fderiv ℂ (fun w i j => Φ w i j) 0 y) 0 := by
        have matrix_right_inverse : HasDerivAt (fun s : ℂ => s • y) ((1 : ℂ) • y) 0 := (hasDerivAt_id (0 : ℂ)).smul_const y
        rw [one_smul] at matrix_right_inverse
        have matrix_left_inverse : HasFDerivAt (fun w i j => Φ w i j) (fderiv ℂ (fun w i j => Φ w i j) 0) ((0 : ℂ) • y) := by
          rw [zero_smul]
          exact hdiff.hasFDerivAt
        exact matrix_left_inverse.comp_hasDerivAt (0 : ℂ) matrix_right_inverse
      have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in 𝓝 (0 : ℂ), s • y ∈ D' := by
        have : Continuous fun s : ℂ => s • y := continuous_id.smul continuous_const
        exact this.continuousAt.preimage_mem_nhds (by rw [zero_smul]; exact hD'.mem_nhds h0)
      ext i j
      have hL : HasDerivAt (fun s : ℂ => ∑ k, period_domain_seminorm_axiom_bundle⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j))
          (cross_rel period_domain_seminorm_axiom_bundle (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) i j) 0 := by
        rw [entry_formula]
        refine HasDerivAt.fun_sum fun k _ => ?_
        have := ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 has_deriv_at_smul_single) k)) j).sub_const (T₀ k j)
        simpa using this.const_mul (period_domain_seminorm_axiom_bundle⁻¹ (Sum.inr i) (Sum.inl k))
      have h_transform_set_2 : ContinuousAt (fun s : ℂ => ((∑ i, y i • Ξ i) * Ab period_domain_seminorm_axiom_bundle (Φ (s • y))) i j) 0 := by
        have forall_degree_cond : ContinuousAt (fun s : ℂ => Φ (s • y)) 0 :=
          continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
            ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 has_deriv_at_smul_single) a)) b).continuousAt
        have h1 : ContinuousAt (fun s : ℂ => Ab period_domain_seminorm_axiom_bundle (Φ (s • y))) 0 :=
          (ab_continuous_in_matrix period_domain_seminorm_axiom_bundle).continuousAt.comp (f := fun s : ℂ => Φ (s • y)) forall_degree_cond
        have h2 : Continuous fun M : Matrix (Fin G) (Fin G) ℂ => (∑ i, y i • Ξ i) * M :=
          continuous_const.matrix_mul continuous_id
        have : ContinuousAt (fun s : ℂ => (∑ i, y i • Ξ i) * Ab period_domain_seminorm_axiom_bundle (Φ (s • y))) 0 :=
          h2.continuousAt.comp (f := fun s : ℂ => Ab period_domain_seminorm_axiom_bundle (Φ (s • y))) h1
        exact (continuousAt_pi.1 (continuousAt_pi.1 this i)) j
      have hR := has_deriv_at_t_mul_h h_transform_set_2
      have q_exists : (fun s : ℂ => ∑ k, period_domain_seminorm_axiom_bundle⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j)) =ᶠ[𝓝 0]
          fun s => s * ((∑ i, y i • Ξ i) * Ab period_domain_seminorm_axiom_bundle (Φ (s • y))) i j := by
        filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with s hs
        obtain ⟨k, -, hk⟩ := log_height_rational_bound (s • y) hs
        obtain ⟨h1, h2⟩ := mem_open_map_mul period_domain_seminorm_axiom_bundle h_extra_hypothesis_5 (Φ (s • y)) k _ hk
        have h3 : k * Ab period_domain_seminorm_axiom_bundle (Φ (s • y)) = 1 := right_inverse_implies_left_inverse h1
        have hB : q_expansion_image_ball period_domain_seminorm_axiom_bundle (Φ (s • y)) = s • ((∑ i, y i • Ξ i) * Ab period_domain_seminorm_axiom_bundle (Φ (s • y))) := by
          calc q_expansion_image_ball period_domain_seminorm_axiom_bundle (Φ (s • y)) = q_expansion_image_ball period_domain_seminorm_axiom_bundle (Φ (s • y)) * (k * Ab period_domain_seminorm_axiom_bundle (Φ (s • y))) := by rw [h3, Matrix.mul_one]
            _ = (q_expansion_image_ball period_domain_seminorm_axiom_bundle (Φ (s • y)) * k) * Ab period_domain_seminorm_axiom_bundle (Φ (s • y)) := by rw [Matrix.mul_assoc]
            _ = _ := by
              rw [h2]
              simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, Matrix.smul_mul]
        have etale_lifting_3 : q_expansion_image_ball period_domain_seminorm_axiom_bundle (Φ (s • y)) = cross_rel period_domain_seminorm_axiom_bundle (Φ (s • y) - T₀) := by
          have := lower_right_block_linearity period_domain_seminorm_axiom_bundle T₀ (Φ (s • y) - T₀) 1
          rw [one_smul, add_sub_cancel, poly_eval_nonzero_2, zero_add, one_smul] at this
          exact this
        have := congrFun (congrFun (etale_lifting_3.symm.trans hB) i) j
        rw [entry_formula] at this
        simpa [Matrix.smul_apply, smul_eq_mul] using this
      have matrix_right_inverse := hL.congr_of_eventuallyEq q_exists.symm
      rw [matrix_right_inverse.unique hR]
      simp [phi_zero]
    set S : Submodule ℂ (Matrix (Fin G) (Fin G) ℂ) := Submodule.span ℂ (Set.range Ξ) with hS
    set ψ : Matrix (Fin G) (Fin G) ℂ → Matrix (Fin G) (Fin G) ℂ := fun X => cross_rel period_domain_seminorm_axiom_bundle X * (Ab period_domain_seminorm_axiom_bundle T₀).adjugate with hψ
    set L : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ := Fintype.linearCombination ℂ Ξ with h_theta_5
    have hL : ∀ c, L c = ∑ i, c i • Ξ i := fun c => Fintype.linearCombination_apply ℂ Ξ c
    have l_injective_x : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      rw [hL] at hc
      funext i
      exact Fintype.linearIndependent_iff.1 h_stabilizer_15 c hc i
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective L l_injective_x
    have proj_complement_in_span : ∀ c, π (L c) = c := fun c => by simpa using LinearMap.congr_fun hπ c
    have hypothesis_x : ψ Δ ∈ S := by
      by_contra hn
      have boolean_component_weight : ψ Δ - L (π (ψ Δ)) ≠ 0 := by
        intro e
        apply hn
        rw [sub_eq_zero] at e
        rw [e, hL]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨i, j, hij⟩ : ∃ i j, (ψ Δ - L (π (ψ Δ))) i j ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact boolean_component_weight (Matrix.ext hc)
      let φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ :=
        { toFun := fun M => (M - L (π M)) i j
          map_add' := by intro x y; simp only [map_add, Matrix.sub_apply, Matrix.add_apply]; ring
          map_smul' := by intro c x; simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
      have phi_vanishes : ∀ k, φ (Ξ k) = 0 := by
        intro k
        have e : Ξ k = L (Pi.single k 1) := by
          rw [hL]
          simp [Pi.single_apply]
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [e, proj_complement_in_span, sub_self, Matrix.zero_apply]
      have k := hΔ (transcendental_witness period_domain_seminorm_axiom_bundle φ) ⟨φ, phi_vanishes, rfl⟩
      change deriv (fun t : ℂ => eval_at_matrix (T₀ + t • Δ) (transcendental_witness period_domain_seminorm_axiom_bundle φ)) 0 = 0 at k
      rw [homogeneous_poly_deriv_at_zero] at k
      exact hij k
    obtain ⟨y', hy'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hypothesis_x
    set y : Fin m → ℂ := ((Ab period_domain_seminorm_axiom_bundle T₀).det)⁻¹ • y' with hy
    have hy_component : ψ (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) = ψ Δ := by
      have h_destructured_3 : ∑ i, y' i • Ξ i = cross_rel period_domain_seminorm_axiom_bundle Δ * (Ab period_domain_seminorm_axiom_bundle T₀).adjugate := hy'
      simp only [hψ]
      rw [htan, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, ← h_destructured_3, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hy, Pi.smul_apply, smul_eq_mul, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ normalized_cross_term, one_mul]
    have hinj : ∀ X X', ψ X = ψ X' → X = X' := by
      intro X X' h
      have hadj : IsUnit (Ab period_domain_seminorm_axiom_bundle T₀).adjugate.det := by
        rw [Matrix.det_adjugate]
        exact isUnit_iff_ne_zero.2 (pow_ne_zero _ normalized_cross_term)
      have h2 : cross_rel period_domain_seminorm_axiom_bundle X = cross_rel period_domain_seminorm_axiom_bundle X' := by
        have k := congrArg (· * ((Ab period_domain_seminorm_axiom_bundle T₀).adjugate)⁻¹) h
        simpa [hψ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hadj] using k
      have h3 : cross_rel period_domain_seminorm_axiom_bundle (X - X') = 0 := by rw [upper_integral_scaling, h2, sub_self]
      exact sub_eq_zero.1 (lower_right_block_zero_implies_delta_zero period_domain_seminorm_axiom_bundle h_extra_hypothesis_5 T₀ hcol _ h3)
    rw [hV]
    exact ⟨y, (hinj _ _ hy_component).symm⟩


end theta_series_lie_algebra.block_matrix_decomposition
