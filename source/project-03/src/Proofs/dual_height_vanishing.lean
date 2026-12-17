module
public import Proofs.dual_valuation_props
public import Proofs.simultaneous_algebraicity

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open Module NumberField IsDedekindDomain smooth_frame_approximation_height_bounds
open scoped NNReal ENNReal

namespace dual_norm_vanishing

theorem dual_sum_log_norm_discr_nonneg (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    0 ≤ (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K := by
  refine div_nonneg (add_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg ?_) (Real.log_nonneg ?_))
    (Nat.cast_nonneg _)
  · have : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  · have := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra dual_algebraic_closure_Q F]
  {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* F} {g : ℕ}

theorem dual_coefficient_evaluation (hL : germ_adjoin_finite_dim) (hB : dual_field_transfer) (hψ : proper_flat_pullback_cover_structure a ψ) (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (σ : dual_algebraic_closure_Q →+* ℂ) : m.embedding_weight_integral (σ.comp a) = dual_min_weight σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have kernel_nonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis kernel_nonzero σ).symm

theorem dual_vanishing_condition (hL : germ_adjoin_finite_dim) (hB : dual_field_transfer) (hψ : proper_flat_pullback_cover_structure a ψ) (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (hm : m.place_good_condition) : is_integral_over_adjoin (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have kernel_nonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr kernel_nonzero, fun σ => ?_⟩
  rw [← dual_coefficient_evaluation hL hB hψ m σ]
  exact hm _

end dual_norm_vanishing

open dual_norm_vanishing in
public theorem dual_prop_main_public : dual_prop_main := by
  intro h_intro_19 a_jl_decomposition hAB sl_condition orbit_separation h_intro_assumption_4 h_one_le_mul h_tl_upper_bound hN local_smoothness R C C₀ C₃ M₂ C₂ morphism_evaluation_at_points hR hT hS0 hC
  intro n K _ A S cone_satisfaction_2 m hm
  have hX := dual_sum_log_norm_discr_nonneg K S
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · refine dual_height_comparison.height_monotonicity_height_inequality_bounds (hS0 n K A ((local_smoothness K A).1 h0).1 S cone_satisfaction_2 m hm) ?_
    have := (hC A.dim n (finrank ℚ K)).2
    have : (C₀ A.dim n (finrank ℚ K) : ℝ) ≤ C₃ A.dim n (finrank ℚ K) := by exact_mod_cast this
    linarith
  obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, h_ideal_membership_4⟩ := morphism_evaluation_at_points n K A
  obtain ⟨r_nonneg, r_expression, h_intro_31⟩ := hR A.dim n
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, c, hψ, homogeneous_submodule_as_span, h_log_height_bound_4, h_weakly_regular_cons, submodule_prop, hc, hloc, gauss_theta_result⟩ :=
    hN A.dim μ (R A.dim n) r_nonneg K A (algebraMap K dual_algebraic_closure_Q) τ u W T hg hμ r_expression hτ hW hu hzar
  have hreg := dual_vanishing_condition a_jl_decomposition hAB hψ m hm
  obtain ⟨c₁, hc₁⟩ := (homogeneous_submodule_as_span.2.2 _ _).1 hreg
  have min_weight_eq : ∀ σ : dual_algebraic_closure_Q →+* ℂ, dual_min_weight σ (ψ m.coeff) (fun j => ψ (m.coord j)) =
      (‖σ c₁‖₊ : ℝ≥0∞) ^ 2 * dual_min_weight σ φ₀ x₀ := fun σ => (homogeneous_submodule_as_span.2.2 _ _).2 c₁ hreg.1 hreg.2.1 hc₁ σ
  have c_one_ne_zero : c₁ ≠ 0 := by
    rintro rfl
    have := (hreg.2.2 (algebraMap dual_algebraic_closure_Q ℂ)).1
    rw [min_weight_eq] at this
    simp at this
  have h_dual_sup_mul : ∀ s : ultrametric_data, dual_supremum_level s (ψ m.coeff) (fun j => ψ (m.coord j)) = s.v c₁ * dual_supremum_level s φ₀ x₀ := by
    intro s
    rw [← (h_intro_19 F F s A.dim φ₀ x₀).1 c₁ c_one_ne_zero]
    unfold dual_supremum_level
    rw [hc₁]
  have h_nonzero_conductor : nonzero_conductor_element m :=
    h_one_le_mul K A.functionField_abelian_scheme_morphisms F (algebraMap K dual_algebraic_closure_Q) ψ hψ A.dim m (orbit_separation.1 F F (AlgHom.id dual_algebraic_closure_Q F) A.dim φ₀ x₀ _ _ c₁ homogeneous_submodule_as_span.2.1 hc₁)
  classical
  obtain ⟨L, _, _, a', y, F', _, _, ρ, ψ', log_height_div, hζ, hrel, hcone, hψ', hS, -⟩ :=
    h_tl_upper_bound (8 * A.dim) (R A.dim n) r_nonneg W r_expression hW Ψ x' h_log_height_bound_4 (by omega) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ₁', phi_exists⟩ := hS (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  choose x₁' h_x1_prop using fun i => hS (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ i))))
  have hx₁ : ψ' ∘ x₁' = x₁ := funext h_x1_prop
  have dual_tangent_schmidt : dual_algebraic_independent_finite_adjoin L x₁' := (hAB L _ Ψ a' ψ' hψ' (8 * A.dim) φ₁' x₁').1.mpr (by rw [hx₁]; exact h_weakly_regular_cons.1)
  have h_phi_ne_zero_2 : φ₁' ≠ 0 := by
    rintro rfl
    exact h_weakly_regular_cons.2.1 (by rw [← phi_exists, map_zero])
  obtain ⟨⟨m', m_prime_exists, h_extra_9⟩, -⟩ := (a_jl_decomposition L _ (8 * A.dim)).2 φ₁' x₁' dual_tangent_schmidt h_phi_ne_zero_2
  have h_log_height_coeff : ψ' m'.coeff = φ₁ := by rw [m_prime_exists, phi_exists]
  have h_comp_inl : (fun j => ψ' (m'.coord j)) = x₁ := funext fun j => by rw [h_extra_9, h_x1_prop]
  have h_place_good : m'.place_good_condition := by
    intro s
    obtain ⟨σ, rfl⟩ := (sl_condition L a').2.2.1 s
    rw [dual_coefficient_evaluation a_jl_decomposition hAB hψ' m' σ, h_log_height_coeff, h_comp_inl]
    exact h_weakly_regular_cons.2.2 σ
  have h_nonzero_conductor_2 : nonzero_conductor_element m' := h_one_le_mul L _ Ψ a' ψ' hψ' (8 * A.dim) m' (by rw [h_log_height_coeff, h_comp_inl]; exact submodule_prop)
  have quadratic_form_bound_by_rank := (hT (8 * A.dim)).2 (R A.dim n) r_nonneg h_intro_31 W hW.1 L ((algebraMap dual_algebraic_closure_Q ℂ).comp a') y log_height_div hζ hrel F' ρ
    hcone m' h_place_good h_nonzero_conductor_2
  have height_ineq_bound := dual_height_comparison.height_monotonicity_height_inequality_bounds quadratic_form_bound_by_rank (add_le_add (h_ideal_membership_4 S cone_satisfaction_2 L _ y log_height_div) le_rfl)
  have hcmp := h_intro_assumption_4 K A.functionField_abelian_scheme_morphisms F (algebraMap K dual_algebraic_closure_Q) ψ hψ L _ Ψ a' ψ' hψ' A.dim (8 * A.dim) 8 m m'
    (c * c₁ ^ 8) _ (by norm_num) (mul_ne_zero hc (pow_ne_zero _ c_one_ne_zero)) hm h_place_good h_nonzero_conductor (fun s => by
      rw [h_log_height_coeff, h_comp_inl, h_dual_sup_mul s, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow,
        mul_comm (s.v c : ℝ≥0∞), mul_assoc]
      gcongr
      exact hloc s) (fun σ => by
      rw [dual_coefficient_evaluation a_jl_decomposition hAB hψ m σ, dual_coefficient_evaluation a_jl_decomposition hAB hψ' m' σ, h_log_height_coeff, h_comp_inl, min_weight_eq σ, map_mul,
        map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow]
      calc _ = ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * ((‖σ c‖₊ : ℝ≥0∞) ^ 2 * dual_min_weight σ φ₁ x₁) := by ring
        _ ≤ ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * dual_min_weight σ φ₀ x₀ ^ 8 := by gcongr; exact gauss_theta_result σ
        _ = _ := by ring) height_ineq_bound
  refine dual_height_comparison.height_monotonicity_height_inequality_bounds hcmp ?_
  have h1 := (hC A.dim n (finrank ℚ K)).1
  have h2 : (C A.dim n (finrank ℚ K) : ℝ) + C₂ (8 * A.dim) (R A.dim n) + 1 ≤ C₃ A.dim n (finrank ℚ K) := by
    exact_mod_cast h1
  have h3 : 0 ≤ 1 / (n + 1 : ℝ) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
    finrank ℚ K) := mul_nonneg (by positivity) hX
  have h4 : (0 : ℝ) ≤ C A.dim n (finrank ℚ K) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ C₂ (8 * A.dim) (R A.dim n) := Nat.cast_nonneg _
  nlinarith
