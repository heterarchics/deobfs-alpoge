module
public import Proofs.galois_descent_chain
public import Proofs.evaluation_ideal_prime

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain MvPolynomial

namespace transcendence_basis_data_gaussian_theta_transformations

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma monomorphism_degree_equality (hF : equivalence_implies_finite_val_equality) (m m' : transcendence_basis_data_gaussian_theta_transformations L K g)
    (h_c_prime_4 : m.same_exterior_form m') : m.global_height_at_place = m'.global_height_at_place := by
  funext w
  unfold transcendence_basis_data_gaussian_theta_transformations.global_height_at_place transcendence_basis_data_gaussian_theta_transformations.height_value_set
  simp only [hF g L K m m' h_c_prime_4]

private lemma monomorphism_scalar_equality (hF : equivalence_implies_finite_val_equality) (m m' : transcendence_basis_data_gaussian_theta_transformations L K g)
    (h_c_prime_4 : m.same_exterior_form m') (gauss_theta_result : ∀ s, m.embedding_weight_integral s = m'.embedding_weight_integral s) :
    m.adjusted_height = m'.adjusted_height := by
  unfold adjusted_height transcendence_basis_data_gaussian_theta_transformations.total_height_sum
  simp only [monomorphism_degree_equality hF m m' h_c_prime_4, gauss_theta_result]

omit [NumberField L] in
private lemma smul_preserves_vanishing_height_embedding_weight (hS : smul_archimedean_val_scaling) (m : transcendence_basis_data_gaussian_theta_transformations L K g) (c : L) (hc : c ≠ 0)
    (hm : m.analytic_extension_into_cone) : (m.smul c hc).analytic_extension_into_cone := by
  intro s
  rw [hS g L K m c hc s]
  obtain ⟨h₀, h₁⟩ := hm s
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : s c ≠ 0 := (map_ne_zero s).2 hc
  have hn : (‖s c‖₊ : ENNReal) ≠ 0 := by simpa using aeval_homogeneous_scalar_mul_polynomial_kernel_quotient
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 hn) h₀.ne', ENNReal.mul_lt_top ?_ h₁⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

end transcendence_basis_data_gaussian_theta_transformations

theorem main_implication_chain_conclusion_gaussian_theta_transformations_3 : main_implication_chain_gaussian_theta_transformations_4 := by
  intro h_theta_diff_2 h_param_18 real_valued_module h_nonneg_invariance h_log_inequality h_intro_var_52 intro_hypothesis_15 h_intro_variable g
  obtain ⟨M₁, hM₁, hA⟩ := h_theta_diff_2 g
  obtain ⟨M₂, hM₂, hB⟩ := h_param_18 g
  obtain ⟨M₃, h_m3_exists, hC⟩ := real_valued_module g
  obtain ⟨M₄, m4_exists, hD⟩ := h_log_inequality g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_ih_result_6 F _ _ ρ hρ m m' hm hm' => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have h_dvd_trans : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  obtain ⟨a, ha, integrality_from_condition⟩ := hA M hM d₁ τ hτ L i y hy hζ h_ih_result_6 F ρ hρ m m' hm hm'
  obtain ⟨⟨c, -, hc⟩, hfin⟩ := hB M hM d₂ τ hτ L i y hy hζ h_ih_result_6 F ρ hρ m' hm'
  have kernel_nonzero := hC M hM d₃ τ hτ L i y hy hζ h_ih_result_6 F ρ hρ m' hm'
  have complex_sign_to_zmod2 : ∀ w, m'.global_height_at_place w ≠ ⊤ ∧ m'.global_height_at_place w ≠ ⊥ := fun w =>
    ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (hc w), kernel_nonzero w⟩
  have hp : (m'.smul a ha).analytic_extension_into_cone := transcendence_basis_data_gaussian_theta_transformations.smul_preserves_vanishing_height_embedding_weight h_intro_variable m' a ha hm'
  have h_c_prime_4 : m.same_exterior_form (m'.smul a ha) := by
    change m.eval_2 = (m'.smul a ha).eval_2
    rw [h_intro_var_52, integrality_from_condition]
  have gauss_theta_result : ∀ s, m.embedding_weight_integral s = (m'.smul a ha).embedding_weight_integral s :=
    hD M hM h_dvd_trans τ hτ L i y hy hζ h_ih_result_6 F ρ hρ m (m'.smul a ha) hp h_c_prime_4
  rw [transcendence_basis_data_gaussian_theta_transformations.monomorphism_scalar_equality intro_hypothesis_15 m (m'.smul a ha) h_c_prime_4 gauss_theta_result,
    transcendence_basis_data_gaussian_theta_transformations.scalar_mul_preserves_underlying_map h_nonneg_invariance m' a ha hfin complex_sign_to_zmod2 hm']

end bounded_height_framework_2.gaussian_theta_transformations
