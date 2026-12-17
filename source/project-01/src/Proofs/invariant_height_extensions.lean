module
public import Proofs.adelic_height_formula

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain MvPolynomial

namespace transcendence_basis_data_gaussian_theta_transformations

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem smul_preserves_invariant (h₀ : adelic_degree_formula) (h₁ : sum_log_embeddings_equals_log_norm)
    (h₂ : product_formula_for_nonzero_element_gaussian_theta_transformations) (h₃ : smul_archimedean_val_scaling) (h₄ : smul_finite_val_shift) (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (c : L) (hc : c ≠ 0) (hfin : (Function.support m.global_height_at_place).Finite)
    (complex_sign_to_zmod2 : ∀ w, m.global_height_at_place w ≠ ⊤ ∧ m.global_height_at_place w ≠ ⊥) (hreg : m.analytic_extension_into_cone) :
    (m.smul c hc).adjusted_height = m.adjusted_height := by
  obtain ⟨hsupp, hsum⟩ := h₂ L c hc
  set a : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => -((valuation_log_gaussian_theta_transformations w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) with ha
  have hF : ∀ w, m.global_height_at_place w = ((m.global_height_at_place w).toReal : EReal) :=
    fun w => (EReal.coe_toReal (complex_sign_to_zmod2 w).1 (complex_sign_to_zmod2 w).2).symm
  have hF' : ∀ w, (m.smul c hc).global_height_at_place w = (((m.global_height_at_place w).toReal + a w : ℝ) : EReal) := by
    intro w
    rw [h₄ g L K m c hc w, EReal.coe_add, ← hF w]
  have support_finite_4 : (Function.support fun w => (m.global_height_at_place w).toReal).Finite := by
    refine hfin.subset fun w hw h0 => hw ?_
    simp only [h0, EReal.toReal_zero]
  have h_support_finite_11 : (Function.support a).Finite := by
    refine hsupp.subset fun w hw h0 => hw ?_
    simp only [ha, h0, neg_zero]
  have ceil_bound_2 : (m.smul c hc).analytic_extension_into_cone := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    rw [h₃ g L K m c hc s]
    refine ⟨ENNReal.mul_pos (pow_ne_zero 2 (by simpa using hs)) (hreg s).1.ne', ?_⟩
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (hreg s).2
  have h_support_finite_6 : (Function.support (m.smul c hc).global_height_at_place).Finite := by
    refine (support_finite_4.union h_support_finite_11).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    apply hw
    rw [hF' w, h.1, h.2]
    simp
  have h_intro_var_37 : ∀ w, (m.smul c hc).global_height_at_place w ≠ ⊤ ∧ (m.smul c hc).global_height_at_place w ≠ ⊥ := fun w => by
    rw [hF' w]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have e₁ : ∀ w, ((m.smul c hc).global_height_at_place w).toReal = (m.global_height_at_place w).toReal + a w := fun w => by
    rw [hF' w, EReal.toReal_coe]
  have gauss_theta_result : ∀ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log ((m.smul c hc).embedding_weight_integral s).toReal =
      Real.log ‖s c‖ + (1 / 2 : ℝ) * Real.log (m.embedding_weight_integral s).toReal := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    have hpos : 0 < (m.embedding_weight_integral s).toReal := ENNReal.toReal_pos (hreg s).1.ne' (hreg s).2.ne
    rw [h₃ g L K m c hc s, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hs)) hpos.ne', Real.log_pow]
    push_cast
    ring
  have hsa : ∑ᶠ w, a w = -Real.log |(Algebra.norm ℚ c : ℝ)| := by
    rw [ha, finsum_neg_distrib, hsum]
  rw [h₀ g L K _ ceil_bound_2 h_support_finite_6 h_intro_var_37, h₀ g L K m hreg hfin complex_sign_to_zmod2, EReal.coe_eq_coe_iff]
  simp only [e₁]
  rw [finsum_add_distrib support_finite_4 h_support_finite_11, hsa, Finset.sum_congr rfl fun s _ => gauss_theta_result s,
    Finset.sum_add_distrib, h₁ L c hc]
  ring

end transcendence_basis_data_gaussian_theta_transformations

theorem existence_of_field_extension_with_morphism (h : ideal_is_prime_gaussian_theta_transformations_4) {g : ℕ} (M : ℕ) (L : Type) [Field L]
    (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
      kernel_equals_evaluation_ideal L i τ M F ρ := by
  have := h g M L i τ hτ
  let Q := MvPolynomial (derivation_rank_kernel_structure g M) L ⧸ extended_vanishing_ideal L i τ M
  refine ⟨FractionRing Q, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L Q (FractionRing Q)).comp (Ideal.Quotient.mkₐ L _), ?_⟩
  unfold kernel_equals_evaluation_ideal
  ext P
  simp only [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [IsFractionRing.to_map_eq_zero_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

namespace transcendence_basis_data_gaussian_theta_transformations

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem equivalent_elements_have_same_invariant (h₅ : equivalence_implies_finite_val_equality) (h₆ : common_ring_existence)
    (h₇ : archimedean_val_equality_from_ring_and_data) (h₈ : equivalence_implies_archimedean_val_equality) (m m' : transcendence_basis_data_gaussian_theta_transformations L K g)
    (h_c_prime_4 : m.same_exterior_form m') : m.adjusted_height = m'.adjusted_height := by
  have hfin : ∀ w, m.global_height_at_place w = m'.global_height_at_place w := by
    intro w
    unfold transcendence_basis_data_gaussian_theta_transformations.global_height_at_place transcendence_basis_data_gaussian_theta_transformations.height_value_set
    simp only [h₅ g L K m m' h_c_prime_4]
  obtain ⟨n, n', hle, hx, hf, hle', hx', hf', mv_poly_bounded⟩ := h₆ g L K m m'
  have hn : n.same_exterior_form n' := by
    have e₁ : m.eval_2 = n.eval_2 := by simp only [transcendence_basis_data_gaussian_theta_transformations.eval_2, hf, hx]
    have e₂ : m'.eval_2 = n'.eval_2 := by simp only [transcendence_basis_data_gaussian_theta_transformations.eval_2, hf', hx']
    unfold transcendence_basis_data_gaussian_theta_transformations.same_exterior_form
    rw [← e₁, ← e₂]
    exact h_c_prime_4
  have gauss_theta_result : ∀ s, m.embedding_weight_integral s = m'.embedding_weight_integral s := fun s => by
    rw [h₇ g L K m n hle hx hf s, h₈ g L K n n' mv_poly_bounded hn s, ← h₇ g L K m' n' hle' hx' hf' s]
  unfold adjusted_height transcendence_basis_data_gaussian_theta_transformations.total_height_sum
  simp only [hfin, gauss_theta_result]

end transcendence_basis_data_gaussian_theta_transformations

theorem auxiliary_conclusion_gaussian_theta_transformations_2 (h₁ : differentiability_of_periodic_function) (h₂ : prop_imp_differentiability_to_ideal_prime_gaussian_theta_transformations_2)
    (h₃ : homogeneous_component_in_ideal_gaussian_theta_transformations_2) (h₄ : prop_imp_homogeneous_and_prime_to_transcendence)
    (h₅ : prop_imp_transcendence_to_module_property) : existence_of_module_with_property :=
  h₅ (h₄ h₃ (h₂ h₁))

theorem existence_of_bound_and_regular_element (hP : ideal_is_prime_gaussian_theta_transformations_4) (hR : existence_of_module_with_property) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
        proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
          kernel_equals_evaluation_ideal L i τ M F ρ ∧ ∃ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone := by
  obtain ⟨M₀, h₀, hR'⟩ := hR g
  refine ⟨M₀, h₀, fun M hM hd τ hτ L _ _ i y hy => ?_⟩
  obtain ⟨F, _, _, ρ, hρ⟩ := existence_of_field_extension_with_morphism hP M L i τ hτ
  exact ⟨F, _, _, ρ, hρ, hR' M hM hd τ hτ L i y hy F ρ hρ⟩

namespace transcendence_basis_data_gaussian_theta_transformations

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

end transcendence_basis_data_gaussian_theta_transformations

theorem auxiliary_implication_gaussian_theta_transformations (h₁ : transcendence_basis_valuation_subring_existence) (h₂ : prop_imp_main_to_scalar_tower) :
    scalar_tower_height_one_nonempty :=
  h₂ h₁

end bounded_height_framework_2.gaussian_theta_transformations
