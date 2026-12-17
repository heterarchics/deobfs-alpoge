module
public import Proofs.dual_valuation_props
public import Proofs.height_bound_base_change
public import Proofs.number_field_embeddings
public import Proofs.tensor_lift_injectivity
public import Proofs.embedding_norm_product

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open Module NumberField IsDedekindDomain smooth_frame_approximation_height_bounds
open scoped NNReal ENNReal nonZeroDivisors

namespace dual_height_comparison

theorem exists_finite_dim_extension_for_matrix {K L₁ : Type} [Field K] [NumberField K] [Field L₁] [NumberField L₁] (a : K →+* dual_algebraic_closure_Q)
    (e : L₁ →+* dual_algebraic_closure_Q) (c : dual_algebraic_closure_Q) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (a₂ : L₂ →+* dual_algebraic_closure_Q)
      (i : K →+* L₂) (i₁ : L₁ →+* L₂) (c₀ : L₂), a₂.comp i = a ∧ a₂.comp i₁ = e ∧ a₂ c₀ = c := by
  let aQ := a.toRatAlgHom
  let ring_of_integers_equiv_primitive_recursive_computability := e.toRatAlgHom
  haveI : FiniteDimensional ℚ aQ.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField aQ).toLinearEquiv
  haveI : FiniteDimensional ℚ ring_of_integers_equiv_primitive_recursive_computability.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ring_of_integers_equiv_primitive_recursive_computability).toLinearEquiv
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {c}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  let F := aQ.fieldRange ⊔ ring_of_integers_equiv_primitive_recursive_computability.fieldRange ⊔ IntermediateField.adjoin ℚ {c}
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance, algebraMap F dual_algebraic_closure_Q,
    a.codRestrict F.toSubfield fun x => (le_sup_left.trans le_sup_left : aQ.fieldRange ≤ F) ⟨x, rfl⟩,
    e.codRestrict F.toSubfield fun x => (le_sup_right.trans le_sup_left : ring_of_integers_equiv_primitive_recursive_computability.fieldRange ≤ F) ⟨x, rfl⟩,
    ⟨c, (le_sup_right : IntermediateField.adjoin ℚ {c} ≤ F) (IntermediateField.mem_adjoin_simple_self ℚ c)⟩,
    ?_, ?_, rfl⟩
  · ext x; rfl
  · ext x; rfl

theorem height_monotonicity_height_inequality_bounds {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : transcendence_basis_data_gaussian_theta_transformations L K g} {H₁ H₂ : ℝ} (h : height_bound_property_smooth_frame_approximation_height_bounds m H₁) (hH : H₁ ≤ H₂) : height_bound_property_smooth_frame_approximation_height_bounds m H₂ := by
  obtain ⟨L₁, _, _, a, h⟩ := h
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, hI, hIs, hle⟩ := h L' K' b hb
  exact ⟨I, hI, hIs, hle.trans hH⟩

theorem log2_le_level {x : ℝ≥0} {A A' : ℝ≥0∞} {r : ℕ} (hx : 0 < x) (hA : 0 < A) (hA' : A < ⊤) (hB : 0 < A')
    (hB' : A' < ⊤) (h : (x : ℝ≥0∞) ^ 2 * A' ≤ A ^ r) :
    2 * Real.log x + Real.log A'.toReal ≤ r * Real.log A.toReal := by
  have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top hA'.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at h'
  have h_num_ne_zero : 0 < A.toReal := ENNReal.toReal_pos hA.ne' hA'.ne
  have b_pos_x : 0 < A'.toReal := ENNReal.toReal_pos hB.ne' hB'.ne
  have hxpos : (0 : ℝ) < x := hx
  have nonvanishing_log_representation := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) b_pos_x.ne', Real.log_pow, Real.log_pow] at nonvanishing_log_representation
  push_cast at nonvanishing_log_representation
  linarith

theorem inverse_bound_from_power {x y : ℝ≥0} {N N' : ℝ≥0∞} {r : ℕ} (hx : x ≠ 0) (h1 : 1 ≤ (y : ℝ≥0∞) * N')
    (h : (x : ℝ≥0∞) * N' ≤ N ^ r) : 1 ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by
  have hxy : x⁻¹ * y * x = y := by rw [mul_comm x⁻¹ y, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  calc (1 : ℝ≥0∞) ≤ (y : ℝ≥0∞) * N' := h1
    _ = ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * ((x : ℝ≥0∞) * N') := by
      rw [← mul_assoc, ← ENNReal.coe_mul, hxy]
    _ ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by gcongr

end dual_height_comparison

public theorem dual_main_result_instance : dual_prop_p_dual_space_heights_3 := by
  intro h_intro_53 h_transfer_7 h_log_inequality h_exists_base h_valuation_norm algebraic_input K E F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat L E' F' _ _ _ _ _ _ b ψ' h_psi_prop_3
    g g' r m m' c H hr hc hreg h_level_bounds h_nonzero_conductor hloc gauss_theta_result hbelow
  classical
  obtain ⟨L₁, _, _, a₁, hm'⟩ := hbelow
  obtain ⟨e₁, he₁⟩ := (h_intro_53 L b).2.2.2 L₁ a₁
  obtain ⟨L₂, _, _, a₂, iK, i₁, c₀, h_dim_extension, hi₁, hc₀⟩ := dual_height_comparison.exists_finite_dim_extension_for_matrix a e₁ c
  obtain ⟨⟨K₂, _, _, _, hK₂⟩, hψ₂⟩ := (h_transfer_7 K E F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat).2 L₂ iK a₂ h_dim_extension
  obtain ⟨ψ₂, h_psi2_exists, h_psi2, -⟩ := hψ₂ K₂ hK₂
  letI : Algebra K L₂ := iK.toAlgebra
  obtain ⟨m₂, hx₂, hf₂, ha₂⟩ := main_result_gaussian_theta_transformations_25 g K L₂ E K₂ (algebraMap E K₂) hK₂ m
  obtain ⟨h_phi2_subadditive, h_equiv⟩ := height_bound_base_change_result g K L₂ E K₂ (algebraMap E K₂) m m₂ hK₂ hx₂ hf₂ ha₂
  have hj : a₂.comp (i₁.comp a₁) = b := by rw [← RingHom.comp_assoc, hi₁, he₁]
  obtain ⟨⟨obtained_component_2, _, _, _, h_decomp_17⟩, h_obtain_4⟩ := (h_transfer_7 L E' F' b ψ' h_psi_prop_3).2 L₂ (i₁.comp a₁) a₂ hj
  obtain ⟨h_result, h_second_9, witness_component_3, -⟩ := h_obtain_4 obtained_component_2 h_decomp_17
  obtain ⟨I, hI0, eq_maximal_ideal, h_bounded_growth_3⟩ := hm' L₂ obtained_component_2 i₁ h_decomp_17
  have h_witt_cond : ∀ e, h_result (algebraMap E' obtained_component_2 e) = ψ' e := fun e => congrArg (· e) witness_component_3
  have existence_special_eigenvector : ∀ e, ψ₂ (algebraMap E K₂ e) = ψ e := fun e => congrArg (· e) h_psi2
  have c_nonneg_x : c₀ ≠ 0 := by rintro rfl; exact hc (by rw [← hc₀, map_zero])
  have dual_tangent_schmidt : dual_algebraic_independent_finite_adjoin L₂ (algebraMap E' obtained_component_2 ∘ fun j => (m'.coord j : E')) := by
    rw [(h_exists_base L₂ obtained_component_2 F' a₂ h_result h_second_9 g' 0 _).1]
    have h := (h_exists_base L E' F' b ψ' h_psi_prop_3 g' 0 (fun j => (m'.coord j : E'))).1.mp ((h_log_inequality L E' g').1 m').1
    convert h using 1
    funext j
    simp [h_witt_cond]
  have hN := h_valuation_norm L₂ obtained_component_2 F' a₂ h_result h_second_9 g' (algebraMap E' obtained_component_2 m'.coeff)
    (algebraMap E' obtained_component_2 ∘ fun j => (m'.coord j : E')) I dual_tangent_schmidt hI0 (by rw [eq_maximal_ideal]; rfl)
  set J : FractionalIdeal (𝓞 L₂)⁰ L₂ := FractionalIdeal.spanSingleton (𝓞 L₂)⁰ c₀⁻¹ * I with def_j_eq
  have j_squared_eq_neg_one : J ≠ 0 :=
    mul_ne_zero ((FractionalIdeal.spanSingleton_ne_zero_iff).mpr (inv_ne_zero c_nonneg_x)) hI0
  have forall_s_exists_d : ∀ s : ultrametric_data, ∃ d ∈ J, 1 ≤ s.v (a₂ d) *
      dual_supremum_level s (ψ₂ m₂.coeff) (fun j => ψ₂ (m₂.coord j)) ^ r := by
    intro s
    obtain ⟨c', h_indicator_mul_eq, h1⟩ := hN s
    refine ⟨c₀⁻¹ * c', FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) h_indicator_mul_eq, ?_⟩
    have hx : s.v c ≠ 0 := (Valuation.ne_zero_iff s.v).mpr hc
    have hl := hloc s
    simp only [Function.comp_def, h_witt_cond] at h1
    simp only [hf₂, hx₂, existence_special_eigenvector]
    rw [map_mul, map_inv₀, hc₀, map_mul, map_inv₀]
    exact dual_height_comparison.inverse_bound_from_power hx h1 hl
  have hD := algebraic_input L₂ K₂ F a₂ ψ₂ h_psi2_exists g m₂ J r j_squared_eq_neg_one hr (h_phi2_subadditive.mpr h_nonzero_conductor) forall_s_exists_d
  refine dual_height_comparison.height_monotonicity_height_inequality_bounds (h_equiv _ hD) ?_
  have hσ : ∀ σ : L₂ →+* ℂ, 2 * Real.log ‖σ c₀‖ +
      Real.log (m'.embedding_weight_integral (σ.comp (i₁.comp a₁))).toReal ≤ r * Real.log (m.embedding_weight_integral (σ.comp iK)).toReal := by
    intro σ
    obtain ⟨τ, hτ⟩ := (h_intro_53 L₂ a₂).2.2.1 σ
    have h := gauss_theta_result τ
    have hb : τ.comp b = σ.comp (i₁.comp a₁) := by rw [← hj, ← RingHom.comp_assoc, hτ]
    have ha : τ.comp a = σ.comp iK := by rw [← h_dim_extension, ← RingHom.comp_assoc, hτ]
    have hcc : τ c = σ c₀ := by rw [← hc₀, ← hτ]; rfl
    rw [hb, ha, hcc] at h
    have hx : 0 < ‖σ c₀‖₊ := nnnorm_pos.mpr ((map_ne_zero σ).mpr c_nonneg_x)
    have h' := dual_height_comparison.log2_le_level hx (hreg _).1 (hreg _).2 (h_level_bounds _).1 (h_level_bounds _).2 h
    rwa [coe_nnnorm] at h'
  have hsum : 2 * (∑ σ : L₂ →+* ℂ, Real.log ‖σ c₀‖) +
      ∑ σ : L₂ →+* ℂ, Real.log (m'.embedding_weight_integral (σ.comp (i₁.comp a₁))).toReal ≤
      r * ∑ σ : L₂ →+* ℂ, Real.log (m.embedding_weight_integral (σ.comp iK)).toReal := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hσ σ
  rw [sum_log_embeddings_equals_log_norm_main L₂ c₀ c_nonneg_x] at hsum
  have h_majorant_bound : (∑ σ : L₂ →+* ℂ, Real.log (m'.embedding_weight_integral (σ.comp (i₁.comp a₁))).toReal) / finrank ℚ L₂ =
      (∑ t : L →+* ℂ, Real.log (m'.embedding_weight_integral t).toReal) / finrank ℚ L := by
    letI : Algebra L L₂ := (i₁.comp a₁).toAlgebra
    haveI : IsScalarTower ℚ L L₂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
    exact height_bound_base_change.sum_over_embeddings_averaging (K := L) (L := L₂) fun t => Real.log (m'.embedding_weight_integral t).toReal
  have h_n_ne_zero : (Algebra.norm ℚ c₀ : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr c_nonneg_x
  have h_jacobian_bound : (FractionalIdeal.absNorm I : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0
  have h_log_norm_eq_2 : Real.log (FractionalIdeal.absNorm J) =
      -Real.log |(Algebra.norm ℚ c₀ : ℝ)| + Real.log (FractionalIdeal.absNorm I) := by
    have hinv : Algebra.norm ℚ c₀⁻¹ = (Algebra.norm ℚ c₀)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ c_nonneg_x, map_one])
    rw [def_j_eq, map_mul, FractionalIdeal.absNorm_span_singleton, hinv, abs_inv, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_abs, Real.log_mul (inv_ne_zero (abs_ne_zero.mpr h_n_ne_zero)) h_jacobian_bound, Real.log_inv]
  have embedding_weight_eq : ∀ σ : L₂ →+* ℂ, m₂.embedding_weight_integral σ = m.embedding_weight_integral (σ.comp iK) := fun σ => ha₂ σ
  beta_reduce at h_bounded_growth_3
  rw [← Finset.sum_div] at h_bounded_growth_3
  simp only [embedding_weight_eq]
  rw [h_log_norm_eq_2, ← Finset.sum_div]
  have hn₂ : (0 : ℝ) < finrank ℚ L₂ := by exact_mod_cast Module.finrank_pos
  have scaled_bound_lower : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_r_le_r_prime : (0 : ℝ) < r := by exact_mod_cast hr
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m.embedding_weight_integral (σ.comp iK)).toReal) = S at hsum ⊢
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m'.embedding_weight_integral (σ.comp (i₁.comp a₁))).toReal) = T₂ at hsum h_majorant_bound
  generalize (∑ t : L →+* ℂ, Real.log (m'.embedding_weight_integral t).toReal) = T at h_majorant_bound h_bounded_growth_3
  generalize Real.log |(Algebra.norm ℚ c₀ : ℝ)| = N₂ at hsum ⊢
  generalize Real.log (FractionalIdeal.absNorm I : ℝ) = reversed_linear_poly_t at h_bounded_growth_3 ⊢
  generalize (finrank ℚ L₂ : ℝ) = n₂ at hn₂ h_majorant_bound h_bounded_growth_3 ⊢
  generalize (finrank ℚ L : ℝ) = place_ideal at scaled_bound_lower h_majorant_bound h_bounded_growth_3
  generalize (r : ℝ) = rr at h_r_le_r_prime hsum ⊢
  have hT : T₂ = n₂ * (T / place_ideal) := by rw [← h_majorant_bound]; field_simp
  have key : -((-N₂ + reversed_linear_poly_t) / rr + S / 2) / n₂ ≤ -(reversed_linear_poly_t / n₂ + T / 2 / place_ideal) / rr := by
    rw [div_le_div_iff₀ hn₂ h_r_le_r_prime]
    have e1 : ((-N₂ + reversed_linear_poly_t) / rr + S / 2) * rr = -N₂ + reversed_linear_poly_t + rr * S / 2 := by
      rw [add_mul, div_mul_cancel₀ _ h_r_le_r_prime.ne']; ring
    have e2 : (reversed_linear_poly_t / n₂ + T / 2 / place_ideal) * n₂ = reversed_linear_poly_t + T₂ / 2 := by
      rw [add_mul, div_mul_cancel₀ _ hn₂.ne', hT]; ring
    rw [neg_mul, neg_mul, e1, e2]
    linarith
  have h2 := div_le_div_of_nonneg_right h_bounded_growth_3 h_r_le_r_prime.le
  linarith

end bounded_height_framework.gaussian_theta_transformations.Dual
