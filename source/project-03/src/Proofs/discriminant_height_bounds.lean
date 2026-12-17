module
public import Proofs.height_discriminant_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open NumberField IsDedekindDomain Module Height

theorem six_hypotheses_imply_discriminant_log_bound (h₁ : exists_galois_extension_statement) (h₂ : implies_is_galois_statement)
    (h₃ : unramified_in_statement_gaussian_theta_transformations_3) (h₄ : norm_sum_bound_statement) (h₅ : discriminant_ratio_monotone_statement)
    (h₆ : discriminant_bound_with_ramified_primes) : discriminant_log_bound_statement := by
  intro D d
  choose C₆ h_coord_height_3 using fun k : ℕ => h₆ D.factorial k
  refine ⟨∑ k ∈ Finset.range (d + 1), |C₆ k| + Real.log D.factorial, ?_⟩
  intro K L _ _ hKL hK hL S hS
  obtain ⟨L', existence_n_tau, hfin, h_deriv_degree_le, hstab, hfix⟩ := h₁ K L hKL
  have : NumberField L' := { }
  have log_upper_bound : K ≤ L' := hKL.trans existence_n_tau
  obtain ⟨T, hT, log_norm_bound⟩ := h₄ K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion log_upper_bound).toRingHom.toAlgebra
  have : IsGalois K L' := h₂ K L' log_upper_bound hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have abs_norm_pos_4 : 0 < finrank ℚ K := Module.finrank_pos
  have h_finrank_bound_4 : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ abs_norm_pos_4
    exact h1.trans (h_deriv_degree_le.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw kernel_nonzero hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, kernel_nonzero⟩
    have h_mem_set_5 : v ∉ S := fun boolean_component_weight => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ boolean_component_weight, rfl⟩)
    have h_intro_68 : v ∉ T := fun boolean_component_weight => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ boolean_component_weight, rfl⟩)
    have h_denominator_one : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => h_intro_68 (hT v h)
    exact h₃ K L' log_upper_bound hstab v (hfix v (hS v h_mem_set_5 h_denominator_one))
  have key := h_coord_height_3 (finrank ℚ K) K L' rfl h_finrank_bound_4 ((S ∪ T).image (·.asIdeal)) hunr
  have h_sum_log_bound : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have log_absnorm_sum : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion existence_n_tau).toRingHom.toAlgebra
    exact h₅ L L'
  have hC : C₆ (finrank ℚ K) ≤ ∑ k ∈ Finset.range (d + 1), |C₆ k| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |C₆ k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hK)))
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast abs_norm_pos_4
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) * ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h_sum_log_bound.trans log_absnorm_sum) (by positivity)
  have h_submodule_pow_le : height_one_spectrum_log_sum_gaussian_theta_transformations K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [height_one_spectrum_log_sum_gaussian_theta_transformations]
    field_simp
    ring
  linarith

theorem three_hypotheses_imply_height_bound_main (hT : height_bound_conjecture_gaussian_theta_transformations_3) (hA : height_bound_with_extension_statement)
    (hB : discriminant_log_bound_statement) : height_bound_main_statement_gaussian_theta_transformations := by
  intro g ε hε
  obtain ⟨M₁, hM₁, h_threshold_le_t⟩ := hT (8 * g) ε hε
  refine ⟨8 * M₁, by positivity, dvd_mul_right 8 M₁, fun M hM hdvd d => ?_⟩
  have z_sub_x_ne_zero : 8 ∣ M := (dvd_mul_right 8 M₁).trans hdvd
  have h1 : M₁ ∣ M := (dvd_mul_left M₁ 8).trans hdvd
  obtain ⟨D, hD⟩ := hA g M hM z_sub_x_ne_zero d
  obtain ⟨box_bound_combined, hCB⟩ := hB D d
  choose pair_zmod_function_space twisted_period_cond using h_threshold_le_t M hM h1
  refine ⟨D, (8 * g + ε) * box_bound_combined + ∑ k ∈ Finset.range (D + 1), |pair_zmod_function_space k|, ?_⟩
  intro K _ X S σ U t u hK hX cone_satisfaction_2 exp_nilpotent_intertiner
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, log_ratio_nonneg, hfac, opaque_X_property_from_group_data⟩ := hD K X S σ U t u hK hX cone_satisfaction_2 exp_nilpotent_intertiner
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, log_ratio_nonneg, hfac, ?_⟩
  have hθ := twisted_period_cond (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hCB K L hKL hK log_ratio_nonneg S opaque_X_property_from_group_data
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have boolean_weight : pair_zmod_function_space (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D + 1), |pair_zmod_function_space k| := by
    have a : pair_zmod_function_space (finrank ℚ L) / finrank ℚ L ≤ |pair_zmod_function_space (finrank ℚ L)| / finrank ℚ L :=
      div_le_div_of_nonneg_right (le_abs_self _) hpos.le
    have b : |pair_zmod_function_space (finrank ℚ L)| / finrank ℚ L ≤ |pair_zmod_function_space (finrank ℚ L)| := div_le_self (abs_nonneg _) house_one_le_one_house_function_and_theta_polynomials
    have c : |pair_zmod_function_space (finrank ℚ L)| ≤ ∑ k ∈ Finset.range (D + 1), |pair_zmod_function_space k| :=
      Finset.single_le_sum (f := fun k => |pair_zmod_function_space k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le log_ratio_nonneg))
    linarith
  have independent_on_Z : (0 : ℝ) ≤ 8 * g + ε := by positivity
  have h_theta_4 : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + ε) * (Real.log |(discr L : ℝ)| / finrank ℚ L) + pair_zmod_function_space (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdisc independent_on_Z
  nlinarith

theorem conclusion_from_all_hypotheses (hT : height_bound_conjecture_gaussian_theta_transformations_3) (hA : height_bound_with_extension_statement)
    (h₁ : exists_galois_extension_statement) (h₂ : implies_is_galois_statement) (h₃ : unramified_in_statement_gaussian_theta_transformations_3)
    (h₄ : norm_sum_bound_statement) (h₅ : discriminant_ratio_monotone_statement) (h₆ : discriminant_bound_with_ramified_primes) :
    height_bound_main_statement_gaussian_theta_transformations :=
  three_hypotheses_imply_height_bound_main hT hA (six_hypotheses_imply_discriminant_log_bound h₁ h₂ h₃ h₄ h₅ h₆)

end bounded_height_framework.gaussian_theta_transformations
