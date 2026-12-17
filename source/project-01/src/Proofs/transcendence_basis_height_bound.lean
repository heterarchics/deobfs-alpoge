module
public import Proofs.dual_valuation_props
public import Proofs.fractional_ideal_valuation_count
public import Proofs.derivation_valuation_ring

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open scoped nonZeroDivisors NNReal ENNReal

namespace dual_transcendence_basis_discriminant
open NumberField IsDedekindDomain FractionalIdeal smooth_frame_approximation_height_bounds smooth_frame_approximation_height_bounds.valuation_height_one_bounds

theorem pair_gives_transcendence_basis {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} {y : Fin n → K}
    (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L y) : IsTranscendenceBasis L y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem determinant_negation {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    eval_2 L (-φ) x = -eval_2 L φ x := by
  unfold eval_2
  exact neg_smul _ _

theorem height_one_spectrum_ideal_element_bound {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {I : FractionalIdeal (𝓞 L)⁰ L} (hI : I ≠ 0) : ∃ c ∈ I, c ≠ 0 ∧ valuation_log_gaussian_theta_transformations w c ≤ count L w I := by
  classical
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have h_w_nonneg : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have h_deriv_integrable : I * W ≤ I := by
    calc I * W ≤ I * 1 := mul_right_mono coeIdeal_le_one
      _ = I := mul_one I
  have kernel_nonzero : I * W ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [count_mul L w hI h_w_nonneg, count_self] at this
    omega
  obtain ⟨c, h_is_integral_29, h_lt_2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h_deriv_integrable kernel_nonzero)
  have hc0 : c ≠ 0 := fun h => h_lt_2 (h ▸ zero_mem _)
  refine ⟨c, h_is_integral_29, hc0, not_lt.1 fun hlt => h_lt_2 ?_⟩
  have hJ1 : spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ 1 := by
    calc spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ I * I⁻¹ := mul_left_mono (spanSingleton_le_iff_mem.2 h_is_integral_29)
      _ = 1 := mul_inv_cancel₀ hI
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := le_one_iff_exists_coeIdeal.1 hJ1
  have j_nonzero : (J : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
    rw [left_kernel_of_one_minus_eps]; exact mul_ne_zero (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI)
  have j_squared_eq_neg_one : J ≠ 0 := fun h => j_nonzero (by rw [h]; simp)
  have h_factorization_13 : count L w (J : FractionalIdeal (𝓞 L)⁰ L) = valuation_log_gaussian_theta_transformations w c - count L w I := by
    rw [left_kernel_of_one_minus_eps, count_mul L w (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI), count_span_singleton_eq_valuation w hc0,
      count_inv]
    ring
  rw [count_coe L w j_squared_eq_neg_one] at h_factorization_13
  have hdvd : w.asIdeal ∣ J := (Associates.count_ne_zero_iff_dvd j_squared_eq_neg_one w.irreducible).1 (by omega)
  have homogeneous_submodule_as_span : spanSingleton (𝓞 L)⁰ c = (J : FractionalIdeal (𝓞 L)⁰ L) * I := by
    rw [left_kernel_of_one_minus_eps, mul_assoc, inv_mul_cancel₀ hI, mul_one]
  rw [← spanSingleton_le_iff_mem, homogeneous_submodule_as_span, mul_comm (J : FractionalIdeal (𝓞 L)⁰ L) I]
  exact mul_right_mono ((coeIdeal_le_coeIdeal L).2 (Ideal.le_of_dvd hdvd))

end dual_transcendence_basis_discriminant

open dual_transcendence_basis_discriminant NumberField IsDedekindDomain FractionalIdeal smooth_frame_approximation_height_bounds smooth_frame_approximation_height_bounds.valuation_height_one_bounds in
public theorem dual_main_result : dual_prop_k_dual_space_heights_3 := by
  intro h_witness_97 adjoin_le_sup sl_condition h_product_bound_3 L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g φ x I hx hI0 s_param s
  classical
  obtain ⟨w, hw⟩ := (sl_condition L a).2.1 s
  obtain ⟨O, h_obtain_open, h_valuation_3, h_base_case⟩ := differential_form_valuation_count_base_case L K g (eval_2 L φ x) I hI0 s_param w
  obtain ⟨T, hT⟩ := transcendence_basis_valuation_bound_valuation_height_one_bounds_2 L K g w O x (pair_gives_transcendence_basis hx) h_obtain_open h_valuation_3
  have h_equivariant_perm : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L T := ((h_witness_97 L K g x).2.2 hx).2.1 T hT.indep
  obtain ⟨v, neg_j_matrix_linear_form, h_boolean_weight, h_val_psi_iff⟩ := h_product_bound_3 L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g s w O T hw hT h_equivariant_perm
  obtain ⟨f₀, hf₀, -⟩ := ((h_witness_97 L K g T).2.2 h_equivariant_perm).1 (eval_2 L φ x)
  have group_convolution_form : eval_2 dual_algebraic_closure_Q (ψ φ) (ψ ∘ x) = eval_2 dual_algebraic_closure_Q (ψ f₀) (ψ ∘ T) := by
    have h := (adjoin_le_sup L K dual_algebraic_closure_Q F a ψ g 2 ![φ, -f₀] ![x, T] nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.1).1 (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hf₀, determinant_negation, add_neg_cancel])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h
    rwa [determinant_negation, add_neg_eq_zero] at h
  have hnorm : ((v (ψ f₀) : ℝ≥0) : ℝ≥0∞) ≤ dual_supremum_level s (ψ φ) (ψ ∘ x) := by
    unfold dual_supremum_level
    exact le_iSup₂_of_le v (v (ψ f₀)) (le_iSup_of_le ⟨neg_j_matrix_linear_form, ψ ∘ T, ψ f₀, h_boolean_weight, group_convolution_form, rfl⟩ le_rfl)
  have hconst : ∀ c : L, v (ψ (algebraMap L K c)) = s.v (a c) := fun c => by
    rw [← RingHom.comp_apply ψ (algebraMap L K), nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.1, RingHom.comp_apply, neg_j_matrix_linear_form.const]
  obtain ⟨c₁, h_ideal_bound_2, c_one_ne_zero, hc₁⟩ := height_one_spectrum_ideal_element_bound w hI0
  by_cases hf : f₀ = 0
  · exfalso
    have valuation_bound_submodule := abs_norm_ne_zero w
    have hc0 : c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹ ≠ 0 := mul_ne_zero c_one_ne_zero (inv_ne_zero valuation_bound_submodule)
    have hreg : differential_form_generated_by L O (algebraMap L K (c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹) • eval_2 L φ x) := by
      rw [hf₀, hf]
      refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
      simp [eval_2]
    have h := h_base_case _ hc0 hreg
    rw [normalized_valuation_mul w c_one_ne_zero (inv_ne_zero valuation_bound_submodule), weight_inv] at h
    have := abs_norm_weight_positive w
    omega
  obtain ⟨e, he0, hfe, hef⟩ := valuation_subring_fractional_approximation_valuation_height_one_bounds_2 L K w O h_obtain_open h_valuation_3 f₀ hf
  have hreg : differential_form_generated_by L O (algebraMap L K e⁻¹ • eval_2 L φ x) := by
    refine ⟨1, fun _ => algebraMap L K e⁻¹ * f₀, fun _ => T, fun _ => ⟨?_, hT.mem⟩, ?_⟩
    · rw [map_inv₀, inv_mul_eq_div]; exact hfe
    · rw [hf₀, Fin.sum_univ_one, eval_2, smul_smul]
  have hle := h_base_case e⁻¹ (inv_ne_zero he0) hreg
  rw [weight_inv] at hle
  refine ⟨c₁, h_ideal_bound_2, ?_⟩
  have c1_e_nonzero : c₁ * e ≠ 0 := mul_ne_zero c_one_ne_zero he0
  have hint : algebraMap L K (c₁ * e)⁻¹ ∈ O := (h_valuation_3 _).2 ((valuation_le_one_iff_weight_nonneg w (inv_ne_zero c1_e_nonzero)).2
    (by rw [weight_inv, normalized_valuation_mul w c_one_ne_zero he0]; omega))
  have hc' : algebraMap L K c₁ ≠ 0 := (_root_.map_ne_zero _).2 c_one_ne_zero
  have coroot_commutes_with_other_e : algebraMap L K e ≠ 0 := (_root_.map_ne_zero _).2 he0
  have hy0 : algebraMap L K c₁ * f₀ ≠ 0 := mul_ne_zero hc' hf
  have h_inv_in_o : (algebraMap L K c₁ * f₀)⁻¹ ∈ O := by
    have h : (algebraMap L K c₁ * f₀)⁻¹ = algebraMap L K (c₁ * e)⁻¹ * (algebraMap L K e / f₀) := by
      rw [map_inv₀, map_mul]; field_simp
    rw [h]; exact O.mul_mem hint hef
  have hv1 : 1 ≤ v (ψ (algebraMap L K c₁ * f₀)) := by
    have h1 := (h_val_psi_iff _).1 h_inv_in_o
    rw [map_inv₀, map_inv₀] at h1
    have hpos : 0 < v (ψ (algebraMap L K c₁ * f₀)) :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero ψ).2 hy0))
    exact (inv_le_one₀ hpos).1 h1
  rw [map_mul, map_mul, hconst] at hv1
  calc (1 : ℝ≥0∞) ≤ ((s.v (a c₁) * v (ψ f₀) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hv1
    _ = (s.v (a c₁) : ℝ≥0∞) * (v (ψ f₀) : ℝ≥0∞) := ENNReal.coe_mul _ _
    _ ≤ (s.v (a c₁) : ℝ≥0∞) * dual_supremum_level s (ψ φ) (ψ ∘ x) := by gcongr

end bounded_height_framework_2.gaussian_theta_transformations.Dual
