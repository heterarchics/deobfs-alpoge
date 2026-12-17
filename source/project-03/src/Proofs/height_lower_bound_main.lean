import Proofs.elliptic_curve_height_bound

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace tensor_injectivity_height_bound

variable {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}

theorem tensor_product_map_injective_dual_spectrum_kahler :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F) = (Algebra.TensorProduct.rid K K F).toAlgHom := by
    ext a
    simp
  rw [h]
  exact (Algebra.TensorProduct.rid K K F).injective

theorem height_one_spectrum_bound_tensor_injectivity_height_bound [NumberField K] (m : transcendence_basis_data_gaussian_theta_transformations K F g)
    (nonvanishing_log_representation : ∀ O : ValuationSubring F, kaehler_form_in_subring O 1 (m.canonical_kahler_generator K F))
    (w : HeightOneSpectrum (𝓞 K)) : m.global_height_at_place w ≤ 0 := by
  unfold transcendence_basis_data_gaussian_theta_transformations.global_height_at_place
  refine iInf_le_of_le K ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le (Algebra.id K) ?_
  refine iInf_le_of_le F ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le (Algebra.id F) ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le w ?_
  refine iInf_le_of_le tensor_product_map_injective_dual_spectrum_kahler ?_
  refine iInf_le_of_le ?_ ?_
  · simp
  refine iInf_le_of_le (fun c => by simp) ?_
  refine iSup_le fun O => iSup_le fun _ => iSup_le fun _ => ?_
  refine sInf_le_of_le (b := ((0 : ℝ) : EReal)) ⟨0, ⟨1, one_ne_zero, ?_, ?_⟩, rfl⟩ le_rfl
  · simpa using nonvanishing_log_representation O
  · simp [local_height_contribution_gaussian_theta_transformations, valuation_log_gaussian_theta_transformations]

end tensor_injectivity_height_bound

theorem tensor_injectivity_height_bound : height_lower_bound_number_field_neron_group_law_main_theorems := by
  intro K F _ _ _ _ g m V hV gauss_theta_result nonvanishing_log_representation
  have hfin : m.total_height_sum ≤ 0 := by
    unfold transcendence_basis_data_gaussian_theta_transformations.total_height_sum
    have h0 : ∑' w : HeightOneSpectrum (𝓞 K), (m.global_height_at_place w).toENNReal = 0 :=
      ENNReal.tsum_eq_zero.mpr fun w =>
        EReal.toENNReal_of_nonpos (tensor_injectivity_height_bound.height_one_spectrum_bound_tensor_injectivity_height_bound m nonvanishing_log_representation w)
    rw [h0]
    simp
    exact EReal.coe_ennreal_nonneg _
  have log_height_bound_2 : ∀ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s) ≤
      ((Real.log V / 2 : ℝ) : EReal) := by
    intro s
    have h1 : ENNReal.log (m.embedding_weight_integral s) ≤ (Real.log V : EReal) := by
      rw [← ENNReal.log_ofReal_of_pos hV]
      exact ENNReal.log_le_log (gauss_theta_result s)
    calc ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s)
        ≤ ((1 / 2 : ℝ) : EReal) * (Real.log V : EReal) :=
          mul_le_mul_of_nonneg_left h1 (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
      _ = ((Real.log V / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          congr 1
          ring
  have h_embedding_weight_sum_bound : ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s) ≤
      ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
    calc ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s)
        ≤ ∑ _s : K →+* ℂ, ((Real.log V / 2 : ℝ) : EReal) :=
          Finset.sum_le_sum fun s _ => log_height_bound_2 s
      _ = ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
          rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, ← EReal.coe_nsmul,
            _root_.nsmul_eq_mul]
  unfold transcendence_basis_data_gaussian_theta_transformations.adjusted_height
  rw [EReal.le_neg, ← EReal.coe_neg]
  calc m.total_height_sum + ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s)
      ≤ 0 + ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := add_le_add hfin h_embedding_weight_sum_bound
    _ = ((-(finrank ℚ K * (-Real.log V / 2)) : ℝ) : EReal) := by
        rw [zero_add]
        congr 1
        ring

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
