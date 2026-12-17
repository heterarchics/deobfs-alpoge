module
public import Proofs.homogeneous_system_bounds
public import Proofs.bilinear_homogeneous_system

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

namespace resultant_gauss_norm_bound

variable {K : Type} [Field K] {q : ℕ}

theorem coeff_linear_combination_linear_form_coefficient_bounds (c : Fin q → K) (μ : Fin q →₀ ℕ) :
    (∑ j, C (c j) * X j : MvPolynomial (Fin q) K).coeff μ =
      ∑ j, if Finsupp.single j 1 = μ then c j else 0 := by
  simp only [coeff_sum, coeff_C_mul, coeff_X]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem coeff_linear_combination_dichotomy (c : Fin q → K) (μ : Fin q →₀ ℕ) :
    (∑ j, C (c j) * X j : MvPolynomial (Fin q) K).coeff μ = 0 ∨
      ∃ j, (∑ j, C (c j) * X j : MvPolynomial (Fin q) K).coeff μ = c j := by
  rw [coeff_linear_combination_linear_form_coefficient_bounds]
  by_cases h : ∃ j, Finsupp.single j 1 = μ
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, ?_⟩
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hi
      have : Finsupp.single i 1 ≠ μ := by
        rw [← hj]
        intro h'
        exact hi ((Finsupp.single_left_inj one_ne_zero).mp h')
      simp [this]
    · simp
  · push Not at h
    exact Or.inl (Finset.sum_eq_zero fun j _ => by simp [h j])

theorem absval_linear_form_bound (v : AbsoluteValue K ℝ) (c : Fin q → K) :
    sum_natAbs_coeffs v (∑ j, C (c j) * X j : MvPolynomial (Fin q) K) ≤ ∑ j, v (c j) := by
  set f : MvPolynomial (Fin q) K := ∑ j, C (c j) * X j
  have hsub : f.support ⊆ Finset.univ.image fun j : Fin q => Finsupp.single j 1 := by
    intro μ hμ
    rw [mem_support_iff, coeff_linear_combination_linear_form_coefficient_bounds] at hμ
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    have : Finsupp.single j 1 = μ := by
      by_contra h
      simp [h] at hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, this⟩
  have hinj : Set.InjOn (fun j : Fin q => Finsupp.single j 1) (Finset.univ : Finset (Fin q)) :=
    fun i _ j _ h => (Finsupp.single_left_inj one_ne_zero).mp h
  calc sum_natAbs_coeffs v f = ∑ μ ∈ f.support, v (f.coeff μ) := rfl
    _ ≤ ∑ μ ∈ Finset.univ.image (fun j : Fin q => Finsupp.single j 1), v (f.coeff μ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => v.nonneg _
    _ = ∑ j, v (f.coeff (Finsupp.single j 1)) := Finset.sum_image hinj
    _ = ∑ j, v (c j) := Finset.sum_congr rfl fun j _ => by
        simp only [f, coeff_linear_combination_linear_form_coefficient_bounds]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [(Finsupp.single_left_inj one_ne_zero).not.mpr hi]
        · simp

theorem absval_linear_form_uniform_bound (v : AbsoluteValue K ℝ) (c : Fin q → K) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ j, v (c j) ≤ B) : linf_norm_polynomial v (∑ j, C (c j) * X j : MvPolynomial (Fin q) K) ≤ B := by
  refine Real.iSup_le (fun μ => ?_) hB
  rcases coeff_linear_combination_dichotomy c μ.1 with h | ⟨j, h⟩
  · rw [h, map_zero]; exact hB
  · rw [h]; exact hc j

end resultant_gauss_norm_bound

open resultant_gauss_norm_bound in
theorem scaled_root_parameter_bound : resultant_gauss_norm_bound := by
  intro K _ v κ q z y b hz hy p
  rw [bilinear_form_expansion_sigma_ideal_homogeneous_decomposition]
  have hb : 0 ≤ v (z b) := v.nonneg _
  have H_product_rule : ∀ i l j, v (z i * y j l) ≤ v (z b) ^ 2 := fun i l j => by
    rw [map_mul, sq]
    exact mul_le_mul (hz i) (hy j l) (v.nonneg _) hb
  constructor
  · refine (absval_linear_form_bound v _).trans ?_
    calc ∑ j, v (z p.1 * y j p.2 - z p.2 * y j p.1) ≤ ∑ _j : Fin q, 2 * v (z b) ^ 2 :=
          Finset.sum_le_sum fun j _ => by
            refine (v.sub_le_add _ _).trans ?_
            linarith [H_product_rule p.1 p.2 j, H_product_rule p.2 p.1 j]
      _ = 2 * q * v (z b) ^ 2 := by simp; ring
  · intro boolean_component_weight
    refine absval_linear_form_uniform_bound v _ (sq_nonneg _) fun j => ?_
    rw [sub_eq_add_neg]
    refine (boolean_component_weight _ _).trans (max_le (H_product_rule p.1 p.2 j) ?_)
    rw [v.map_neg]
    exact H_product_rule p.2 p.1 j

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
