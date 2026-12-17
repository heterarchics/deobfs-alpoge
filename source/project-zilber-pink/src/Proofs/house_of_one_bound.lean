import Proofs.number_field_height_bound_2

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.number_field_height_bound
open MvPolynomial NumberField bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.linear_form_height_main (linear_in_finite_part sum_elim_split_linear_form_height_main)
open Fintype (card)

namespace house_of_one_basic

theorem house_one_le_one_house_of_one_basic {F : Type} [Field F] [NumberField F] : house (1 : F) ≤ 1 := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  simp

theorem log_house_of_one_is_zero {F : Type} [Field F] [NumberField F] : bounded_height_framework.height_bound_monomial_system.log_house (1 : 𝓞 F) = 0 := by
  rw [bounded_height_framework.height_bound_monomial_system.log_house, show ((1 : 𝓞 F) : F) = 1 by simp]
  rw [max_eq_left house_one_le_one_house_of_one_basic, Real.log_one]

theorem exists_max_valuation_element_house_of_one_basic {F ι : Type} [Field F] [Fintype ι] (v : F → ℝ) (boolean_component_weight : ∀ a, 0 < v a ↔ a ≠ 0)
    (μ : ι → F) (I₀ : ι) (h₀ : μ I₀ ≠ 0) : ∃ I, μ I ≠ 0 ∧ ∀ I', v (μ I') ≤ v (μ I) := by
  obtain ⟨I, -, hI⟩ := Finset.exists_max_image Finset.univ (fun I => v (μ I)) ⟨I₀, Finset.mem_univ _⟩
  refine ⟨I, fun house_zero_eq_zero_house_function_and_theta_polynomials => ?_, fun I' => hI I' (Finset.mem_univ _)⟩
  have hle := hI I₀ (Finset.mem_univ _)
  have hzero' : ¬ 0 < v 0 := fun h => (boolean_component_weight 0).1 h rfl
  rw [house_zero_eq_zero_house_function_and_theta_polynomials] at hle
  exact hzero' (lt_of_lt_of_le ((boolean_component_weight _).2 h₀) hle)

end house_of_one_basic

open house_of_one_basic in
theorem is_number_field_height_bound : house_of_one_basic := by
  intro F γ σ _ _ _ _ _ r 𝓛 c₀ x V A h_extra_24 ρ hρ 𝒮 c t ϑ _ hypothesis_name hA z' Λ hΛ h_deformation hdir
  choose L hL using fun l => linear_in_finite_part 𝒮 c t ϑ l
  have hx := h_extra_24.ne_zero
  have a_jl_decomposition : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, sum_elim_split_linear_form_height_main] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → F) l,
      x l * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, sum_elim_split_linear_form_height_main, a_jl_decomposition, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h_det_formula : ∀ I, 𝒮.next_lead_determinant c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [structure_quotient_projection_lift.next_lead_determinant]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.next_lead_determinant c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have house_one_le_one_house_function_and_theta_polynomials : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, h_extra_24.rational_independence_exponentiation]
    rw [h_det_formula, house_one_le_one_house_function_and_theta_polynomials, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  have differentiability_of_matrix_determinant : ∀ I, 𝒮.next_lead_determinant c t ϑ I ≠ 0 → (A.submatrix id I).det ≠ 0 := fun I hI house_zero_eq_zero_house_function_and_theta_polynomials =>
    hI (by rw [h_det_formula, house_zero_eq_zero_house_function_and_theta_polynomials, mul_zero])
  have h_forall_b_y : ∀ b y (I : Fin 𝓛.s → σ ⊕ Fin r),
      (∀ j, ((fun l => x l * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) (I j) = 0) →
      ∀ j, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) y) (I j) = 0 := by
    intro b y I house_zero_eq_zero_house_function_and_theta_polynomials j
    have h := house_zero_eq_zero_house_function_and_theta_polynomials j
    simp only [Pi.add_apply] at h
    rw [hsplit] at h
    exact (mul_eq_zero.1 h).resolve_left (hx _)
  have hquot : ∀ b y l, ((fun l => x l * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) l / x l =
      𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Pi.add_apply]
    rw [hsplit, mul_div_cancel_left₀ _ (hx l)]
  refine ⟨fun b i => ?_, fun evaluate_over_D => ?_, 1, one_ne_zero, by rw [log_house_of_one_is_zero]; exact hΛ, fun w => ?_, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [hypothesis_name] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [bounded_height_framework.V.eval_at_derivation, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', h_eval_pair⟩ := h_deformation fun i => evaluate_over_D i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := h_eval_pair i
    rw [hL, sum_elim_split_linear_form_height_main, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, sum_elim_split_linear_form_height_main, a_jl_decomposition, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, hI, h_max_valuation⟩ := exists_max_valuation_element_house_of_one_basic w (fun _ => FinitePlace.pos_iff) (𝒮.next_lead_determinant c t ϑ) _ hI₀
    refine ⟨I, differentiability_of_matrix_determinant I hI, fun b y house_zero_eq_zero_house_function_and_theta_polynomials l => ?_⟩
    have key := (((hdir b).2 I y hI (h_forall_b_y b y I house_zero_eq_zero_house_function_and_theta_polynomials) l).1 w h_max_valuation)
    rw [hquot]
    simpa using key
  · obtain ⟨I, hI, h_max_valuation⟩ := exists_max_valuation_element_house_of_one_basic w (fun _ => InfinitePlace.pos_iff) (𝒮.next_lead_determinant c t ϑ) _ hI₀
    refine ⟨I, differentiability_of_matrix_determinant I hI, fun b y house_zero_eq_zero_house_function_and_theta_polynomials l => ?_⟩
    rw [hquot]
    exact ((hdir b).2 I y hI (h_forall_b_y b y I house_zero_eq_zero_house_function_and_theta_polynomials) l).2 w h_max_valuation

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.number_field_height_bound
