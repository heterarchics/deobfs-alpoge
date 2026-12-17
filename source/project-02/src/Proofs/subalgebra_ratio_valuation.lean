module
public import Proofs.dual_basis_derivations
public import Proofs.valuation_ring_homomorphism_7

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.derivation_interpolation_setup.derivation_interpolation_data
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.chart_data_matrix_quadratic_forms.weak_weight_structure

private theorem aeval_maps_into_valuation_subring_valuation_preservation_and_aeval_scaling {K σ : Type} [Field K] (A : Subring K) (u : σ → K) (hu : ∀ i, u i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval u P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hu i)

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : derivation_interpolation_data r p γ K)
  {F : Type} [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {c : γ → F} {x : Fin (r + 1) → F}
  (hA : ∀ i, X.W i ∈ z.A) (coeff_is_algebraic : ∀ i, (X.W i)⁻¹ ∈ z.A) (complex_sign_to_zmod2 : ∀ i, z.val (X.W i) = Sum.elim c x i)
include hA coeff_is_algebraic complex_sign_to_zmod2

theorem val_of_X_at_index (l : Fin (r + 1)) : z.val (X.next_w l) = x l := complex_sign_to_zmod2 (.inr l)

theorem X_element_in_A (b l : Fin (r + 1)) : X.ratio_def b l ∈ z.A := by
  rw [ratio_def, div_eq_mul_inv]; exact mul_mem (hA _) (coeff_is_algebraic _)

theorem val_of_x (b l : Fin (r + 1)) : z.val (X.ratio_def b l) = generic_ratio x b l := by
  rw [ratio_def, div_eq_mul_inv, next_w, next_w, valuation_val_mul z (hA (.inr l)) (coeff_is_algebraic (.inr b)), complex_sign_to_zmod2 (.inr l), generic_ratio, div_eq_mul_inv]
  show _ = x l * (x b)⁻¹
  by_cases hb : X.next_w b = 0
  · have hxb : x b = 0 := by rw [← X.val_of_X_at_index z hA coeff_is_algebraic complex_sign_to_zmod2, hb, valuation_zero_at_zero_valuation_residue_field_approximation]
    rw [show X.W (.inr b) = 0 from hb, inv_zero, valuation_zero_at_zero_valuation_residue_field_approximation, hxb, inv_zero]
    rfl
  · rw [(val_inverse z (hA _) (coeff_is_algebraic _) hb).1, complex_sign_to_zmod2 (.inr b)]
    rfl

theorem in_A (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.var_inr b ε l ∈ z.A := by
  unfold var_inr; split_ifs
  · exact add_mem (one_mem _) (X.X_element_in_A z hA coeff_is_algebraic complex_sign_to_zmod2 b l)
  · exact X.X_element_in_A z hA coeff_is_algebraic complex_sign_to_zmod2 b l

theorem val_formula (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.var_inr b ε l) = X.generic_perturbed_ratio x b ε l := by
  unfold var_inr generic_perturbed_ratio; split_ifs
  · rw [val_add_height_bound_valuation_framework z (one_mem _) (X.X_element_in_A z hA coeff_is_algebraic complex_sign_to_zmod2 b l), ring_hom_preserves_one_discriminant_height_main, X.val_of_x z hA coeff_is_algebraic complex_sign_to_zmod2]
  · exact X.val_of_x z hA coeff_is_algebraic complex_sign_to_zmod2 b l

theorem in_A_2 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.masked_perturbed_ratio_flat_main_constructions b ε l ∈ z.A := by
  unfold masked_perturbed_ratio_flat_main_constructions; split_ifs
  · exact one_mem _
  · exact X.in_A z hA coeff_is_algebraic complex_sign_to_zmod2 b ε l

theorem val_of_X_construction_b_eq_target (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.masked_perturbed_ratio_flat_main_constructions b ε l) = X.valuation_val x b ε l := by
  unfold masked_perturbed_ratio_flat_main_constructions valuation_val; split_ifs
  · exact ring_hom_preserves_one_discriminant_height_main z
  · exact X.val_formula z hA coeff_is_algebraic complex_sign_to_zmod2 b ε l

theorem coeff_b_i_l_in_A (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : X.coeff b i l ∈ z.A := by
  refine aeval_maps_into_valuation_subring_valuation_preservation_and_aeval_scaling z.A _ (fun a => ?_) _
  rcases a with j | j
  · exact hA _
  · exact X.X_element_in_A z hA coeff_is_algebraic complex_sign_to_zmod2 b j

theorem val_of_coeff_b_i_l_eq_target (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) :
    z.val (X.coeff b i l) = X.generic_coeff_eval c x b i l := by
  have hm : ∀ a, Sum.elim (fun j => X.W (.inl j)) (X.ratio_def b) a ∈ z.A := fun a => by
    rcases a with j | j
    · exact hA _
    · exact X.X_element_in_A z hA coeff_is_algebraic complex_sign_to_zmod2 b j
  have he : (fun a => z.val (Sum.elim (fun j => X.W (.inl j)) (X.ratio_def b) a)) = Sum.elim c (generic_ratio x b) := by
    funext a
    rcases a with j | j
    · exact complex_sign_to_zmod2 (.inl j)
    · exact X.val_of_x z hA coeff_is_algebraic complex_sign_to_zmod2 b j
  rw [coeff, (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z _ hm _).2, generic_coeff_eval, he]

theorem val_of_X_eq_target (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    z.val (X.build_frame b ε φ a) = X.generic_perturbed_map c x b ε φ a := by
  rcases a with j | t
  · exact complex_sign_to_zmod2 (.inl j)
  · exact X.val_formula z hA coeff_is_algebraic complex_sign_to_zmod2 b ε (φ t)

theorem val_of_X_f_expansion_formula (hX : X.valid_induction_hypothesis g) {shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (homogeneous_poly_deriv_at_zero : X.dual_basis_prop shift_deriv)
    (left_kernel_of_one_minus_eps : ∀ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => shift_deriv a) (X.build_frame β.1 β.2.1 β.2.2) ∈ z.A)
    (b : Fin (r + 1)) (hb : x b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    z.val (X.f s) = ∑ φ : X.T → Fin (r + 1), (∏ t, X.generic_coeff_eval c x b (X.J s t) (φ t) * X.valuation_val x b ε (φ t)) *
      (∏ j : X.U, c j) * z.val (bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => shift_deriv a) (X.build_frame b ε φ)) := by
  have tail_in_ball : X.next_w b ≠ 0 := fun h => hb (by rw [← X.val_of_X_at_index z hA coeff_is_algebraic complex_sign_to_zmod2, h, valuation_zero_at_zero_valuation_residue_field_approximation])
  have hP : ∀ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.masked_perturbed_ratio_flat_main_constructions b ε (φ t)) ∈ z.A := fun φ =>
    prod_mem fun t _ => mul_mem (X.coeff_b_i_l_in_A z hA coeff_is_algebraic complex_sign_to_zmod2 _ _ _) (X.in_A_2 z hA coeff_is_algebraic complex_sign_to_zmod2 _ _ _)
  have hU : (∏ j : X.U, X.W (.inl j)) ∈ z.A := prod_mem fun j _ => hA _
  rw [X.function_f_expansion hX homogeneous_poly_deriv_at_zero b tail_in_ball ε s, val_sum_on_A z _ _ fun φ => mul_mem (mul_mem (hP φ) hU) (left_kernel_of_one_minus_eps (b, ε, φ))]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [valuation_val_mul z (mul_mem (hP φ) hU) (left_kernel_of_one_minus_eps (b, ε, φ)), valuation_val_mul z (hP φ) hU,
    val_preserves_finite_product z _ _ fun t => mul_mem (X.coeff_b_i_l_in_A z hA coeff_is_algebraic complex_sign_to_zmod2 _ _ _) (X.in_A_2 z hA coeff_is_algebraic complex_sign_to_zmod2 _ _ _),
    val_preserves_finite_product z _ _ fun j => hA _]
  congr 2
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [valuation_val_mul z (X.coeff_b_i_l_in_A z hA coeff_is_algebraic complex_sign_to_zmod2 _ _ _) (X.in_A_2 z hA coeff_is_algebraic complex_sign_to_zmod2 _ _ _),
      X.val_of_coeff_b_i_l_eq_target z hA coeff_is_algebraic complex_sign_to_zmod2, X.val_of_X_construction_b_eq_target z hA coeff_is_algebraic complex_sign_to_zmod2]
  · exact Finset.prod_congr rfl fun j _ => complex_sign_to_zmod2 _

end valuation_height_bounds_3.derivation_height_main.derivation_interpolation_setup.derivation_interpolation_data
