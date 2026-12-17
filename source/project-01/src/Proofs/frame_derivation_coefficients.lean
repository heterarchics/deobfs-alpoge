module
public import Proofs.derivation_frame_quotient
public import Proofs.trdeg_valuation_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.lift_preserves_bounded_module

open bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.graded_localization_algebra Matrix Complex

variable {g M : ℕ}

def frame_coefficient (f : Frame g M) (i t : extended_domain_as_option g) : complex_extension_type g :=
  prime_power_rational_value g * ((scaled_vandermonde_matrix f).updateRow i (Pi.single t 1)).det

def frame_derivation (f : Frame g M) (i : extended_domain_as_option g) (a₀ : derivation_rank_kernel_structure g M) :
    Derivation ℂ (complex_extension_type g) (complex_extension_type g) :=
  ∑ t, frame_coefficient f i t • derivation_from_frame a₀ t

theorem as_sum_of_coefficients (f : Frame g M) (i : extended_domain_as_option g) (v : extended_domain_as_option g → complex_extension_type g) :
    cofactor_expansion_gaussian_theta_transformations f i v = ∑ t, frame_coefficient f i t * v t := rfl

theorem derivation_eval_as_sum (f : Frame g M) (i : extended_domain_as_option g) (a₀ : derivation_rank_kernel_structure g M) (x : complex_extension_type g) :
    frame_derivation f i a₀ x = cofactor_expansion_gaussian_theta_transformations f i fun t => derivation_from_frame a₀ t x := by
  rw [show frame_derivation f i a₀ x = Derivation.coeFnAddMonoidHom (frame_derivation f i a₀) x from rfl, frame_derivation, map_sum,
    Finset.sum_apply]
  rfl

theorem derivation_on_embedding (f : Frame g M) (i : extended_domain_as_option g) (a₀ : derivation_rank_kernel_structure g M) (F : localized_ring_gaussian_theta_transformations g) :
    frame_derivation f i a₀ (alg_hom_to_extension g F) =
      alg_hom_to_extension g (residue_integral_transform (Function.update (fun s => theta_series_with_characteristic M (f s)) i F)) := by
  rw [derivation_eval_as_sum, ← cofactor_of_single_basis_element]
  simp only [derivation_action_on_element]

theorem derivation_on_module_element (f : Frame g M) (i : extended_domain_as_option g) (a₀ e : derivation_rank_kernel_structure g M) :
    frame_derivation f i a₀ (alg_hom_to_extension g (theta_series_with_characteristic M e)) = cofactor_expansion_gaussian_theta_transformations f i (eval_single_index_map_def M e) := by
  rw [derivation_eval_as_sum]
  simp only [derivation_action_on_element]
  rfl

theorem derivation_on_frame_column (f : Frame g M) (i j : extended_domain_as_option g) (a₀ : derivation_rank_kernel_structure g M) :
    frame_derivation f i a₀ (alg_hom_to_extension g (theta_series_with_characteristic M (f j))) =
      if i = j then alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M f) else 0 := by
  rw [derivation_on_embedding]
  split_ifs with hij
  · subst hij
    rw [Function.update_eq_self]
    rfl
  · rw [frame_update_vanishes f hij, map_zero]

theorem derivation_quotient_in_module_frame_derivation_cofactor_identities {c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : lifting_data_structure_gaussian_theta_transformations g M c B)
    (hW : ∀ f : Frame g M, alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M f) ∈ (algebraMap B (complex_extension_type g)).range)
    (f : Frame g M) (i : extended_domain_as_option g) (a₀ a : derivation_rank_kernel_structure g M) :
    frame_derivation f i a₀ (algebra_map_coefficient M a / algebra_map_coefficient M a₀) ∈ fin2_decompose B (algebra_map_coefficient M) a₀ := by
  have hw := zeta_lifted_ne_zero a₀
  have hmem : ∀ r, zeta_lifted 0 M r / zeta_lifted 0 M a₀ ∈ fin2_decompose B (algebra_map_coefficient M) a₀ :=
    fun r => div_x_b_mem_fractional_ideal (algebra_map_coefficient M) r a₀
  rw [derivation_eval_as_sum]
  simp only [derivation_on_quotient_instance]
  rw [show (fun t => ((zeta_lifted 0 M a₀ ^ 2)⁻¹ • ((period_factor g)⁻¹ • pair_product_function M a a₀) -
      (zeta_lifted 0 M a / zeta_lifted 0 M a₀ / zeta_lifted 0 M a₀ ^ 2) •
        ((period_factor g)⁻¹ • pair_product_function M a₀ a₀)) t) = _ from rfl, cofactor_subtractive_in_second_arg]
  refine sub_mem (scaled_cofactor_membership_in_ideal hW f i (fun r q => ?_) (T.pair_product_in_scaled_span hM h2 a a₀))
    (scaled_cofactor_membership_in_ideal hW f i (fun r q => ?_) (T.pair_product_in_scaled_span hM h2 a₀ a₀))
  · rw [show (zeta_lifted 0 M a₀ ^ 2)⁻¹ * zeta_lifted 0 M r * zeta_lifted 0 M q =
        zeta_lifted 0 M r / zeta_lifted 0 M a₀ * (zeta_lifted 0 M q / zeta_lifted 0 M a₀) by
      field_simp]
    exact mul_mem (hmem r) (hmem q)
  · rw [show zeta_lifted 0 M a / zeta_lifted 0 M a₀ / zeta_lifted 0 M a₀ ^ 2 * zeta_lifted 0 M r *
        zeta_lifted 0 M q = zeta_lifted 0 M a / zeta_lifted 0 M a₀ *
          (zeta_lifted 0 M r / zeta_lifted 0 M a₀) * (zeta_lifted 0 M q / zeta_lifted 0 M a₀) by
      field_simp]
    exact mul_mem (mul_mem (hmem a) (hmem r)) (hmem q)

theorem preserves_algebra_range {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    (hW : ∀ f : Frame g M, alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M f) ∈ (algebraMap B (complex_extension_type g)).range)
    (f : Frame g M) (i : extended_domain_as_option g) {v : extended_domain_as_option g → complex_extension_type g} (ratio_le_sum_cross : v ∈ span_of_eval_maps M B) :
    cofactor_expansion_gaussian_theta_transformations f i v ∈ (algebraMap B (complex_extension_type g)).range := by
  induction ratio_le_sum_cross using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    rw [cofactor_of_embedded_element]
    exact hW _
  | zero =>
    simp [cofactor_expansion_gaussian_theta_transformations]
  | add x y _ _ hx hy =>
    rw [cofactor_additive_in_second_arg]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (complex_extension_type g) b x, cofactor_smul_in_second_arg]
    exact mul_mem ⟨b, rfl⟩ hx

def embed_matrix_block (f : Frame g M) (i : extended_domain_as_option g) : Matrix (Fin g) (Fin g) (complex_extension_type g) :=
  Matrix.of fun j l => imaginary_period g * ∑ p : upper_triangle_indices g, frame_coefficient f i (some p) *
    ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0))

private theorem sum_indicator_picks_entry {X : Fin g → Fin g → complex_extension_type g} (a b : Fin g) :
    ∑ j, ∑ l, (if a = l ∧ b = j then (1 : complex_extension_type g) else 0) * X j l = X b a := by
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, eq_comm]

theorem adjacency_matrix_mul_vector_expansion (f : Frame g M) (i : extended_domain_as_option g) (X : Fin g → Fin g → complex_extension_type g) :
    ∑ j, ∑ l, embed_matrix_block f i j l * X j l =
      imaginary_period g * ∑ p : upper_triangle_indices g, frame_coefficient f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
  have h : ∀ j l, embed_matrix_block f i j l * X j l = imaginary_period g * ∑ p : upper_triangle_indices g, frame_coefficient f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) := by
    intro j l
    simp only [embed_matrix_block, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have key : ∀ p : upper_triangle_indices g, ∑ j, ∑ l, frame_coefficient f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) =
        frame_coefficient f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
    intro p
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_indicator_picks_entry, sum_indicator_picks_entry]
  simp only [h, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_congr rfl fun p _ => key p]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem bilinear_form_adjacency_expansion (f : Frame g M) (i : extended_domain_as_option g) (u w : Fin g → complex_extension_type g) :
    u ⬝ᵥ embed_matrix_block f i *ᵥ w =
      imaginary_period g * ∑ p : upper_triangle_indices g, frame_coefficient f i (some p) * (u p.1.2 * w p.1.1 + u p.1.1 * w p.1.2) := by
  rw [← adjacency_matrix_mul_vector_expansion f i (fun j l => u j * w l)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem evaluation_singleton_scaling (e : derivation_rank_kernel_structure g M) (j : Fin g) :
    evaluation_via_monomial_map M e j = period_factor g * sigma_of_multiset {j} M e :=
  map_mul _ _ _

theorem adjacency_bilinear_evaluation_identity (f : Frame g M) (i : extended_domain_as_option g) (e e' : derivation_rank_kernel_structure g M) :
    evaluation_via_monomial_map M e ⬝ᵥ embed_matrix_block f i *ᵥ evaluation_via_monomial_map M e' =
      cofactor_expansion_gaussian_theta_transformations f i (period_factor g • pair_sum_function M e e') := by
  rw [bilinear_form_adjacency_expansion, as_sum_of_coefficients, Fintype.sum_option, Finset.mul_sum]
  simp only [Pi.smul_apply, pair_sum_function, Option.elim_none, Option.elim_some, smul_zero, mul_zero, zero_add,
    smul_eq_mul, evaluation_singleton_scaling]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem derivation_quotient_rule_frame_derivation_cofactor_identities (D : Derivation ℂ (complex_extension_type g) (complex_extension_type g)) (u : complex_extension_type g)
    {w : complex_extension_type g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, derivation_quotient_rule_graded_localization_algebra D u hw]

theorem log_derivative_difference (c c₀ : derivation_rank_kernel_structure g M) (l : Fin g) :
    derivation_for_index l (algebra_map_coefficient M c / algebra_map_coefficient M c₀) /
        (algebra_map_coefficient M c / algebra_map_coefficient M c₀) =
      ratio_coefficient_instance c l - ratio_coefficient_instance c₀ l := by
  have h1 := algebra_map_coefficient_nonzero M c
  have h2 := algebra_map_coefficient_nonzero M c₀
  rw [derivation_quotient_rule_frame_derivation_cofactor_identities _ _ h2, ratio_coefficient_instance, ratio_coefficient_instance]
  field_simp

theorem frame_function_shift_identity (f : Frame g M) (i : extended_domain_as_option g) (c c₀ : derivation_rank_kernel_structure g M) (z : complex_extension_type g) :
    frame_derivation f i c z = frame_derivation f i c₀ z - ∑ j, ∑ l, embed_matrix_block f i j l *
      (derivation_for_index l (algebra_map_coefficient M c / algebra_map_coefficient M c₀) /
        (algebra_map_coefficient M c / algebra_map_coefficient M c₀) * derivation_for_index j z) := by
  rw [adjacency_matrix_mul_vector_expansion, derivation_eval_as_sum, derivation_eval_as_sum, as_sum_of_coefficients, as_sum_of_coefficients,
    Fintype.sum_option, Fintype.sum_option]
  simp only [derivation_from_frame, Option.elim_none, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
    Derivation.add_apply, smul_eq_mul, log_derivative_difference]
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.lift_preserves_bounded_module
