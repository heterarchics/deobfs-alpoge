module
public import Proofs.canonical_derivation_sigma
public import Proofs.cofactor_field_derivations

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.graded_localization_algebra

section Lift

variable {M : ℕ}

variable {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]

def ratio_coefficient_instance (a₀ : derivation_rank_kernel_structure g M) (j : Fin g) : complex_extension_type g :=
  derivation_for_index j (algebra_map_coefficient M a₀) / algebra_map_coefficient M a₀

def derivation_from_frame (a₀ : derivation_rank_kernel_structure g M) (t : extended_domain_as_option g) : Derivation ℂ (complex_extension_type g) (complex_extension_type g) :=
  t.elim (canonical_derivation none) fun p => canonical_derivation (some p) - imaginary_period g •
    (ratio_coefficient_instance a₀ p.1.1 • derivation_for_index p.1.2 + ratio_coefficient_instance a₀ p.1.2 • derivation_for_index p.1.1)

theorem derivation_action_on_element (a₀ : derivation_rank_kernel_structure g M) (t : extended_domain_as_option g) (F : localized_ring_gaussian_theta_transformations g) :
    derivation_from_frame a₀ t (alg_hom_to_extension g F) =
      alg_hom_to_extension g (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) F) := by
  cases t with
  | none => exact derivation_of_operator_formula none F
  | some p =>
    simp only [derivation_from_frame, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply, Derivation.add_apply,
      operator_component_vanishes, smul_zero, add_zero, sub_zero, derivation_of_operator_formula]

private theorem derivation_quotient_rule_frame_derivation_cofactor_identities (D : Derivation ℂ (complex_extension_type g) (complex_extension_type g)) (u : complex_extension_type g)
    {w : complex_extension_type g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, derivation_quotient_rule_graded_localization_algebra D u hw]

theorem derivation_on_quotient_instance (a₀ a : derivation_rank_kernel_structure g M) (t : extended_domain_as_option g) :
    derivation_from_frame a₀ t (algebra_map_coefficient M a / algebra_map_coefficient M a₀) =
      ((zeta_lifted 0 M a₀ ^ 2)⁻¹ • ((period_factor g)⁻¹ • pair_product_function M a a₀) -
        (zeta_lifted 0 M a / zeta_lifted 0 M a₀ / zeta_lifted 0 M a₀ ^ 2) •
          ((period_factor g)⁻¹ • pair_product_function M a₀ a₀)) t := by
  have hw := zeta_lifted_ne_zero a₀
  have hκ := period_factor_ne_zero (g := g)
  simp only [zeta_identity, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [derivation_from_frame, pair_product_function, Option.elim_none]
    rw [derivation_quotient_rule_frame_derivation_cofactor_identities _ _ hw, theta_none_zero, theta_none_zero]
    field_simp
    ring
  | some p =>
    have h1 : ∀ j (e : derivation_rank_kernel_structure g M), derivation_for_index j (zeta_lifted 0 M e) = zeta_lifted {j} M e :=
      fun j e => zeta_cons_recursion j 0 e
    have h2 : ∀ e : derivation_rank_kernel_structure g M, canonical_derivation (some p) (zeta_lifted 0 M e) =
        imaginary_period g * zeta_lifted {p.1.1, p.1.2} M e := fun e => theta_some_formula p 0 e
    simp only [derivation_from_frame, pair_product_function, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
      Derivation.add_apply, smul_eq_mul, ratio_coefficient_instance, zeta_identity]
    rw [derivation_quotient_rule_frame_derivation_cofactor_identities _ _ hw, derivation_quotient_rule_frame_derivation_cofactor_identities _ _ hw, derivation_quotient_rule_frame_derivation_cofactor_identities _ _ hw, h1, h1, h1, h1, h2, h2, bracket_expression_bilinear,
      bracket_expression_bilinear]
    field_simp
    ring

def prime_power_rational_value (g : ℕ) : complex_extension_type g :=
  alg_hom_to_extension g (((2 * Real.pi * I) ^ Fintype.card (upper_triangle_indices g))⁻¹ • scalar_at_none g ^ (2 * g + 3))

def scaled_vandermonde_matrix (f : Frame g M) : Matrix (extended_domain_as_option g) (extended_domain_as_option g) (complex_extension_type g) :=
  Matrix.of fun s t => eval_single_index_map_def M (f s) t

def cofactor_expansion_gaussian_theta_transformations (f : Frame g M) (i : extended_domain_as_option g) (v : extended_domain_as_option g → complex_extension_type g) : complex_extension_type g :=
  ∑ t, prime_power_rational_value g * ((scaled_vandermonde_matrix f).updateRow i (Pi.single t 1)).det * v t

theorem cofactor_expansion_via_determinant (f : Frame g M) (i : extended_domain_as_option g) (v : extended_domain_as_option g → complex_extension_type g) :
    cofactor_expansion_gaussian_theta_transformations f i v = prime_power_rational_value g * ((scaled_vandermonde_matrix f).updateRow i v).det := by
  have h : v = ∑ t, v t • (Pi.single t 1 : extended_domain_as_option g → complex_extension_type g) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, ← Matrix.cramer_transpose_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
    cofactor_expansion_gaussian_theta_transformations, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem cofactor_additive_in_second_arg (f : Frame g M) (i : extended_domain_as_option g) (v w : extended_domain_as_option g → complex_extension_type g) :
    cofactor_expansion_gaussian_theta_transformations f i (v + w) = cofactor_expansion_gaussian_theta_transformations f i v + cofactor_expansion_gaussian_theta_transformations f i w := by
  simp only [cofactor_expansion_gaussian_theta_transformations, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cofactor_subtractive_in_second_arg (f : Frame g M) (i : extended_domain_as_option g) (v w : extended_domain_as_option g → complex_extension_type g) :
    cofactor_expansion_gaussian_theta_transformations f i (v - w) = cofactor_expansion_gaussian_theta_transformations f i v - cofactor_expansion_gaussian_theta_transformations f i w := by
  simp only [cofactor_expansion_gaussian_theta_transformations, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem cofactor_smul_in_second_arg (f : Frame g M) (i : extended_domain_as_option g) (u : complex_extension_type g) (v : extended_domain_as_option g → complex_extension_type g) :
    cofactor_expansion_gaussian_theta_transformations f i (u • v) = u * cofactor_expansion_gaussian_theta_transformations f i v := by
  simp only [cofactor_expansion_gaussian_theta_transformations, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem cofactor_of_single_basis_element (f : Frame g M) (i : extended_domain_as_option g) (F : localized_ring_gaussian_theta_transformations g) :
    cofactor_expansion_gaussian_theta_transformations f i (fun t => alg_hom_to_extension g (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) F)) =
      alg_hom_to_extension g (residue_integral_transform (Function.update (fun s => theta_series_with_characteristic M (f s)) i F)) := by
  have hA : (Matrix.of fun s t : extended_domain_as_option g => smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1)
      (Function.update (fun s => theta_series_with_characteristic M (f s)) i F s)) =
      (Matrix.of fun s t : extended_domain_as_option g => smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (theta_series_with_characteristic M (f s))).updateRow
        i fun t => smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) F := by
    ext s t
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [cofactor_expansion_via_determinant, residue_integral_transform, smooth_function_subalgebra_ring_localization_derivation.det_ratio_def, hA, ← smul_mul_assoc, map_mul, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Matrix.map_updateRow]
  rfl

theorem cofactor_of_embedded_element (f : Frame g M) (i : extended_domain_as_option g) (e : derivation_rank_kernel_structure g M) :
    cofactor_expansion_gaussian_theta_transformations f i (eval_single_index_map_def M e) = alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M (Function.update f i e)) := by
  have h : Function.update (fun s => theta_series_with_characteristic M (f s)) i (theta_series_with_characteristic M e) =
      fun s => theta_series_with_characteristic M (Function.update f i e s) := by
    funext s
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [frame_polynomial_gaussian_theta_transformations, ← h, ← cofactor_of_single_basis_element]
  rfl

theorem cofactor_membership_in_ideal (hW : ∀ f : Frame g M, alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M f) ∈
      (algebraMap B (complex_extension_type g)).range) (f : Frame g M) (i : extended_domain_as_option g) {a₀ : derivation_rank_kernel_structure g M}
    {v : extended_domain_as_option g → complex_extension_type g} (ratio_le_sum_cross : v ∈ span_of_eval_maps M B) :
    cofactor_expansion_gaussian_theta_transformations f i v ∈ fin2_decompose B (algebra_map_coefficient M) a₀ := by
  induction ratio_le_sum_cross using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hW (Function.update f i e)
    rw [cofactor_of_embedded_element, ← hb]
    exact Subalgebra.algebraMap_mem _ b
  | zero =>
    simp [cofactor_expansion_gaussian_theta_transformations]
  | add x y _ _ hx hy =>
    rw [cofactor_additive_in_second_arg]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (complex_extension_type g) b x, cofactor_smul_in_second_arg]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

theorem scaled_cofactor_membership_in_ideal (hW : ∀ f : Frame g M, alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M f) ∈
      (algebraMap B (complex_extension_type g)).range) (f : Frame g M) (i : extended_domain_as_option g) {a₀ : derivation_rank_kernel_structure g M}
    {u : complex_extension_type g} (hu : ∀ a b, u * zeta_lifted 0 M a * zeta_lifted 0 M b ∈ fin2_decompose B (algebra_map_coefficient M) a₀)
    {v : extended_domain_as_option g → complex_extension_type g} (ratio_le_sum_cross : v ∈ scaled_span_module M B) :
    cofactor_expansion_gaussian_theta_transformations f i (u • v) ∈ fin2_decompose B (algebra_map_coefficient M) a₀ := by
  induction ratio_le_sum_cross using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, w, hw, rfl⟩ := hx
    rw [smul_smul, cofactor_smul_in_second_arg, ← mul_assoc]
    exact mul_mem (hu a b) (cofactor_membership_in_ideal hW f i hw)
  | zero =>
    simp [cofactor_expansion_gaussian_theta_transformations]
  | add x y _ _ hx hy =>
    rw [smul_add, cofactor_additive_in_second_arg]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [smul_comm, ← algebraMap_smul (complex_extension_type g) b, cofactor_smul_in_second_arg]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

end Lift

theorem lifting_data_structure_gaussian_theta_transformations.existence_of_special_derivation_gaussian_theta_transformations {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : lifting_data_structure_gaussian_theta_transformations g M c B)
    (hW : ∀ f : Frame g M, alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M f) ∈ (algebraMap B (complex_extension_type g)).range)
    (f : Frame g M) (i : extended_domain_as_option g) (a₀ : derivation_rank_kernel_structure g M) :
    ∃ E : Derivation ℂ (complex_extension_type g) (complex_extension_type g),
      (∀ F : localized_ring_gaussian_theta_transformations g, E (alg_hom_to_extension g F) =
        alg_hom_to_extension g (residue_integral_transform (Function.update (fun s => theta_series_with_characteristic M (f s)) i F))) ∧
      ∀ a, E (algebra_map_coefficient M a / algebra_map_coefficient M a₀) ∈ fin2_decompose B (algebra_map_coefficient M) a₀ := by
  let E : Derivation ℂ (complex_extension_type g) (complex_extension_type g) :=
    ∑ t, (prime_power_rational_value g * ((scaled_vandermonde_matrix f).updateRow i (Pi.single t 1)).det) • derivation_from_frame a₀ t
  have hE : ∀ x, E x = cofactor_expansion_gaussian_theta_transformations f i fun t => derivation_from_frame a₀ t x := by
    intro x
    rw [show E x = Derivation.coeFnAddMonoidHom E x from rfl, map_sum, Finset.sum_apply]
    rfl
  refine ⟨E, fun F => ?_, fun a => ?_⟩
  · rw [hE, ← cofactor_of_single_basis_element]
    simp only [derivation_action_on_element]
  · have hw := zeta_lifted_ne_zero a₀
    have hmem : ∀ r, zeta_lifted 0 M r / zeta_lifted 0 M a₀ ∈ fin2_decompose B (algebra_map_coefficient M) a₀ :=
      fun r => div_x_b_mem_fractional_ideal (algebra_map_coefficient M) r a₀
    rw [hE]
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

end bounded_height_framework_2.gaussian_theta_transformations
