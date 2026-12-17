module
public import Proofs.kahler_differential_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Module MvPolynomial MeasureTheory

def analyticity_of_theta_functions : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ c : derivation_rank_kernel_structure g M, Differentiable ℂ fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def jacobian_nonvanishing : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ (b : derivation_rank_kernel_structure g M) (z : Fin g → ℂ),
      theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 → ∃ I : Fin g → derivation_rank_kernel_structure g M,
        (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) z
                (Pi.single k 1)).det ≠ 0

def algebraic_specialization_property_gaussian_theta_transformations : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ →
          ∀ (b : derivation_rank_kernel_structure g M) (φ : section_map_from_spec_open hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (section_map_from_spec_open hM ρ b) a) = i a) →
            (∀ k : section_map_from_spec_open hM ρ b, IsAlgebraic L (k : intermediate_field_from_ratio hM ρ) →
              ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (((k : intermediate_field_from_ratio hM ρ)) : F) z = φ k) →
            ∃ z : Fin g → ℂ, theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 ∧ ∀ c,
              φ ⟨normalized_evaluation hM ρ c / normalized_evaluation hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b

def meromorphic_function_membership : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ →
          ∀ (b : derivation_rank_kernel_structure g M) (r : intermediate_field_from_ratio hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ H {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} ∧
              ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (((r : intermediate_field_from_ratio hM ρ)) : F) z = H z) → r ∈ section_map_from_spec_open hM ρ b

def exterior_power_kahler_determinant : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F), kernel_equals_evaluation_ideal L i τ M F ρ →
      ∀ (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (r : Fin g → intermediate_field_from_ratio hM ρ),
        ∃ J : intermediate_field_from_ratio hM ρ,
          exteriorPower.ιMulti _ g (fun j => KaehlerDifferential.D L _ (r j)) =
            J • m.canonical_kahler_generator L (intermediate_field_from_ratio hM ρ) ∧
          ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (((J : intermediate_field_from_ratio hM ρ)) : F) z * twisted_jacobian_determinant_eval hM m i τ (Equiv.refl _) (fun _ => 1) z =
            (Matrix.of fun j k : Fin g => fderiv ℂ (twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : intermediate_field_from_ratio hM ρ)) : F)) z (Pi.single k 1)).det

def constant_wronskian : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ᵐ z, twisted_jacobian_determinant_eval hM m i τ (Equiv.refl _) (fun _ => 1) z = c

def constant_times_jacobian_identity : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ (b : derivation_rank_kernel_structure g M) (I : Fin g → derivation_rank_kernel_structure g M),
            ∃ J ∈ section_map_from_spec_open hM ρ b, exterior_power_from_kahler_derivations hM ρ b I = J • m.canonical_kahler_generator L (intermediate_field_from_ratio hM ρ) ∧
              ∀ᵐ z, c * twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (((J : intermediate_field_from_ratio hM ρ)) : F) z = (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) z
                (Pi.single k 1)).det

def deduce_from_preliminaries : Prop :=
  analyticity_of_theta_functions → exterior_power_kahler_determinant → constant_wronskian → meromorphic_function_membership →
    constant_times_jacobian_identity

def partition_of_unity_gaussian_theta_transformations : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          ∀ b : derivation_rank_kernel_structure g M, ∃ (n : ℕ) (a J : Fin n → intermediate_field_from_ratio hM ρ)
            (I : Fin n → Fin g → derivation_rank_kernel_structure g M),
            (∀ k, a k ∈ section_map_from_spec_open hM ρ b ∧ J k ∈ section_map_from_spec_open hM ρ b ∧
              exterior_power_from_kahler_derivations hM ρ b (I k) = J k • m.canonical_kahler_generator L (intermediate_field_from_ratio hM ρ)) ∧
            ∑ k, a k * J k = 1

def deduce_from_preliminaries_2 : Prop :=
  analyticity_of_theta_functions → jacobian_nonvanishing → algebraic_specialization_property_gaussian_theta_transformations → constant_times_jacobian_identity → partition_of_unity_gaussian_theta_transformations

def partition_of_unity_implies_differential_form_expansion_gaussian_theta_transformations_2 : Prop := partition_of_unity_gaussian_theta_transformations → differential_form_expansion_in_adjoined_basis

theorem main_theorem_assembled_gaussian_theta_transformations (minimal_bound_result : analyticity_of_theta_functions) (theta_deriv_indep : jacobian_nonvanishing)
    (h_intro_34 : algebraic_specialization_property_gaussian_theta_transformations) (field_ext_intro : meromorphic_function_membership) (h_intro_var_44 : exterior_power_kahler_determinant)
    (h_density_property : constant_wronskian) (h_extra_57 : deduce_from_preliminaries) (gaussian_theta_chain : deduce_from_preliminaries_2)
    (theta_span_submodule_2 : partition_of_unity_implies_differential_form_expansion_gaussian_theta_transformations_2) : differential_form_expansion_in_adjoined_basis :=
  theta_span_submodule_2 (gaussian_theta_chain minimal_bound_result theta_deriv_indep h_intro_34 (h_extra_57 minimal_bound_result h_intro_var_44 h_density_property field_ext_intro))

def extended_ideal_properties : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ c : derivation_rank_kernel_structure g M, AnalyticOnNhd ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Set.univ

def zero_set_of_analytic_nonzero_fn_is_null : Prop :=
  ∀ (g : ℕ) (f : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ → (∃ z, f z ≠ 0) →
    volume {z | f z = 0} = 0

def aeval_nonzero_ae_for_nonideal_poly : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (Q : MvPolynomial (derivation_rank_kernel_structure g M) L),
      Q ∉ extended_vanishing_ideal L i τ M →
        ∀ᵐ z, MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Q ≠ 0

def ax_lindemann_weierstrass_imp_zero_set_and_aeval : Prop := extended_ideal_properties → zero_set_of_analytic_nonzero_fn_is_null → aeval_nonzero_ae_for_nonideal_poly

def ax_lindemann_weierstrass_imp_aeval_and_spanning : Prop := extended_ideal_properties → aeval_nonzero_ae_for_nonideal_poly → exterior_power_kahler_determinant

def polynomial_span_of_ideal_vanishing : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ p : derivation_rank_kernel_structure g M → ℂ, p ≠ 0 →
      (∀ P ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M, MvPolynomial.eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ →
      ∀ (n : ℕ) (r : Fin n → intermediate_field_from_ratio hM ρ) (c : Fin n → ℂ), c ≠ 0 →
        (∀ᵐ z, ∑ j, c j * twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : intermediate_field_from_ratio hM ρ)) : F) z = 0) →
          ∃ e : Fin n → intermediate_field_from_ratio hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
            ∑ j, e j * r j = 0

def main_chain_to_gaussian_theta_transformations : Prop :=
  nonvanishing_of_period_matrix_gaussian_theta_transformations_2 → extended_ideal_properties → aeval_nonzero_ae_for_nonideal_poly → polynomial_span_of_ideal_vanishing →
    algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_2 → algebraic_specialization_property_gaussian_theta_transformations

def local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ →
          ∀ (b : derivation_rank_kernel_structure g M) (φ : section_map_from_spec_open hM ρ b →+* ℂ) (z₀ : Fin g → ℂ),
            (∀ a : L, φ (algebraMap L (section_map_from_spec_open hM ρ b) a) = i a) →
            (∀ k : section_map_from_spec_open hM ρ b, IsAlgebraic L (k : intermediate_field_from_ratio hM ρ) →
              ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (((k : intermediate_field_from_ratio hM ρ)) : F) z = φ k) →
            theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨normalized_evaluation hM ρ c / normalized_evaluation hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ b) →
            ∀ r : intermediate_field_from_ratio hM ρ, (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)),
              IsOpen U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ H U ∧
                ∀ᵐ z ∂(volume.restrict U), twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (((r : intermediate_field_from_ratio hM ρ)) : F) z = H z) →
            ∃ s t : section_map_from_spec_open hM ρ b, φ t ≠ 0 ∧ r * t = s

def global_analytic_rep_implies_in_adjoin : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ →
          ∀ (b : derivation_rank_kernel_structure g M) (r : intermediate_field_from_ratio hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, AnalyticOnNhd ℂ H {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} ∧
              ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (((r : intermediate_field_from_ratio hM ρ)) : F) z = H z) → r ∈ section_map_from_spec_open hM ρ b

def chain_to_local_and_global_adjoin : Prop :=
  extended_ideal_properties → zero_set_of_analytic_nonzero_fn_is_null → aeval_nonzero_ae_for_nonideal_poly → algebraic_specialization_property_gaussian_theta_transformations →
    local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_2 → global_analytic_rep_implies_in_adjoin

def chain_to_gaussian_theta_transformations_2 : Prop :=
  extended_ideal_properties → aeval_nonzero_ae_for_nonideal_poly → exterior_power_kahler_determinant → constant_wronskian →
    global_analytic_rep_implies_in_adjoin → constant_times_jacobian_identity

def chain_to_gaussian_theta_transformations_3 : Prop :=
  extended_ideal_properties → aeval_nonzero_ae_for_nonideal_poly → jacobian_nonvanishing → algebraic_specialization_property_gaussian_theta_transformations → constant_times_jacobian_identity →
    partition_of_unity_gaussian_theta_transformations

theorem main_ax_lindemann_weierstrass_theorem (theta_nonvanishing : nonvanishing_of_period_matrix_gaussian_theta_transformations_2) (hAn : extended_ideal_properties) (h_zero_monomial : zero_set_of_analytic_nonzero_fn_is_null)
    (theta_deriv_indep : jacobian_nonvanishing) (poly_span_vanishing : polynomial_span_of_ideal_vanishing) (h_ae_linear : algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_2)
    (h_local_analytic_frac : local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_2) (h_density_property : constant_wronskian)
    (h_imp_zero_set : ax_lindemann_weierstrass_imp_zero_set_and_aeval) (h_aeval_spanning : ax_lindemann_weierstrass_imp_aeval_and_spanning) (h_main_chain_theta : main_chain_to_gaussian_theta_transformations)
    (h_chain_to_local_adjoin : chain_to_local_and_global_adjoin) (h_extra_57 : chain_to_gaussian_theta_transformations_2)
    (gaussian_theta_chain : chain_to_gaussian_theta_transformations_3) (theta_span_submodule_2 : partition_of_unity_implies_differential_form_expansion_gaussian_theta_transformations_2) : differential_form_expansion_in_adjoined_basis := by
  have h_aeval_nonzero := h_imp_zero_set hAn h_zero_monomial
  have h_intro_34 := h_main_chain_theta theta_nonvanishing hAn h_aeval_nonzero poly_span_vanishing h_ae_linear
  exact theta_span_submodule_2 (gaussian_theta_chain hAn h_aeval_nonzero theta_deriv_indep h_intro_34 (h_extra_57 hAn h_aeval_nonzero (h_aeval_spanning hAn h_aeval_nonzero) h_density_property (h_chain_to_local_adjoin hAn h_zero_monomial h_aeval_nonzero h_intro_34 h_local_analytic_frac)))

end bounded_height_framework_2.gaussian_theta_transformations
