module
public import Proofs.polynomial_division_properties
public import Proofs.trivial_bound_proposition

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations

theorem nat_pow_primrec2_gaussian_theta_transformations : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem bound_s_squared_is_primitive_recursive : Primrec bound_s_squared :=
  nat_pow_primrec2_gaussian_theta_transformations.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 2)

theorem bound_8cubed_is_primitive_recursive : Primrec bound_8cubed :=
  Primrec.nat_mul.comp (Primrec.const 8)
    (nat_pow_primrec2_gaussian_theta_transformations.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 3))

theorem bound_2s_fourth_is_primitive_recursive : Primrec bound_2s_fourth :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (nat_pow_primrec2_gaussian_theta_transformations.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 4))

theorem bound_k_times_shifted_is_primitive_recursive : Primrec₂ bound_k_times_shifted :=
  Primrec.nat_mul.comp Primrec.snd
    (Primrec.nat_add.comp (Primrec.nat_add.comp (bound_2s_fourth_is_primitive_recursive.comp Primrec.fst)
      Primrec.fst) (Primrec.const 1))

theorem bound_quadratic_k_is_primitive_recursive : Primrec₂ bound_quadratic_k :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp (bound_2s_fourth_is_primitive_recursive.comp Primrec.fst) Primrec.fst)
              (Primrec.const 1))
            bound_k_times_shifted_is_primitive_recursive)
          Primrec.snd)
        Primrec.snd))
    (Primrec.nat_mul.comp Primrec.snd Primrec.fst)

theorem computable2_of_computable_T {T : ℕ → ℕ} (hT : Computable T) :
    Computable₂ (bound_T_k T) :=
  Primrec.nat_add.to_comp.comp Computable.snd
    (Primrec.nat_mul.to_comp.comp (hT.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp bound_k_times_shifted_is_primitive_recursive.to_comp (Computable.const 1)))

theorem computable2_of_computable_T_C {T C : ℕ → ℕ} (hT : Computable T)
    (hC : Computable C) : Computable₂ (bound_TC_k T C) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.snd bound_quadratic_k_is_primitive_recursive.to_comp)
      Computable.fst)
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp bound_k_times_shifted_is_primitive_recursive.to_comp (Computable.const 1))
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.fst (hT.comp Computable.fst))
        (hC.comp Computable.fst)))

theorem effective_nullstellensatz_from_bound_hypotheses (h₁ : multivariate_division_by_delta_property)
    (h₂ : univariate_division_by_monic_property) (h₃ : algebraic_independence_criterion_gaussian_theta_transformations_2) (h₄ : combined_polynomial_properties_implication_gaussian_theta_transformations_2) :
    effective_nullstellensatz_gaussian_theta_transformations_4 bound_s_squared bound_8cubed :=
  h₄ h₁ h₂ h₃

theorem computable_nullstellensatz_from_polynomial_properties (h₁ : multivariate_division_by_delta_property)
    (h₂ : univariate_division_by_monic_property) (h₃ : algebraic_independence_criterion_gaussian_theta_transformations_2) (h₄ : combined_polynomial_properties_implication_gaussian_theta_transformations_2) :
    computable_nullstellensatz :=
  ⟨bound_s_squared, bound_8cubed, bound_s_squared_is_primitive_recursive.to_comp,
    bound_8cubed_is_primitive_recursive.to_comp, effective_nullstellensatz_from_bound_hypotheses h₁ h₂ h₃ h₄⟩

theorem trivial_bound_p_adic_elimination (h₁ : multivariate_division_by_delta_property)
    (h₂ : univariate_division_by_monic_property) (h₃ : algebraic_independence_criterion_gaussian_theta_transformations_2) (h₄ : combined_polynomial_properties_implication_gaussian_theta_transformations_2)
    (h₅ : trivial_bound_proposition) :
    effective_p_adic_elimination (bound_T_k bound_s_squared)
      (bound_TC_k bound_s_squared bound_8cubed) (fun _ _ => 0) :=
  h₅ _ _ (effective_nullstellensatz_from_bound_hypotheses h₁ h₂ h₃ h₄)

theorem computable_p_adic_elimination_from_hypotheses (h₁ : multivariate_division_by_delta_property)
    (h₂ : univariate_division_by_monic_property) (h₃ : algebraic_independence_criterion_gaussian_theta_transformations_2) (h₄ : combined_polynomial_properties_implication_gaussian_theta_transformations_2)
    (h₅ : trivial_bound_proposition) : computable_p_adic_elimination :=
  ⟨_, _, _, computable2_of_computable_T bound_s_squared_is_primitive_recursive.to_comp,
    computable2_of_computable_T_C bound_s_squared_is_primitive_recursive.to_comp
      bound_8cubed_is_primitive_recursive.to_comp,
    (Primrec₂.const 0).to_comp,
    trivial_bound_p_adic_elimination h₁ h₂ h₃ h₄ h₅⟩

end bounded_height_framework.gaussian_theta_transformations
