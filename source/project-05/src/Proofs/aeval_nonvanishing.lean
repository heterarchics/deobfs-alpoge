module
public import Proofs.mv_polynomial_l1_norm_2
public import Proofs.algebraic_independence_bounding
public import Proofs.double_exponential_growth_bounds

@[expose] public section

namespace valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem aeval_nonvanishing_transfer {G : ℕ → ℕ} (h_bounded_3 : good_function_structure_probabilistic_independence_bounds G) (h_valuation_norm : size_bound_class.polynomial_restriction_existence G) (E : alg_indep_data_algebraic_independence_bounding)
    {ι κ : Type} (W : ι → E.K) (tau_comp_eq_comp : E.τ → ι) (hτ : W ∘ tau_comp_eq_comp = E.y) (a : κ → E.K) (m : ℕ)
    (hW : ∀ l, bounded_dependence_with_constant (algebraic_independence_bounding.iterated_triple_apply G m) E.y (W l))
    (ha : ∀ j, bounded_dependence_with_constant (algebraic_independence_bounding.iterated_triple_apply G m) E.y (a j))
    (A : MvPolynomial κ ℤ) (hA : bounded_height_number_field_structure (algebraic_independence_bounding.iterated_triple_apply G m) A) (h_poly_coeff_nonneg : aeval a A ≠ 0)
    {F : Type} [Field F] (x : ι → F) (b : κ → F) (hspec : structure_equivalence_under_substitution (Sum.elim W a) (Sum.elim x b))
    (exists_orthogonal_nilpotent_element : ¬ bounded_algebraic_dependence (G (algebraic_independence_bounding.scaled_triple_apply G m)) (x ∘ tau_comp_eq_comp)) : aeval b A ≠ 0 := by
  intro hb
  have hτ' : Sum.elim W a ∘ (Sum.inl ∘ tau_comp_eq_comp) = E.y := hτ
  have weighted_monomial_function : ∀ l, bounded_dependence_with_constant (algebraic_independence_bounding.iterated_triple_apply G m) E.y (Sum.elim W a l) := by
    rintro (l | j)
    exacts [hW l, ha j]
  have kernel_nonzero : aeval (Sum.elim W a) (rename Sum.inr A) ≠ 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, aeval_vanishes_3⟩ := h_valuation_norm E (algebraic_independence_bounding.iterated_triple_apply G m) (ι ⊕ κ) (Sum.elim W a) (Sum.inl ∘ tau_comp_eq_comp)
    (rename Sum.inr A) hτ' weighted_monomial_function (bounded_height_number_field_structure.rename Sum.inr hA) kernel_nonzero
  have house_zero_eq_zero_house_function_and_theta_polynomials : aeval (Sum.elim x b) (rename Sum.inr A) = 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  have hle : algebraic_independence_bounding.iterated_triple_apply G m ≤ algebraic_independence_bounding.scaled_triple_apply G m :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h_dim_bound_8 : G (algebraic_independence_bounding.iterated_triple_apply G m) ≤ G (algebraic_independence_bounding.scaled_triple_apply G m) := h_bounded_3.1 hle
  exact exists_orthogonal_nilpotent_element ⟨H, h_alg_indep_apply, h_second_component_16.mono h_dim_bound_8, aeval_vanishes_3 F (Sum.elim x b) hspec house_zero_eq_zero_house_function_and_theta_polynomials⟩

end valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
