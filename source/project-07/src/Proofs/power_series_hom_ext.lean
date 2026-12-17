module
public import Proofs.integral_lift_descent_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

def power_series_ring_hom_existence : Prop := coefficientwise_derivations → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (y : K) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty))
  (z : valuation_data_diophantine_approximation_framework_2 P.L F), (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q → derivation_valuation_ring P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.witt_polynomial_data_index_type → AlgebraicClosure F, ∃ S : z.A →+* PowerSeries (AlgebraicClosure F),
      (∀ f m, PowerSeries.coeff m (S f) = MvPolynomial.aeval v (one_point_to_dual z (partial_derivative_coeff_test_matrix_bilinear_expansion P (f : P.L) m))) ∧
      ∀ f : z.A, ∃ h : ∀ a, derived_automorphism P a (f : P.L) ∈ z.A,
        PowerSeries.derivative (R := AlgebraicClosure F) (S f) = ∑ a, PowerSeries.C (v a) * S ⟨_, h a⟩

def power_series_hom_extension : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (y : K) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty))
  (z : valuation_data_diophantine_approximation_framework_2 P.L F) (v : 𝓑.witt_polynomial_data_index_type → AlgebraicClosure F) (S : z.A →+* PowerSeries (AlgebraicClosure F)),
  (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q → derivation_valuation_ring P z (Sum.elim q Empty.elim) →
  (∀ f m, PowerSeries.coeff m (S f) = MvPolynomial.aeval v (one_point_to_dual z (partial_derivative_coeff_test_matrix_bilinear_expansion P (f : P.L) m))) →
  (∀ f : z.A, ∃ h : ∀ a, derived_automorphism P a (f : P.L) ∈ z.A,
    PowerSeries.derivative (R := AlgebraicClosure F) (S f) = ∑ a, PowerSeries.C (v a) * S ⟨_, h a⟩) →
    ∃ (ψ : ∀ j, (q j).1 →+* PowerSeries (AlgebraicClosure F)) (u : 𝓑.witt_polynomial_data_index_type → PowerSeries (AlgebraicClosure F))
      (φ : ℕ → PowerSeries (AlgebraicClosure F)), (∀ j (h : 𝓑.t ∈ (q j).1), ψ j ⟨_, h⟩ = u j) ∧
      (∀ j f, PowerSeries.constantCoeff (ψ j f) = algebraMap F _ (valuation_apply_x (q j) f)) ∧
      (∀ j (f : (q j).1) (h : 𝓑.D (f : K) ∈ (q j).1), PowerSeries.derivative (R := AlgebraicClosure F) (ψ j f) =
        ψ j ⟨_, h⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j)) ∧
      (∀ b (h : ∀ j, 𝓑.s b ∈ (q j).1),
        ∑ j, ψ j ⟨_, h j⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j) = PowerSeries.C (v b)) ∧
      (∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, φ e * ∏ j, -u j = ∏ j, ((e : PowerSeries (AlgebraicClosure F)) - u j)) ∧
      ∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∀ D,
        MvPolynomial.aeval v (one_point_to_dual z (normalized_derivation_polynomial P e D)) = hankel_determinant (fun m => PowerSeries.coeff m (φ e)) D

def approximate_root_common_annihilator : Prop := ∀ (E : Type) [Field E] [CharZero E] (ι : Type) [Fintype ι]
  (u : ι → PowerSeries E) (D₀ L : ℕ) (p r : ℕ → E[X]),
  Function.Injective (fun j => PowerSeries.constantCoeff (u j)) →
  (∀ j, ∀ e ≤ Fintype.card ι, PowerSeries.constantCoeff (u j) ≠ e) →
  (∀ e ≤ Fintype.card ι, (r e).coeff 0 = 1 ∧ (p e).natDegree ≤ D₀ ∧ (r e).natDegree ≤ D₀ ∧
    PowerSeries.X ^ L ∣ (r e : PowerSeries E) * ∏ j, ((e : PowerSeries E) - u j) - (p e : PowerSeries E) * ∏ j, -u j) →
    ∃ σ : ι → PowerSeries E, ∀ j, PowerSeries.X ^ L ∣ σ j - u j ∧
      PowerSeries.constantCoeff (σ j) = PowerSeries.constantCoeff (u j) ∧
      ∃ W : E[X][X], W ≠ 0 ∧ bounded_bivariate_polynomial W ((Fintype.card ι + 1) * (D₀ + 1)) ∧
        W.eval₂ Polynomial.coeToPowerSeries.ringHom (σ j) = 0

def unique_power_series_hom_extension : Prop := ultrafilter_limit_field_axioms → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (O : upper_range_set F K) (E : Type) [Field E] [CharZero E] [Algebra F E] (ht : 𝓑.t ∈ O.1)
  (σ : PowerSeries E), (∀ f ∈ O.1, 𝓑.D f ∈ O.1) →
    PowerSeries.constantCoeff σ = algebraMap F E (valuation_apply_x O 𝓑.t) →
    ∃ ψ : O.1 →+* PowerSeries E, ψ ⟨_, ht⟩ = σ ∧
      (∀ f, PowerSeries.constantCoeff (ψ f) = algebraMap F E (valuation_apply_x O f)) ∧
      (∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) ∧
      (∀ (f : O.1) (h : 𝓑.D (f : K) ∈ O.1),
        PowerSeries.derivative (R := E) (ψ f) = ψ ⟨_, h⟩ * PowerSeries.derivative (R := E) σ) ∧
      (PowerSeries.derivative (R := E) σ ≠ 0 → Function.Injective ψ) ∧
      ∀ (ψ' : O.1 →+* PowerSeries E) (L : ℕ),
        (∀ f, PowerSeries.constantCoeff (ψ' f) = algebraMap F E (valuation_apply_x O f)) →
        (∀ (f : O.1) (h : 𝓑.D (f : K) ∈ O.1), PowerSeries.derivative (R := E) (ψ' f) =
          ψ' ⟨_, h⟩ * PowerSeries.derivative (R := E) (ψ' ⟨_, ht⟩)) →
        PowerSeries.X ^ L ∣ ψ' ⟨_, ht⟩ - σ → ∀ f, PowerSeries.X ^ L ∣ ψ' f - ψ f

def degree_bound_propagation_heights_valuations_kahler (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (O : upper_range_set F K) (E : Type) [Field E] [CharZero E] [Algebra F E]
  (ψ : O.1 →+* PowerSeries E) (g m : ℕ) (H : ℝ) (f : K) (ht : t ∈ O.1) (hf : f ∈ O.1),
  y ∈ O.1 → entropy_axioms_full P₀ t y → bounded_bivariate_polynomial P₀ g → homogeneous_eval_membership_relation F t y g H f →
  (∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) → Function.Injective ψ →
  (∃ W : E[X][X], W ≠ 0 ∧ bounded_bivariate_polynomial W m ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ ⟨_, ht⟩) = 0) →
    ∃ W : E[X][X], W ≠ 0 ∧ bounded_bivariate_polynomial W (G (g + m)) ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ ⟨_, hf⟩) = 0

def triple_iteration_degree_bound_heights_valuations_kahler_3 : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → power_series_annihilation_and_derivative_closure G → degree_bound_propagation_heights_valuations_kahler (G^[3])

def derivation_vanishing_heights_valuations_kahler : Prop := main_implication_framework.algebraic_element_valuation_transfer → ∀ (F K : Type) [Field F] [CharZero F] [Field K]
  [Algebra F K] (𝓑 : witt_polynomial_data F K) (E : Type) [Field E] [CharZero E] [IsAlgClosed E] [Algebra F E]
  (q : 𝓑.witt_polynomial_data_index_type → ValuationSubring K) (ψ : ∀ j, q j →+* PowerSeries E) (v : 𝓑.witt_polynomial_data_index_type → E)
  (ht : ∀ j, 𝓑.t ∈ q j) (hs : ∀ j b, 𝓑.s b ∈ q j) (hD : ∀ j, ∀ f ∈ q j, 𝓑.D f ∈ q j), 𝓑.basis_twist_valuation_condition →
  (∀ j c (h : algebraMap F K c ∈ q j), ψ j ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) →
  (∀ j (f : q j), PowerSeries.derivative (R := E) (ψ j f) =
    ψ j ⟨_, hD j f f.2⟩ * PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩)) →
  (∀ j, PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) ≠ 0 → Function.Injective (ψ j)) →
  (∀ j, ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ j ⟨_, ht j⟩) = 0) →
  (∀ b, ∑ j, ψ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) = PowerSeries.C (v b)) → v = 0

def main_theorem_conjunction_heights_valuations_kahler : Prop := power_series_ring_hom_existence → power_series_hom_extension → approximate_root_common_annihilator → unique_power_series_hom_extension →
  triple_iteration_degree_bound_heights_valuations_kahler_3 → derivation_vanishing_heights_valuations_kahler → lift_implies_property_d_heights_valuations_kahler_2

end valuation_height_bounds_4.heights_valuations_kahler
