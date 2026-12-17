module
public import Proofs.good_points_derivations
public import Proofs.ramification_galois_descent

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial derivations_and_power_series_independence bounded_height_framework.V

structure gluing_data_structure_derivation_height_main.good_basis_structure_derivation_height_main {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : gluing_data_structure_derivation_height_main ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) where
  rename_to_expanded_vars_extension_existence_and_growth_bounds : ω.base_point_condition o ξ
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation k K K)
  e : Fin n → Fin ω.g → k
  independent : LinearIndependent k e
  coloring_product_expansion : ∀ i a, ω.gen_element_of_index_schanuel_main_existence a o ξ (D i) = algebraMap k K (e i a)
  regular : ∀ b, ω.Λ b = ∅ → ∀ i l, D i (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def gluing_data_structure_derivation_height_main.choice_admissibility {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ)
    {K : Type} [Field K] [Algebra k K] (ξ : Fin (r + 1) → K)
    (Q : ∀ (F : Type) [Field F] [NumberField F], bounded_height_framework.V.pointed_stalk_hom K F → ℝ → Prop) : Prop :=
  ∃ A : ℝ, ∀ ε > (0 : ℝ), ∃ 𝒢 : Finset K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ z : bounded_height_framework.V.pointed_stalk_hom K F, (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q F z t →
      t ≤ ε * logHeight (fun l => z.val (ξ l)) + A * ω.restricted_log_height_good_points_derivations (fun l => z.val (ξ l)) +
        C * (1 + Real.log |(discr F : ℝ)|)

def basis_existence_statement_derivation_height_main : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (_ : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations → ω.ring_like_structure_on_relation →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.good_point_condition_good_points_derivations o ξ →
      Nonempty (ω.good_basis_structure_derivation_height_main o ξ)

def derivation_extension_and_dependence : Prop := divisibility_closure_condition → polynomial_map_valuation → basis_existence_statement_derivation_height_main

def linear_error_bound : Prop := height_upper_bound_property_diophantine_approximation_framework_2 Set.univ fun C L => C * (1 + L)

def derivation_ratio_height_bound_derivation_height_main : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
    ∀ (ω : gluing_data_structure_derivation_height_main ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.good_basis_structure_derivation_height_main o ξ), ∀ (B : Type) [Finite B] (u : B → K) (i : B → Fin Φ.n), (∀ β, Φ.D (i β) (u β) ≠ 0) →
    ω.choice_admissibility ξ fun F _ _ z t => ∃ a b, t = height_sum_diophantine_approximation_framework_2_2 (fun β : Option B => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β))
      (fun β (_ : Unit) => β.elim 1 fun β => z.val (u β)) a b

def height_and_valuation_bounds : Prop := linear_error_bound → derivation_ratio_height_bound_derivation_height_main

def homogeneous_polynomial_height_bound_derivation_height_main : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
    ∀ (ω : gluing_data_structure_derivation_height_main ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.good_basis_structure_derivation_height_main o ξ), ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → ω.derivation_valuation_condition_good_points_derivations o ξ σ → ∃ N : ℕ, ω.choice_admissibility ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      t = ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) +
        ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
          N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def telescoping_and_valuation_sums : Prop := derivation_ratio_height_bound_derivation_height_main → homogeneous_polynomial_height_bound_derivation_height_main

def transcendence_defect_height_bound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
    ∀ (ω : gluing_data_structure_derivation_height_main ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.good_basis_structure_derivation_height_main o ξ), ω.derivation_vanishing_property_good_points_derivations → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ (ι' : Type) [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k),
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), def_specialization k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ω.choice_admissibility ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

def height_function_valuation_bounds : Prop := derivation_ratio_height_bound_derivation_height_main → transcendence_defect_height_bound

def radical_ideal_height_bound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
    ∀ (ω : gluing_data_structure_derivation_height_main ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.good_basis_structure_derivation_height_main o ξ), ω.derivation_vanishing_property_good_points_derivations → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ s : MvPolynomial (Fin (r + 1)) k,
    aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ω.choice_admissibility ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def polynomial_derivations_and_radical_ideals : Prop := derivation_ratio_height_bound_derivation_height_main → transcendence_defect_height_bound → radical_ideal_height_bound

def finite_place_norm_bounds_2 : Prop := basis_existence_statement_derivation_height_main → homogeneous_polynomial_height_bound_derivation_height_main → radical_ideal_height_bound → uniform_height_bound_existence_derivation_height_main → height_bound_single_polynomial

def valuations_heights : Prop := basis_existence_statement_derivation_height_main → homogeneous_polynomial_height_bound_derivation_height_main → transcendence_defect_height_bound → uniform_height_bound_existence_derivation_height_main → height_bound_multiple_polynomials

def derivation_ideal_preservation : Prop := basis_existence_statement_derivation_height_main → derivation_condition_holds

end valuation_height_bounds_4.derivation_height_main
