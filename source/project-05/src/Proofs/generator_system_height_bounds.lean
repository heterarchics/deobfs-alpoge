import Proofs.cone_law_height_bound
import Proofs.liouville_height_bounds

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial valuation_height_bounds_4.derivation_height_main
  valuation_height_bounds_4.derivations_and_power_series_independence bounded_height_framework.V.algebraic_independence_bounding

namespace proper_integral_group_scheme.chart_data_matrix_quadratic_forms
variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {r : ℕ} (c : A.chart_data_matrix_quadratic_forms (r + 1))

def setup_satisfies_conditions (g : ℕ) (θ : K) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧ bounded_algebraic_dependence g (fun _ : Unit => θ) ∧
    ∃ (m n : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K), m + n + r ≤ g ∧ aeval_scaling_coefficients ρ ∧
      (∀ i, field_extension_data g θ (ρ i)) ∧ (∀ j l, ∃ q, bounded_height_number_field_structure g q ∧
        aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l) ∧ c.cone_law_condition Set.univ law ∧
      ∀ (f : MvPolynomial (Fin (r + 1)) K) (e : ℕ), f.IsHomogeneous e →
        ((∀ P y, c.unit_ratio_condition P y → aeval y f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ))

def subgroup_transfer_condition (a : ℕ) (H : Subgroup (A.pointed_stalk_hom (algebraMap K integral_log_derivative))) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra integral_log_derivative L) (o : Fin (r + 1)) (b : Fin (r + 1) → L)
    (T : Finset (Fin (r + 1))), b o = 1 ∧ AlgebraicIndependent integral_log_derivative (fun t : T => b t) ∧
    (∀ l, bounded_dependence_with_constant a (fun t : T => b t) (b l)) ∧ ∀ P y, c.unit_ratio_condition P y → (P ∈ H ↔
      ∀ (q : MvPolynomial (Fin (r + 1)) integral_log_derivative) (e : ℕ), q.IsHomogeneous e → aeval b q = 0 → aeval y q = 0)

end proper_integral_group_scheme.chart_data_matrix_quadratic_forms

def power_decomposition_property (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (θ : K) (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)), c.setup_satisfies_conditions g θ →
    ∀ (κ : Type) (σ : κ → MvPolynomial (Fin (r + 1)) K), aeval_scaling_coefficients σ → (∀ i, field_extension_data g θ (σ i)) →
    ∀ (F : intermediate_field_Q_abelian_variety_classification) [NumberField F], K ≤ F → ∀ (P : A.pointed_stalk_hom (algebraMap K integral_log_derivative)) (x : Fin (r + 1) → integral_log_derivative) (n : ℕ)
      (z : Fin (r + 1) → F), c.unit_ratio_condition P x → (∀ i, aeval x (σ i) = 0) → n ≠ 0 →
      c.unit_ratio_condition (P ^ n) (fun l => z l) → ∃ (H : Subgroup (A.pointed_stalk_hom (algebraMap K integral_log_derivative)))
        (Q : A.pointed_stalk_hom (algebraMap K integral_log_derivative)) (F' : intermediate_field_Q_abelian_variety_classification) (_ : NumberField F') (y : Fin (r + 1) → F'),
        c.subgroup_transfer_condition (α (g + finrank ℚ F)) H ∧ F ≤ F' ∧ c.unit_ratio_condition Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧
        (∀ b ∈ H, ∀ w, c.unit_ratio_condition (Q * b) w → ∀ i, aeval w (σ i) = 0) ∧
        finrank ℚ F' ≤ α (g + finrank ℚ F) ∧ logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def finite_place_inequality (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (θ : K) (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)), c.setup_satisfies_conditions g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, field_extension_data g θ (σ i)) → ∀ (F : intermediate_field_Q_abelian_variety_classification) [NumberField F] (h : K ≤ F) (P : A.pointed_stalk_hom (algebraMap K integral_log_derivative))
      (z : Fin (r + 1) → F), c.unit_ratio_condition P (fun l => z l) → (∃ i, eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i) ≠ 0) →
      ∀ V : Finset (FinitePlace F), normalized_sum_split_places e z (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) V ≤
        (1 / (g + 1) : ℝ) * logHeight z + α g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def homogeneous_polynomial_bound (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (θ : K) (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)), c.setup_satisfies_conditions g θ →
    ∀ (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → field_extension_data g θ s →
    (∃ P y, c.unit_ratio_condition P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.unit_ratio_condition P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.unit_ratio_condition P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), field_extension_data (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.unit_ratio_condition P y ∧ aeval y q ≠ 0) ∧ ∀ (F : intermediate_field_Q_abelian_variety_classification) [NumberField F] (h : K ≤ F)
      (P : A.pointed_stalk_hom (algebraMap K integral_log_derivative)) (z : Fin (r + 1) → F), c.unit_ratio_condition P (fun l => z l) →
      (∃ H : Subgroup (A.pointed_stalk_hom (algebraMap K integral_log_derivative)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.unit_ratio_condition (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ aux_h_list_length_sum z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def irreducible_set_polynomial_bound (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (θ : K) (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)), c.setup_satisfies_conditions g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, field_extension_data g θ (σ i)) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.unit_ratio_condition P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), field_extension_data (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.unit_ratio_condition P y ∧ aeval y q ≠ 0) ∧ ∀ (F : intermediate_field_Q_abelian_variety_classification) [NumberField F] (h : K ≤ F)
      (P : A.pointed_stalk_hom (algebraMap K integral_log_derivative)) (z : Fin (r + 1) → F), c.unit_ratio_condition P (fun l => z l) →
      (∃ H : Subgroup (A.pointed_stalk_hom (algebraMap K integral_log_derivative)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.unit_ratio_condition (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def existence_of_generator_bound_abelian_variety_computability_3 : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K), ∃ g θ, c.setup_satisfies_conditions g θ ∧ ∀ i, field_extension_data g θ (σ i)

end abelian_variety_computability
