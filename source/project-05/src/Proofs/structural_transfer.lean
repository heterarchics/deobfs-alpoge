module
public import Proofs.differential_transcendence_construction
public import Proofs.valuation_height_bound_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.effective_nullstellensatz_projective

def number_field_setup.homogeneous_ideal_membership_property (S : number_field_setup) {ι : Type} (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ (f : MvPolynomial (Fin (S.r + 1)) S.k) (e : ℕ), f.IsHomogeneous e →
    ((∀ P : S.G.pointed_stalk_hom S.E, aeval P.1.rep f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ₁))

def derivation_vanishing_implication : Prop :=
  ∀ (S : number_field_setup), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.good_point_condition_good_points_derivations o ζ → ∀ (ι : Type) (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k),
    aeval_scaling_coefficients ρ₁ → S.homogeneous_ideal_membership_property ρ₁ → ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b,
      trivial_square_zero_spec ρ₁ x y → x b = 1 → y b = 0 → ∀ c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k,
      (∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0) →
        ∑ l, aeval x (c l) * y l = 0

variable (G : ℕ → ℕ)

def bounded_degree_divisibility_property : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ), IntermediateField.adjoin ℚ {θ} = ⊤ →
    bounded_algebraic_dependence g (fun _ : Unit => θ) → r ≤ g → ∃ N : ℕ, N ≠ 0 ∧ ∀ p : MvPolynomial (Fin (r + 1)) k,
      p.totalDegree ≤ g → polynomial_log_height p ≤ g → field_extension_data (G g) θ (C (N : k) * p)

def main_structural_existence_property : Prop :=
  ∀ (S : number_field_setup), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.good_point_condition_good_points_derivations o ζ → ∀ (g m n : ℕ) (θ : S.k)
    (ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k),
    IntermediateField.adjoin ℚ {θ} = ⊤ → bounded_algebraic_dependence g (fun _ : Unit => θ) → m + n + S.r ≤ g → aeval_scaling_coefficients ρ₁ →
    S.homogeneous_ideal_membership_property ρ₁ → (∀ i, field_extension_data g θ (ρ₁ i)) → (∀ j l, ∃ q, bounded_height_number_field_structure g q ∧
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = law j l) →
    (∀ (P Q : S.G.pointed_stalk_hom S.E) x y, P.compatibility_condition_extension_data_boundedness x → Q.compatibility_condition_extension_data_boundedness y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x y) (law j l)) →
    ∃ (ω₁ : gluing_data_structure_derivation_height_main ρ₁) (G₁ : ω₁.group_structure_data) (e : S.G.pointed_stalk_hom S.E ≃+ G₁.pointed_stalk_hom S.E), ω₁.derivation_vanishing_property_good_points_derivations ∧ ω₁.ring_like_structure_on_relation ∧
      (∀ b, ω₁.Λ b = ∅) ∧ bounded_complexity_condition_derivation_height_main (G g) θ ρ₁ ω₁ ∧ G₁.polynomial_evaluation_condition_derivation_height_main g θ ∧ ω₁.good_point_condition_good_points_derivations o ζ ∧
      ∀ P x, (e P).compatibility_condition_extension_data_boundedness x ↔ P.compatibility_condition_extension_data_boundedness x

def formal_derivative_evaluation : Prop := divisibility_closure_condition → basis_existence_statement_derivation_height_main → derivation_vanishing_implication
def coefficient_sum_bounds : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → bounded_degree_divisibility_property G'
def homogeneous_vanishing_height_bounds : Prop := basis_existence_statement_derivation_height_main → derivation_vanishing_implication → ∀ G G', level_relation 1 G G' → derivation_height_bounds G → bigraded_wronskian_height G →
  bounded_degree_divisibility_property G → main_structural_existence_property G'

end valuation_height_bounds_4.derivation_height_main
