import Proofs.theta_series_local_chart

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open MvPolynomial Filter matrix_quadratic_form_bounds.F
open theta_series_lie_algebra (rank_in_subset pair_action_identity algebraic_dependence_over_subfield_theta_series_lie_algebra)

structure diophantine_approximation_structure_automorphic_transfer_framework : Type 1 where
  A : Type
  κ : Type
  [fin : Fintype κ]
  X : Set A
  θ : A → κ → ℂ
  𝒯 : Finset (Finset κ)
  is_toric_image_set : Set A → Prop
  sp : A → Set A
  bound_predicate : Set A → ℕ → Prop
  ζ : ℂ
  Id : ℕ → A → Prop
  model : presentation_data_descent_data_frobenius_lifting X θ 𝒯
  spec : Spec X θ is_toric_image_set sp bound_predicate ζ
  alg : IsAlgebraic ℚ ζ
  orbit : orbit_height_growth X θ sp bound_predicate
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    bounded_field_degree K d (θ p) → ¬ level_relation X θ sp V p → bound_predicate (sp p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : A), (∀ a ∈ K, σ a = a) ∧ filtered_module_data X θ σ p p' ∧ Id c p'
attribute [instance] diophantine_approximation_structure_automorphic_transfer_framework.fin
namespace diophantine_approximation_structure_automorphic_transfer_framework
variable (S S' : diophantine_approximation_structure_automorphic_transfer_framework)
abbrev good_dim (W : Set S.A) : ℕ := dim S.X (theta_specialization S.θ) W
def sd (p : S.A) : ℕ := S.good_dim (S.sp p)
def height_of_evaluation (p : S.A) : ℕ := rank_in_subset algebraic_closure_Q_in_C (S.θ p)
def structure_good_function (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) (q : S.A) : Prop :=
  q ∈ S.X ∧ ∀ f ∈ homogeneous_poly_eval_set_irreducible_component_dimension_3 S.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
structure projection_pair_data where
  R : S.A → S'.A → Prop
  lam : ℕ
  mem : ∀ p p', R p p' → p ∈ S.X ∧ p' ∈ S'.X ∧ algebraic_dependence_over_subfield_theta_series_lie_algebra algebraic_closure_Q_in_C (S.θ p) (S'.θ p') ∧ S.sd p ≤ S'.sd p' + lam ∧
    S'.sd p' + rank_in_subset (pair_action_identity algebraic_closure_Q_in_C (S'.θ p')) (S.θ p) ≤ S.sd p
  cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, theta_series_lie_algebra.Over algebraic_closure_Q_in_C f) ∧ ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')
def Core : Prop := ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) q, (∀ m, p m ∈ S.X) → S.structure_good_function algebraic_closure_Q_in_C 𝒰 p q →
  ∀ᶠ m in (𝒰 : Filter ℕ), S.sd q + S.height_of_evaluation (p m) ≤ S.sd (p m) + S.height_of_evaluation q
end diophantine_approximation_structure_automorphic_transfer_framework
variable {ι : Type} (S : ι → diophantine_approximation_structure_automorphic_transfer_framework) (a : ι)
def separation_implies_finiteness : Prop := ∀ V, ring_like_structure_on_relation (S a).X (homogeneous_poly_eval_set_irreducible_component_dimension_3 (S a).θ algebraic_closure_Q_in_C) V → is_irreducible_component_irreducible_component_dimension_3 (S a).X (theta_specialization (S a).θ) V →
  ∃ (n : ℕ) (b : Fin n → ι) (R : ∀ i, (S a).projection_pair_data (S (b i))), ∀ p ∈ V, 0 < (S a).height_of_evaluation p → ∃ i p' W,
    is_irreducible_component_irreducible_component_dimension_3 (S a).X (theta_specialization (S a).θ) W ∧ p ∈ W ∧ W ⊆ V ∧ (∀ w ∈ W, (R i).R w p') ∧ (S (b i)).height_of_evaluation p' = 0 ∧ 0 < (S a).good_dim W ∧
      (S (b i)).sd p' + (R i).lam + (S a).height_of_evaluation p ≤ (S a).sd p + (S a).good_dim W
def height_bounds_and_theta_series_approximation : Prop := ∃ (J : Type) (b : J → ι) (R : ∀ j, (S a).projection_pair_data (S (b j))) (G : ∀ j, (S a).A → (S (b j)).A → Prop)
  (n : J → ℕ) (N : ℕ), (∃ j, ∀ p ∈ (S a).X, ∃ p', G j p p') ∧ ∀ j, n j ≤ N ∧
    (∀ p p', G j p p' → (R j).R p p' ∧ (S (b j)).sd p' + (R j).lam ≤ (S a).sd p) ∧
    (∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p p' p₁ p₁', G j p p' → filtered_module_data (S a).X (S a).θ σ p p₁ →
      filtered_module_data (S (b j)).X (S (b j)).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c, ∃ F : Finset J, ∀ p p', G j p p' → (S (b j)).Id c p' → ∃ j' ∈ F, n j < n j' ∧ ∃ p'', G j' p p''
def matrix_entry_bounded_approximation : Prop := ∀ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ → IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → ∃ (b : ι) (e : ℕ → (S a).A → (S b).A),
    (∀ p ∈ (S a).X, (∀ k, e k p ∈ (S b).X ∧ (S b).height_of_evaluation (e k p) = rank_in_subset K ((S a).θ p) + n ∧ (S b).sd (e k p) ≤ (S a).sd p + n) ∧
      ∃ k, (S b).sd (e k p) = (S a).sd p + n) ∧
    ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A), (∀ m, p m ∈ (S a).X) →
      ∃ q, (S a).structure_good_function K 𝒰 p q ∧ ∀ k, (S b).structure_good_function algebraic_closure_Q_in_C 𝒰 (fun m => e k (p m)) (e k q)
def reduction_and_galois_descent : Prop := ∀ (ι : Type) (S : ι → diophantine_approximation_structure_automorphic_transfer_framework), (∀ a, separation_implies_finiteness S a ∧ height_bounds_and_theta_series_approximation S a) → ∀ a, (S a).Core
def main_transfer : Prop := ∀ (ι : Type) (S : ι → diophantine_approximation_structure_automorphic_transfer_framework) a, (∀ a, (S a).Core) → matrix_entry_bounded_approximation S a → finite_witness_set (S a).X (theta_specialization (S a).θ) (S a).is_toric_image_set
end automorphic_transfer_framework
