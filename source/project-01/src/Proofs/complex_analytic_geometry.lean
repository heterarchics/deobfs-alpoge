import Proofs.measure_filter_approximation
import Proofs.ideal_rank_axioms
import Proofs.canonical_measure_varieties

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.V
open MvPolynomial Filter Topology Classical special_subvariety_dynamical_conjectures analytic_box_measure_dynamics.A Metric
open Function (Injective)
open Module (finrank)

def isometry_structure {ι : Type} (T : Set (ι → ℂ)) : Set (ι → ℂ) := {x | ∀ P : place_type_measure_minkowski_constructions ι, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def coordinate_independence {ι : Type} {n : ℕ} (Z : Set (ι → ℂ)) (c : Fin n → ι) : Prop := ∀ A : place_type_measure_minkowski_constructions (Fin n), (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0
def dimension_properties : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ n (c : Fin n → ι), coordinate_independence Z c → n ≤ dim Z) ∧ (Z.Nonempty → ∃ c : Fin (dim Z) → ι, coordinate_independence Z c) ∧
  (∀ Z', Z' ⊆ isometry_structure Z → dim Z' ≤ dim Z) ∧ (∀ p : Ideal (place_type_measure_minkowski_constructions ι), p.IsPrime → (∀ P, P ∈ p ↔ ∀ x ∈ Z, eval x P = 0) → tree_node_tree_pullback_submodule p (dim Z)) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), (∀ P : place_type_measure_minkowski_constructions ι, aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0) → reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (Set.range y) = dim Z
def projective_dimension_formula : Prop := ∀ (ι Ω : Type) [Fintype ι] [Field Ω] [Algebra ℂ Ω] (Z : Set (ι → ℂ)) (y : ι → Ω), y ≠ 0 → (∀ x ∈ Z, ∀ c : ℂ, c ≠ 0 → c • x ∈ Z) →
  (∀ e (P : place_type_measure_minkowski_constructions ι), P.IsHomogeneous e → (aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0)) → reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (reduction_valuation_roth.ratio_in_field y) + 1 = dim Z
def alg_closed_field_property (P : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], Prop) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], P E
def holomorphic_analysis_properties : Prop := alg_closed_field_property fun E _ _ _ => (alg_closed_field_property fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → AnalyticOnNhd ℂ f Set.univ) ∧ ∀ f : E → ℂ, Differentiable ℂ f →
  (f ≠ 0 → Dense {x | f x ≠ 0}) ∧ ∀ (M : AddSubgroup E) x, (∀ v ∈ M, ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ • v ∈ M) → (∀ v ∈ M, f (x + v) = 0) →
    ∀ v ∈ Submodule.span ℂ (M : Set E), f (x + v) = 0
def rank_in_subset {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (p : E) : ℕ :=
  finrank ℂ (LinearMap.range (fderiv ℂ f p).toLinearMap)
def local_injectivity_implies_fderiv_injective : Prop := alg_closed_field_property fun E _ _ _ => alg_closed_field_property fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → ∃ (p : E) (π : F →L[ℂ] Fin (rank_in_subset f p) → ℂ) (h : (Fin (rank_in_subset f p) → ℂ) → F),
  AnalyticAt ℂ h (π (f p)) ∧ (∀ᶠ x in 𝓝 p, f x = h (π (f x))) ∧ ((∀ᶠ x in 𝓝 p, f x = f p → x = p) → Injective (fderiv ℂ f p))
def main_boundedness_statement : Prop := alg_closed_field_property fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (f : E → ι → ℂ), Differentiable ℂ f → ∀ p, rank_in_subset f p ≤ dim (Set.range f)
def vanishing_ideal_cone_geometry {X ι : Type} (f : X → ι → ℂ) (g : X → ℂ) : Prop := ∃ Q : Polynomial (place_type_measure_minkowski_constructions ι), (∀ x, Q.eval₂ (eval (f x)) (g x) = 0) ∧ ∃ x, Q.map (eval (f x)) ≠ 0
def dimension_and_dependence_axioms : Prop := alg_closed_field_property fun E _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : E → ι → ℂ) (w : E → κ → ℂ), Differentiable ℂ f → Differentiable ℂ w →
  (∃ p : Ideal (place_type_measure_minkowski_constructions ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ x, eval (f x) P = 0) ∧ ((∀ k, vanishing_ideal_cone_geometry f (w · k)) → dim (Set.range w) ≤ dim (Set.range f)) ∧
  dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) + Fintype.card κ ∧
  (dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) → ∀ k, vanishing_ideal_cone_geometry f (w · k)) ∧
  ∀ k, vanishing_ideal_cone_geometry f (w · k) → (∃ x, w x k ≠ 0) → ∃ P : place_type_measure_minkowski_constructions ι, (∃ x, eval (f x) P ≠ 0) ∧ ∀ x, w x k = 0 → eval (f x) P = 0
def embedding_continuity : Prop := alg_closed_field_property fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (p : Ideal (place_type_measure_minkowski_constructions ι)), tree_node_tree_pullback_submodule p (finrank ℂ E) → ∃ w ∉ p, ∀ (γ : E → ι → ℂ) z, AnalyticAt ℂ γ z →
  (∀ᶠ u in 𝓝 z, γ u ∈ zero_set_of_ideal p) → Injective (fderiv ℂ γ z) → eval (γ z) w ≠ 0 → map γ (𝓝 z) = 𝓝[zero_set_of_ideal p] γ z

abbrev indexing_structure (g : ℕ) := Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
abbrev growth_condition_transcendence_degree_bounds_6 {g : ℕ} (b : indexing_structure g) : Submodule ℤ (Fin g → ℂ) := .span ℤ (Set.range b)
section s_component_2
variable {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι] (b : indexing_structure g) (χ : ι → τ → ℤ) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ)
def peirce_condition (l : Fin g → ℂ) (a : (Fin g → ℂ) →ᵃ[ℂ] τ → ℂ) : Prop := ∀ z u, Ψ (z + l, u + a z) = Ψ (z, u)
structure valuation_dominance_structure : Prop where
  c_prime_is_valid : Differentiable ℂ Ψ
  eigenvector_derivation : ∀ z u s i, Ψ (z, u + s) i = Complex.exp (∑ j, χ i j * s j) * Ψ (z, u) i
  affine_transform : ∀ l ∈ growth_condition_transcendence_degree_bounds_6 b, ∃ a, peirce_condition Ψ l a
def bounded_by_m (x : ι → ℂ) : Prop := ∀ z (w : τ → ℝ), (∀ i, Ψ (z, 0) i ≠ 0 → ∑ j, χ i j * w j ≤ 0) → (∀ i, x i ≠ 0 → 0 ≤ ∑ j, χ i j * w j) → w = 0
end s_component_2
def fintype_indexed_property (P : ∀ {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι], indexing_structure g → (ι → τ → ℤ) → ((Fin g → ℂ) × (τ → ℂ) → ι → ℂ) → Prop) : Prop :=
  ∀ g (τ ι : Type) [Fintype τ] [Fintype ι] (b : indexing_structure g) (χ : ι → τ → ℤ) Ψ, valuation_dominance_structure b χ Ψ → P b χ Ψ
def finite_zero_set_witness : Prop := ∀ g (τ ι : Type) (b : indexing_structure g) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ), (∀ l, ∃ a, peirce_condition Ψ (b l) a) → ∀ l ∈ growth_condition_transcendence_degree_bounds_6 b, ∃ a, peirce_condition Ψ l a
def polynomial_growth_bound_complex_analytic_geometry : Prop := fintype_indexed_property fun {_ _ ι _ _} _ _ Ψ => ∀ p, ∃ R > (0 : ℝ), ∃ C : ℕ, ∀ (P : place_type_measure_minkowski_constructions ι) (M : ℝ), (∀ x ∈ closedBall p R, ‖eval (Ψ x) P‖ ≤ M) →
  ∀ x ∈ ball p (3 * R), ‖eval (Ψ x) P‖ ≤ 2 ^ (C * P.totalDegree) * M
def range_dim_bounded_by_derivative_rank : Prop := fintype_indexed_property fun _ _ Ψ => ∃ p, dim (Set.range Ψ) ≤ rank_in_subset Ψ p
def main_implication_chain_complex_analytic_geometry_2 : Prop := dimension_properties → holomorphic_analysis_properties → local_injectivity_implies_fderiv_injective → polynomial_growth_bound_complex_analytic_geometry → range_dim_bounded_by_derivative_rank
def injective_extension_condition : Prop := fintype_indexed_property fun {_ τ _ _ _} b χ Ψ => ∀ p₀, Injective (fderiv ℂ Ψ p₀) → ∃ (J : _ → Unit → ℂ) (m : Unit → τ → ℤ),
  valuation_dominance_structure b (Sum.elim χ m) (fun p => Sum.elim (Ψ p) (J p)) ∧ J p₀ () ≠ 0 ∧ ∀ p, J p () ≠ 0 → Injective (fderiv ℂ Ψ p)
def closure_range_compactness_condition : Prop := fintype_indexed_property fun b χ Ψ => ∀ x, bounded_by_m χ Ψ x → (x ∈ closure (Set.range Ψ) → x ∈ Set.range Ψ) ∧ ∃ K, IsCompact K ∧ ∀ᶠ x' in 𝓝 x, ∀ z u, Ψ (z, u) = x' →
  ∃ l ∈ growth_condition_transcendence_degree_bounds_6 b, ∃ a, peirce_condition Ψ l a ∧ (z + l, u + a z) ∈ K
def dimension_closure_inclusion : Prop := fintype_indexed_property fun {g τ _ _ _} _ χ Ψ => dim (Set.range Ψ) = g + Fintype.card τ → (∃ x ∈ isometry_structure (Set.range Ψ), bounded_by_m χ Ψ x) → isometry_structure (Set.range Ψ) ⊆ closure (Set.range Ψ)
def main_implication_chain_complex_analytic_geometry_3 : Prop := dimension_properties → holomorphic_analysis_properties → dimension_and_dependence_axioms → embedding_continuity → range_dim_bounded_by_derivative_rank → injective_extension_condition → closure_range_compactness_condition → Z.local_chart_construction → dimension_closure_inclusion
def lattice_scaling_existence_complex_analytic_geometry : Prop := ∀ g (b : indexing_structure g) (ψ : (Fin g → ℂ) →ₗ[ℝ] Fin g → ℂ), Injective ψ → (∀ l ∈ growth_condition_transcendence_degree_bounds_6 b, ψ l ∈ growth_condition_transcendence_degree_bounds_6 b) → ∃ N : ℕ, 0 < N ∧ ∀ z, ψ z ∈ growth_condition_transcendence_degree_bounds_6 b → N • z ∈ growth_condition_transcendence_degree_bounds_6 b
def submodule_orthogonality_condition : Prop := ∀ t (L : Submodule ℂ (Fin t → ℂ)), ∃ (r N : ℕ) (n m : Fin r → Fin t → ℤ), 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ k, ∀ s ∈ L, ∑ j, n k j * s j = 0) ∧ ∀ s : Fin t → ℂ, (∀ k, ∑ j, n k j * s j = 0) → ∀ n' : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n' j * s' j = 0) → ∑ j, n' j * s j = 0
def main_technical_condition : Prop := ∀ t (ι : Type) [Fintype ι] (χ : ι → Fin t → ℤ) (x : ι → ℂ) (L : Submodule ℂ (Fin t → ℂ)) (s : Fin t → ℂ),
  (∀ n : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n j * s' j = 0) → ∑ j, n j * s j = 0) → let e := fun (s : Fin t → ℂ) i => Complex.exp (∑ j, χ i j * s j) * x i; e s ∈ isometry_structure (e '' L)

def homogeneous_bind_integrality_and_local_scaling : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → place_type_measure_minkowski_constructions ι), 0 < d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) →
  (bind₁ F : place_type_measure_minkowski_constructions ι →ₐ[ℂ] place_type_measure_minkowski_constructions ι).toRingHom.IsIntegral ∧ ∀ x ≠ 0, ∀ᶠ x' in 𝓝 x, (∃ c : ℂ, ev F x' = c • ev F x) → ∃ c : ℂ, x' = c • x
def parametric_bounded_length : Prop := ∀ (ι κ : Type) [Fintype κ] (w : ι → κ) (Q : Ideal (place_type_measure_minkowski_constructions ι)), Q.IsPrime → ∃ Q' : Ideal (place_type_measure_minkowski_constructions ι), Q'.IsPrime ∧
  ∀ P, P ∈ Q' ↔ ∀ c : κ → ℂ, (∀ k, c k ≠ 0) → bind₁ (fun i => C (c (w i)) * X i) P ∈ Q
def full_data_transcendence_bounded_freeness {R : Type} [CommRing R] (φ : R →+* R) : Prop := ∀ P Q : Ideal R, P.IsPrime → Q.IsPrime → Q ≤ P.comap φ → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap φ = Q
def every_data_has_dense_range : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R), φ.toRingHom.IsIntegral →
  ∃ (R' : Type) (_ : CommRing R') (_ : Algebra ℂ R') (i : R →ₐ[ℂ] R') (φ' : R' →+* R'), Algebra.FiniteType ℂ R' ∧ Injective i ∧ i.toRingHom.IsIntegral ∧
    (∀ x, φ' (i x) = i (φ x)) ∧ full_data_transcendence_bounded_freeness φ'
def eigenvector_equation {X : Type} (f : X → X) (x : X) : Prop := ∃ a b, a < b ∧ f^[b] x = f^[a] x
def inductive_step_property_height_bounds : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsNoetherianRing R] (j : A →+* R) (ψ : A →+* A) (φ : R →+* R) (m : Ideal A) (P : Ideal R),
  ψ.IsIntegral → (∀ x, φ (j x) = j (ψ x)) → full_data_transcendence_bounded_freeness φ → m.IsMaximal → eigenvector_equation (Ideal.comap ψ) m → P ∈ (m.map j).minimalPrimes → eigenvector_equation (Ideal.comap φ) P
def generic_periodicity_to_prime_avoidance : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : place_type_measure_minkowski_constructions κ →ₐ[ℂ] R) (θ : κ → place_type_measure_minkowski_constructions κ)
  (Q : Ideal R), φ.toRingHom.IsIntegral → (bind₁ θ : place_type_measure_minkowski_constructions κ →ₐ[ℂ] place_type_measure_minkowski_constructions κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → Q ∈ ((Q.comap j).map j).minimalPrimes →
  (∃ᶠ s in gen (Q.comap j), eigenvector_equation (ev θ) s) → ∀ a ∉ Q, ∃ P : Ideal R, P.IsPrime ∧ Q ≤ P ∧ a ∉ P ∧ eigenvector_equation (Ideal.comap φ) P
def second_implication_chain_complex_analytic_geometry : Prop := axiom_prime_ideal_properties → filter_map_eval_ratio → every_data_has_dense_range → inductive_step_property_height_bounds → generic_periodicity_to_prime_avoidance
def generic_eventual_scalar_iteration : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → place_type_measure_minkowski_constructions ι) (p : Ideal (place_type_measure_minkowski_constructions ι)), 2 ≤ d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) → p.IsPrime →
  (∀ x ∈ zero_set_of_ideal p, ∀ c : ℂ, c • x ∈ zero_set_of_ideal p) → p.comap (bind₁ F) = p → ∃ᶠ x in gen p, ∃ π > 0, ∃ c : ℂ, (ev F)^[π] x = c • x
def nondegenerate_evaluation_property : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d) (p : Ideal (place_type_measure_minkowski_constructions (Fin (N + 1)))), 2 ≤ d → p.IsPrime → eigenvector_equation (Ideal.comap (bind₁ f.F)) p → ∀ A ∉ p,
  ∃ x ∈ f.card_bound_diophantine_height_inequalities, eval x A ≠ 0 ∧ x ∈ isometry_structure {y | ∃ c : ℂ, c ≠ 0 ∧ c • y ∈ zero_set_of_ideal p}
def main_hypothesis_chain_complex_analytic_geometry : Prop := axiom_prime_ideal_properties → filter_map_eval_ratio → parametric_bounded_length → generic_eventual_scalar_iteration → nondegenerate_evaluation_property
def maximal_separation_property : Prop := ∀ N M (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)) S, admissible_scaling_closure Γ → smooth_proper_scheme_over_field S → Maximal (fun Z' => admissible_scaling_closure Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z →
  ∀ Q : Ideal (place_type_measure_minkowski_constructions _), Q.IsPrime → (∀ P, (∀ x ∈ Γ, eval x P = 0) → P ∈ Q) → (∀ P, (∀ x ∈ S, eval x P = 0) → rename Sum.inr P ∈ Q) → (∀ P ∈ Q, ∀ x ∈ Z, eval x P = 0) →
    ∀ P, (∀ x ∈ Z, eval x P = 0) → P ∈ Q
def degree_two_bind_one_identity : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d) Y, 2 ≤ d → smooth_proper_scheme_over_field Y → (is_dense_in f.card_bound_diophantine_height_inequalities Y → is_dense_in {x | eigenvector_equation f.primrec_fst_of_tuple x} Y) ∧
  ∀ n, is_dense_in f.card_bound_diophantine_height_inequalities (isometry_structure (f.primrec_fst_of_tuple^[n] '' Y)) → is_dense_in f.card_bound_diophantine_height_inequalities Y
def height_bound_from_submodule : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] (L : Submodule ℂ R) n (G : Fin n → R), ∃ h : Fin n → R, (∀ i, h i ∈ L) ∧
  ∀ P : Ideal R, P.IsPrime → (∀ i, G i + h i ∈ P) → (∃ x ∈ L, x ∉ P) → n ≤ P.height
def height_bound_implies_main_complex_analytic_geometry : Prop := height_bound_from_submodule → eventual_degree_j_factorization
end analytic_box_measure_dynamics.V
