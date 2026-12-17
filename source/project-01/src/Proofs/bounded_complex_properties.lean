import Proofs.fast_growing_bounds_algebraic

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K
open MvPolynomial Matrix Filter

def is_pull_family (K : Type) [Field K] (P : ∀ (α β : Type) [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β], ℕ → Prop) : Prop :=
  ∀ (α β : Type) [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] (R : ℕ), growth_param_conditions R → card_ge_three_bound K α ≤ R → card_ge_three_bound K β ≤ R → P α β R

def bounded_complex_number : Prop := ∀ R (z : ℂ), vanishing_ideal_cone_geometry R z → ‖z‖ ≤ R + 1 ∧ (z ≠ 0 → 1 ≤ (R + 1) * ‖z‖) ∧ vanishing_ideal_cone_geometry R z⁻¹ ∧ (∀ σ : ℂ ≃+* ℂ, vanishing_ideal_cone_geometry R (σ z)) ∧
  IsIntegral ℤ (R.factorial * z) ∧ (Ab R fun _ V => z ∈ V) ∧ ∀ q : ℚ, z = q → q.den ≤ R ∧ |q.num| ≤ R
def bounded_field_operations : Prop := (is_pull_family ℂ fun α β _ _ R => ∀ (a : α) (b : β), coordinate_integrality ℂ R a → poly_roots_set ℂ R a b → coordinate_integrality ℂ (A 1 R) b) ∧
  (is_pull_family ℝ fun α β _ _ R => ∀ (a : α) (b : β), coordinate_integrality ℝ R a → poly_roots_set ℝ R a b → coordinate_integrality ℝ (A 1 R) b) ∧
  ∀ R (z : ℂ), growth_param_conditions R → (vanishing_ideal_cone_geometry R z → coordinate_integrality ℝ (A 1 R) z) ∧ (coordinate_integrality ℝ R z → vanishing_ideal_cone_geometry (A 1 R) z)
def bounded_set_finiteness : Prop := ∀ R (S : Set ℂ), growth_param_conditions R → (∀ z ∈ S, vanishing_ideal_cone_geometry R z) → S.Finite ∧ S.ncard ≤ A 1 R ∧ ∃ ζ, vanishing_ideal_cone_geometry (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧
  IntermediateField.adjoin ℚ {ζ} = IntermediateField.adjoin ℚ S ∧
  (∀ z ∈ S, ∃ q : Polynomial ℚ, q.natDegree ≤ A 1 R ∧ (∀ i, vanishing_ideal_cone_geometry (A 1 R) (q.coeff i)) ∧ Polynomial.aeval ζ q = z) ∧
  ∀ [NumberField (IntermediateField.adjoin ℚ S)], Module.finrank ℚ (IntermediateField.adjoin ℚ S) ≤ A 1 R ∧
    |NumberField.discr (IntermediateField.adjoin ℚ S)| ≤ A 1 R
def height_ratio_and_field_map_bounds : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) k η, growth_param_conditions R → Fintype.card σ ≤ R →
  Fintype.card τ ≤ R → lattice_reindexing_linear_maps k η x → poly_roots_set ℂ R x z → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ A 1 R * Module.finrank ℚ k ∧
    lattice_reindexing_linear_maps k' (A 1 R * (η + 1)) z
def bounded_rational_solution_existence_bounded_complex_field_properties : Prop := ∀ (σ : Type) [Fintype σ] R (𝓛 : Set (σ → ℂ)), growth_param_conditions R → Fintype.card σ ≤ R → (∀ l ∈ 𝓛, coordinate_integrality ℂ R l) →
  let U := {x : σ → ℚ | ∀ l ∈ 𝓛, l ⬝ᵥ (fun i => (x i : ℂ)) = 0}
  let S := {x ∈ U | ∀ i, (x i).den = 1 ∧ |x i| ≤ A 1 R}
  (∀ x ∈ U, (∀ i, (x i).den = 1) → x ∈ AddSubgroup.closure S) ∧ ∀ P : MvPolynomial σ ℂ, P.totalDegree ≤ R →
    (∃ x ∈ U, eval (fun i => (x i : ℂ)) P ≠ 0) → ∃ x ∈ S, eval (fun i => (x i : ℂ)) P ≠ 0

def bounded_equivalence_extension {K : Type} [Field K] (T : relation_data_fast_growing_bounds_algebraic K) : Prop := is_pull_family K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (A 1 R) w a w' a' →
  ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
def bounded_equivalence_instance_one : Prop := bounded_equivalence_extension base_scale_factor
def bounded_equivalence_instance_two : Prop := bounded_equivalence_extension theta_series_sum_theta_series_lie_algebra
def bounded_equivalence_extension_on_valuation_subrings : Prop := bounded_equivalence_extension valuation_subring_relation
def ranking_property (K : Type) [Field K] : Prop := is_pull_family K fun α β _ _ R => hermitian_complex_structure K R (id : α → α) ∧ hermitian_complex_structure K R (Prod.fst : α × β → α) ∧
  hermitian_complex_structure K R (Prod.snd : α × β → β) ∧ (∀ b : β, coordinate_integrality K R b → hermitian_complex_structure K R fun _ : α => b) ∧
  (∀ (γ : Type) [FiniteDimAlgebraicClosure K γ] (f : α → β) (g : β → γ), hermitian_complex_structure K R f → hermitian_complex_structure K R g → hermitian_complex_structure K (A 1 R) (g ∘ f)) ∧
  (∀ (ι : Type) (s : Finset ι) (f : ι → α → K), s.card ≤ R → (∀ i ∈ s, hermitian_complex_structure K R (f i)) →
    hermitian_complex_structure K (A 1 R) (fun a => ∑ i ∈ s, f i a) ∧ hermitian_complex_structure K (A 1 R) fun a => ∏ i ∈ s, f i a) ∧
  ∀ (T : relation_data_fast_growing_bounds_algebraic K) (f : α → β) S, hermitian_complex_structure K R f → invariant_under_equivalence T R S → invariant_under_equivalence T (A 1 R) fun w a => S w (f a)
def auxiliary_data_reduction : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop), growth_param_conditions R → Fintype.card σ ≤ R → complex_invariance R S →
  structure_compatibility_and_submodule_decomposition (A 1 R) S ∧ (valuation_invariance (A 1 R) fun _ => S) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ z, vanishing_ideal_cone_geometry R z → τ z = z) → ∀ x, S x → S (τ ∘ x)
def tensor_ranking_property {K : Type} [Field K] (T : relation_data_fast_growing_bounds_algebraic K) : Prop := is_pull_family K fun α β _ _ R => ∀ S : T.W → α × β → Prop, invariant_under_equivalence T R S → ∀ w a b, S w (a, b) →
  (∃ b', S w (a, b') ∧ poly_roots_set K (A 2 R) a b') ∧ ({b' | S w (a, b')}.Countable → poly_roots_set K (A 2 R) a b ∧ {b' | S w (a, b')}.ncard ≤ A 2 R)
def tensor_ranking_instance_1 : Prop := tensor_ranking_property base_scale_factor
def tensor_ranking_instance_2 : Prop := tensor_ranking_property theta_series_sum_theta_series_lie_algebra
def real_ranking_asymptotic : Prop := ∀ R, growth_param_conditions R → (∀ S : ℝ → Prop, structure_compatibility_and_submodule_decomposition R S → (∃ᶠ u in atTop, S u) → ∀ u ≥ (A 1 R : ℝ), S u) ∧
  ∀ S : ℝ × ℝ → Prop, structure_compatibility_and_submodule_decomposition R S → ∀ t ≥ (A 1 R : ℝ), (∃ᶠ u in atTop, S (t, u)) → ∀ u ≥ t ^ A 1 R, S (t, u)
def embedding_continuity : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℝ) → Prop), growth_param_conditions R → Fintype.card σ ≤ R → structure_compatibility_and_submodule_decomposition R S →
  (interior {x | S x}).Nonempty → ∃ q : σ → ℚ, (∀ i, vanishing_ideal_cone_geometry (A 5 R) (q i)) ∧
    ∀ x, dist x (fun i => (q i : ℝ)) ≤ 1 / A 5 R → S x
def eval_subst_valuation : Prop := ∀ R (S : ValuationSubring ℂ → Unit → Prop), growth_param_conditions R → valuation_invariance R S →
  (∀ b, ∃ p : ℕ, p.Prime ∧ b < p ∧ ∃ V : ValuationSubring ℂ, V.valuation p < 1 ∧ S V ()) → Ab R fun _ V => S V ()
def gl_lift_valuation_cover : Prop := ∀ R (S : ValuationSubring ℂ → ℂ × ℂ → Prop) (V : ValuationSubring ℂ) (c : ℕ), growth_param_conditions R → valuation_invariance R S →
  (∀ x y u u', V.valuation u = 1 → V.valuation u' = 1 → S V (x, y) → S V (u * x, u' * y)) →
  (∀ x ∈ V, ∀ y, S V (x, y) → (c.factorial * x) ^ c * y ∈ V) →
  ∀ x ∈ V, ∀ y, S V (x, y) → ((A 1 R).factorial * x) ^ A 1 R * y ∈ V
def submodule_span_by_small_degree : Prop := ∀ (σ : Type) [Fintype σ] R (U : Submodule ℂ (σ → ℂ)), growth_param_conditions R → Fintype.card σ ≤ R → complex_invariance R (· ∈ U) →
  U = Submodule.span ℂ {x ∈ U | coordinate_integrality ℂ (A 5 R) x}

def matrix_kernel_degree_bound_bounded_complex_field_properties : Prop := ∀ (k σ μ ν : Type) [Field k] [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ k)), growth_param_conditions R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, (M i j).totalDegree ≤ R) →
  (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ A 1 R}) ∧
  ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ A 1 R * (d + 1)
def matrix_coefficient_valuation : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ ℂ)), growth_param_conditions R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, monomial_product_eval_multilinear_expansion_and_weighted_bounds R (M i j)) → Ab (A 3 R) fun _ V => ∀ x,
    (∀ i m, ((M *ᵥ x) i).coeff m ∈ V) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j m, (y j).coeff m ∈ V
def lie_ideal_nerette_bound : Prop := ∀ (α σ : Type) [FiniteDimAlgebraicClosure ℂ α] [Fintype σ] R (S : α × (σ → ℂ) → Prop) a, growth_param_conditions R → card_ge_three_bound ℂ α ≤ R → Fintype.card σ ≤ R →
  complex_invariance R S → let I := vanishingIdeal ℂ {x | S (a, x)}
  I.minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert I I.minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 4 R} ∧
    (coordinate_integrality ℂ R a → q = Ideal.span {f ∈ q | monomial_product_eval_multilinear_expansion_and_weighted_bounds (A 9 R) f})
def finite_index_zero_locus_transfer : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [Algebra (MvPolynomial σ ℂ) L] R (η : L)
  (q : Polynomial (MvPolynomial σ ℂ)), growth_param_conditions R → Fintype.card σ ≤ R → Function.Injective (algebraMap (MvPolynomial σ ℂ) L) →
  q.Monic → Irreducible q → q.natDegree ≤ R → (∀ i, (q.coeff i).totalDegree ≤ R) → Polynomial.aeval η q = 0 →
  let N := {g : Fin q.natDegree → MvPolynomial σ ℂ |
    IsIntegral (MvPolynomial σ ℂ) ((∑ i, g i • η ^ (i : ℕ)) / Polynomial.aeval η q.derivative)}
  ∀ g ∈ N, g ∈ Submodule.span (MvPolynomial σ ℂ) {g' ∈ N | ∀ i, (g' i).totalDegree ≤ A 9 R}

end fast_growing_bounds_algebraic.K
