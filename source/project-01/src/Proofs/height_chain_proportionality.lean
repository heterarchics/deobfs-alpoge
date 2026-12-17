import Proofs.quadratic_form_admissibility
import Proofs.dynamical_height_existence
import Proofs.canonical_measure_varieties

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.T
open MvPolynomial MeasureTheory Filter Topology Classical special_subvariety_dynamical_conjectures analytic_box_measure_dynamics.A IntermediateField
open reduction_valuation_roth (witt_ideal sqrt_eight_lambda_eta ratio_in_field)
open Complex (exp I)
open Module (finrank)
open scoped ComplexOrder

def tensor_extension_with_matrix_compatibility : Prop := ∀ A : mass_structure, (∀ a : ℂ, a ≠ 0 → (A.h ![1, a] = 0 ↔ IsOfFinOrder a)) ∧ (∀ (J : Type) [Fintype J] (μ : J → Type) [∀ i, Fintype (μ i)] (x : ∀ i, μ i → ℂ),
    (∀ i, x i ≠ 0) → A.h (fun k : ∀ i, μ i => ∏ i, x i (k i)) = ∑ i, A.h (x i)) ∧
  (∀ (κ : Type) [Fintype κ] (x ζ : κ → ℂ), (∀ k, IsOfFinOrder (ζ k)) → A.h (ζ * x) = A.h x) ∧ ∀ d (C : homogeneous_dynamical_system d), 2 ≤ d → ∀ x ∈ zero_set_of_ideal C.J, x ≠ 0 →
    Tendsto (fun l => A.h ((ev C.F)^[l] x) / d ^ l) atTop (𝓝 (place_product_bound A C x)) ∧ 0 ≤ place_product_bound A C x ∧ place_product_bound A C (ev C.F x) = d * place_product_bound A C x ∧ ∀ c : ℂ, c ≠ 0 → place_product_bound A C (c • x) = place_product_bound A C x
def prime_power_sum_log_bound : Prop := ∀ (A : admissible_data_complex_height_admissible_measure) (κ : Type) [Fintype κ] (a : κ → ℂ) (p : ℕ), p.Prime → ∑ k, a k = 0 → ∑ k, a k ^ p ≠ 0 →
  Real.log p ≤ Real.log (Fintype.card κ) + p * A.h a
def steinberg_definition : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (place_type_measure_minkowski_constructions ι)) N (t : Fin N → place_type_measure_minkowski_constructions ι) (Q : ℕ), p.IsPrime → (∀ i, t i ∉ p) → (∀ j, ¬ period_lift_condition (t ^ (1 + Q * j)) (zero_set_of_ideal p)) →
  ∃ i i', i ≠ i' ∧ ∃ c : ℂ, t i ^ Q - C c * t i' ^ Q ∈ p
def matrix_extension_degree_bound : Prop := ∀ (A : mass_structure) (ι : Type) [Fintype ι] (p : Ideal (place_type_measure_minkowski_constructions ι)) N (t : Fin N → place_type_measure_minkowski_constructions ι), p.IsPrime → (∀ i, t i ∉ p) → ¬ period_lift_condition t (zero_set_of_ideal p) →
  (∀ ε > 0, ∃ᶠ x in gen p, A.h (ev t x) < ε) → ∃ i i', i ≠ i' ∧ ∃ n > 0, t i ^ n - t i' ^ n ∈ p
def main_theorem_first_chain : Prop := axiom_prime_ideal_properties → height_axiom_system_complex_height_admissible_measure → tensor_extension_with_matrix_compatibility → prime_power_sum_log_bound → steinberg_definition → matrix_extension_degree_bound
def algebraic_dependence_from_small_height : Prop := ∀ (A : mass_structure) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → place_type_measure_minkowski_constructions ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (witt_ideal ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ¬ AlgebraicIndependent ℂ (fun k => aeval y (a k) / aeval y (b k)) → ∃ n : κ → ℤ, n ≠ 0 ∧ ∏ k, (aeval y (a k) / aeval y (b k)) ^ n k = 1
def main_theorem_second_chain_valuation_approximation_height_chain : Prop := axiom_prime_ideal_properties → height_axiom_system_complex_height_admissible_measure → tensor_extension_with_matrix_compatibility → matrix_extension_degree_bound → algebraic_dependence_from_small_height
def final_implication_valuation_approximation_height_chain : Prop := algebraic_dependence_from_small_height → approximation_implies_lattice_rank

def existence_with_embedding : Prop := (∀ (ι : Type) [Fintype ι], (∀ p : Ideal (place_type_measure_minkowski_constructions ι), p.IsPrime → (∃ r, tree_node_tree_pullback_submodule p r) ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), witt_ideal ℂ y = p ∧ adjoin ℂ (Set.range y) = ⊤) ∧
    (∀ (p q : Ideal (place_type_measure_minkowski_constructions ι)) r r', tree_node_tree_pullback_submodule p r → tree_node_tree_pullback_submodule q r' → p ≤ q → r ≤ r' → p = q) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (r : ℕ), tree_node_tree_pullback_submodule (witt_ideal ℂ y) r ↔ sqrt_eight_lambda_eta ℂ (Set.range y) = r) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (S T : Set Ω), (polynomial_data_structure S T → sqrt_eight_lambda_eta ℂ T ≤ sqrt_eight_lambda_eta ℂ S) ∧ sqrt_eight_lambda_eta ℂ (S ∪ T) ≤ sqrt_eight_lambda_eta ℂ S + sqrt_eight_lambda_eta ℂ T ∧ (∀ U, polynomial_data_structure S T → polynomial_data_structure (S ∪ T) U → polynomial_data_structure S U) ∧
    ∀ (ι : Type) [Fintype ι] (y : ι → Ω), (AlgebraicIndependent (adjoin ℂ S) y → sqrt_eight_lambda_eta ℂ (S ∪ Set.range y) = sqrt_eight_lambda_eta ℂ S + Fintype.card ι) ∧
      ∃ J : Finset ι, AlgebraicIndependent (adjoin ℂ S) (fun j : J => y j) ∧ polynomial_data_structure (S ∪ y '' J) (Set.range y)
def rational_function_separation_valuation_approximation_height_chain : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → place_type_measure_minkowski_constructions ι) (f g : place_type_measure_minkowski_constructions ι), aeval y g ≠ 0 → ∀ U ∈ gen (witt_ideal ℂ y),
  (∀ a, ((fun x => eval x f / eval x g) '' {x ∈ U | ev s x = a}).Finite) → polynomial_data_structure (Set.range fun k => aeval y (s k)) {aeval y f / aeval y g}
def height_evaluation_bound : Prop := ∀ (A : mass_structure) (ι κ : Type) [Fintype ι] [Fintype κ] (J : Ideal (place_type_measure_minkowski_constructions ι)) (s : κ → place_type_measure_minkowski_constructions ι) o, s o = 1 → (∀ a, {x ∈ zero_set_of_ideal J | ev s x = a}.Finite) →
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ zero_set_of_ideal J, A.h (ev (regular_add_scalar ι) x) ≤ c * A.h (ev s x) + c
def main_theorem_implication_chain_valuation_approximation_height_chain : Prop := axiom_prime_ideal_properties → height_axiom_system_complex_height_admissible_measure → number_theoretic_transfer → height_bound_via_algebraic_map_derivation_approximation_framework → axiom_algebraic_independence_characterization_complex_height_admissible_measure → tensor_extension_with_matrix_compatibility → existence_with_embedding → rational_function_separation_valuation_approximation_height_chain → height_evaluation_bound
def analytic_rank_bound : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] (γ : E → ι → ℂ),
  (∀ D, IsOpen D → IsConnected D → AnalyticOnNhd ℂ γ D → ∃ p : Ideal (place_type_measure_minkowski_constructions ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ z ∈ D, eval (γ z) P = 0) ∧
  ∀ p r z, tree_node_tree_pullback_submodule p r → AnalyticAt ℂ γ z → (∀ᶠ u in 𝓝 z, γ u ∈ zero_set_of_ideal p) → finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap) ≤ r
def dominated_evaluation {ι κ κ' : Type} [Fintype κ] [Fintype κ'] (p : Ideal (place_type_measure_minkowski_constructions ι)) (α : κ → place_type_measure_minkowski_constructions ι) (β : κ' → place_type_measure_minkowski_constructions ι) : Prop := ∃ c : ℝ, ∀ x ∈ zero_set_of_ideal p, ‖ev α x‖ ≤ c * ‖ev β x‖
def domination_galois_invariance : Prop := ∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (place_type_measure_minkowski_constructions ι)) (α : κ → place_type_measure_minkowski_constructions ι) (β : κ' → place_type_measure_minkowski_constructions ι), p.IsPrime →
  (∀ T ∈ gen p, zero_set_of_ideal p ⊆ closure T) ∧ ∀ τ, dominated_evaluation p α β ↔ dominated_evaluation (map_ideal_by_equiv τ p) (iterated_power_tower_bounded_height_finiteness τ α) (iterated_power_tower_bounded_height_finiteness τ β)
def measure_theoretic_growth_bound : Prop := ∀ (A : mass_structure) (ι : Type) [Fintype ι] n (p : Ideal (place_type_measure_minkowski_constructions ι)) 𝓕 μ (α β : ℕ → Fin n → place_type_measure_minkowski_constructions ι) (c : ℝ), 𝓕 ≤ gen p → 𝓕.NeBot → vanishing_limit_condition A p 𝓕 μ →
  (∀ l, (∃ k, β l k ∉ p) ∧ ∀ᶠ y in 𝓕, A.h (ev (Sum.elim (α l) (β l)) y) ≤ c) → ∀ᵐ τ ∂A.P, ∀ᵐ z ∂μ τ, (∀ l, ev (iterated_power_tower_bounded_height_finiteness τ (β l)) z ≠ 0) ∧
    ∀ᶠ l : ℕ in atTop, ‖ev (iterated_power_tower_bounded_height_finiteness τ (α l)) z‖ ≤ Real.exp (l ^ 2) * ‖ev (iterated_power_tower_bounded_height_finiteness τ (β l)) z‖
def minimal_polynomial_existence_valuation_approximation_height_chain : Prop := ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (a : κ → Ω) (f : Ω), polynomial_data_structure (Set.range a) {f} → ∃ χ : Polynomial (place_type_measure_minkowski_constructions κ), 0 < χ.natDegree ∧
  χ.eval₂ (aeval a : place_type_measure_minkowski_constructions κ →ₐ[ℂ] Ω) f = 0 ∧ ∀ T ∈ gen (witt_ideal ℂ fun o : Option κ => o.elim f a), ∀ᶠ x in gen (witt_ideal ℂ a), eval x χ.leadingCoeff ≠ 0 ∧
    ∀ s, χ.eval₂ (eval x) s = 0 → (fun o : Option κ => o.elim s x) ∈ T
def transcendence_basis_extension_valuation_approximation_height_chain : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] (w : J → Ω), IsTranscendenceBasis K w →
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra K Ω') (σ : N → Ω →ₐ[K] Ω'), AlgebraicIndependent K fun k : N × J => σ k.1 (w k.2)
def product_one_algebraicity : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] [Fintype N] (w : N × J → Ω) (f : N → Ω), AlgebraicIndependent K w →
  (∀ i, IsAlgebraic (adjoin K (Set.range fun j => w (i, j))) (f i)) → ∏ i, f i = 1 → ∀ i, IsAlgebraic K (f i)

def local_analytic_covering : Prop := Z.inductive_property_on_zero_sets fun k Y => ∀ O, IsOpen O → (O ∩ Y).Nonempty → ∃ (c : Fin k → ℂ) (e : ℝ) (γ : _), 0 < e ∧ Set.MapsTo γ (Metric.ball c e) O ∧
  ∀ D ⊆ Metric.ball c e, IsOpen D → IsConnected D → Z.auxiliary_sequence_data Y D γ
def frobenius_degree_bound : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), gowers_sphere_energy_bounds q → (∀ v ≠ 0, 0 < quadratic_defect q v) → K.sublevel_set Set.univ q ∧ ∃ h : Matrix (Fin g) (Fin g) ℂ, h.PosDef ∧ ∀ z, K.tag_of q z = h
def determinant_growth_bound_valuation_approximation_height_chain : Prop := K.holds_free_lattice_evaluation fun κ _ _ => ∀ M N : Matrix κ κ ℂ, M.PosDef → 0 < K.matrix_patch (fun _ => M) ∧ ∃ c : ℝ, ∀ b : ℕ, K.matrix_patch (fun _ => M + (b : ℂ) • N) ≤ c * (b + 1) ^ N.rank
def holomorphic_dominance_implies_scalar : Prop := ∀ (η δ ε : ℂ → ℂ) (c : ℝ), Differentiable ℂ η → Differentiable ℂ δ → Differentiable ℂ ε → ε ≠ 0 → (∀ s, ε s ≠ 0 → ‖η s‖ ≤ c * ‖δ s‖) → ∃ a : ℂ, η = a • δ
def real_span_of_B : Prop := ∀ g (L : Submodule ℂ (Fin g → ℂ)) z₀ (δ : (Fin g → ℂ) → ℂ) N (η : ℕ → (Fin g → ℂ) → ℂ) k (c : ℝ), 0 < N → Differentiable ℂ δ → (∀ i, Differentiable ℂ (η i)) →
  gowers_sphere_energy_bounds k → (∀ z, k (I • z) = k z) → let R := fun v (F : ℂ) => ∑ i ∈ Finset.range (N + 1), η i (z₀ + v) * F ^ i = 0
  (∀ v ∈ L, δ (z₀ + v) ≠ 0 → η N (z₀ + v) ≠ 0 ∧ ∀ F, R v F → F ≠ 0 ∧ |Real.log ‖F‖ - k (z₀ + v)| ≤ c) →
    ∃ (h : (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ v ∈ L, δ (z₀ + v) ≠ 0 → ∀ F, R v F → F * exp (-h v) ∈ G
def covering_space_implication : Prop := holomorphic_dominance_implies_scalar → real_span_of_B
def torus_bundled_statement : Prop := ∀ (E F ι κ : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]
  (b : Module.Basis ι ℝ E) (b' : Module.Basis κ ℝ F) (φ : E →ₗ[ℝ] E) (φ' : F →ₗ[ℝ] F) (R : Set (E × F)), let Λ := Submodule.span ℤ (Set.range b); let Λ' := Submodule.span ℤ (Set.range b')
  IsClosed R → (∀ p, ∃ w, ∀ w', (p, w') ∈ R ↔ w' - w ∈ Λ') → (∀ l ∈ Λ, φ l ∈ Λ ∧ ∀ x ∈ R, (x.1 + l, x.2) ∈ R) → (∀ x ∈ R, (φ x.1, φ' x.2) ∈ R) →
  (∀ v, Bornology.IsBounded (Set.range (φ'^[·] v)) → v = 0) → ∃ (T : E →ₗ[ℝ] F) (o : F), ∀ p, (p, T p + o) ∈ R
def projector_existence : Prop := ∀ g (Λ : Submodule ℤ (Fin g → ℂ)) (L : Submodule ℂ (Fin g → ℂ)) (ω : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ), (∀ v w, ω (I • v) (I • w) = ω v w) →
  (∀ v ≠ 0, ω v (I • v) ≠ 0) → (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, ω l l' = n) → L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ Λ) →
    ∃ (e : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) (N : ℕ), 0 < N ∧ (∀ l ∈ Λ, e l ∈ Λ) ∧ (∀ v ∈ L, e v = 0) ∧ ∀ z, e z - (N : ℂ) • z ∈ L
def exponential_diophantine_statement : Prop := ∀ g t (L : Submodule ℂ (Fin g → ℂ)) (J : Finset (Fin t)) (n : Fin t → Fin t → ℤ) (h : Fin t → (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite →
  (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) → ∃ (T : ((Fin g → ℂ) × (Fin t → ℂ)) →ₗ[ℂ] Fin t → ℂ) (Γ : Set (Fin t → ℂ)) (L' : Submodule ℂ ((Fin g → ℂ) × (Fin t → ℂ))),
    Γ.Countable ∧ finrank ℂ L' = finrank ℂ L + J.card ∧ (∀ p, p ∈ L' ↔ p.1 ∈ L ∧ ∃ u, p.2 = T (p.1, u)) ∧ (∀ p, ∀ j ∈ J, T p j = p.2 j) ∧
    ∀ v (u u' : Fin t → ℂ), (∀ j ∈ J, u' j = u j) → (∀ k ∉ J, exp (∑ j, n k j * u' j - h k v) ∈ G) → u' - T (v, u) ∈ Γ

section
variable {ι κ Ω : Type} [Field Ω] [Algebra ℂ Ω]
def morphism_lift_with_section (x : ι → Ω) : Ideal (place_type_measure_minkowski_constructions ι) := ⨅ a : Ω, witt_ideal ℂ (a • x)
def vanishing_ideal_sum (x : ι → Ω) (c : κ → Ω) : Ideal (place_type_measure_minkowski_constructions (ι ⊕ κ)) := ⨅ (a : Ω) (b : Ω), witt_ideal ℂ (Sum.elim (a • x) (b • c))
def nonzero_variety (x : ι → Ω) : Set (ι → ℂ) := {y ∈ zero_set_of_ideal (morphism_lift_with_section x) | y ≠ 0}
def bounded_mv_polynomial_norm (x : ι → Ω) (c : κ → Ω) : Set (ι ⊕ κ → ℂ) := {y ∈ zero_set_of_ideal (vanishing_ideal_sum x c) | y ∘ Sum.inl ≠ 0 ∧ y ∘ Sum.inr ≠ 0}
def iterate_system (F : ι → place_type_measure_minkowski_constructions ι) (n : ℕ) (x : ι → Ω) : ι → Ω := (fun w i => aeval w (F i))^[n] x
def co (T : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ x ∈ T, ∃ c : ℂ, c ≠ 0 ∧ y = c • x}
end
def universal_predicate (P : ∀ {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω], (ι → Ω) → (κ → Ω) → Prop) : Prop :=
  ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (c : κ → Ω), x ≠ 0 → c ≠ 0 → P x c
def embedding_and_dimension_statement : Prop := universal_predicate fun {_ _ Ω _ _ _ _} x c => (∀ P, P ∈ vanishing_ideal_sum x c ↔ ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → aeval (Sum.elim (a • x) (b • c)) P = 0) ∧
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra ℂ Ω') (e : Ω →ₐ[ℂ] Ω') (a b : Ω'), a ≠ 0 ∧ b ≠ 0 ∧ witt_ideal ℂ (Sum.elim (a • e ∘ x) (b • e ∘ c)) = vanishing_ideal_sum x c ∧ witt_ideal ℂ (a • e ∘ x) = morphism_lift_with_section x ∧ witt_ideal ℂ (b • e ∘ c) = morphism_lift_with_section c ∧
    sqrt_eight_lambda_eta ℂ (Set.range (Sum.elim (a • e ∘ x) (b • e ∘ c))) = sqrt_eight_lambda_eta ℂ (ratio_in_field x ∪ ratio_in_field c) + 2 ∧ sqrt_eight_lambda_eta ℂ (Set.range (a • e ∘ x)) = sqrt_eight_lambda_eta ℂ (ratio_in_field x) + 1 ∧ sqrt_eight_lambda_eta ℂ (Set.range (b • e ∘ c)) = sqrt_eight_lambda_eta ℂ (ratio_in_field c) + 1
def transcendence_degree_comparison : Prop := universal_predicate fun {ι κ _ _ _ _ _} x c => ∃ g ∉ vanishing_ideal_sum x c, ∀ (k : Type) [Field k] [Algebra ℂ k] (x' : ι → k) (c' : κ → k), x' ≠ 0 → c' ≠ 0 → vanishing_ideal_sum x c ≤ vanishing_ideal_sum x' c' → g ∉ vanishing_ideal_sum x' c' →
  sqrt_eight_lambda_eta ℂ (ratio_in_field x' ∪ ratio_in_field c') + sqrt_eight_lambda_eta ℂ (ratio_in_field c) ≤ sqrt_eight_lambda_eta ℂ (ratio_in_field x ∪ ratio_in_field c) + sqrt_eight_lambda_eta ℂ (ratio_in_field c') ∧ sqrt_eight_lambda_eta ℂ (ratio_in_field x' ∪ ratio_in_field c') + sqrt_eight_lambda_eta ℂ (ratio_in_field x) ≤ sqrt_eight_lambda_eta ℂ (ratio_in_field x ∪ ratio_in_field c) + sqrt_eight_lambda_eta ℂ (ratio_in_field x')
def main_theorem_chain_valuation_approximation_height_chain : Prop := existence_with_embedding → embedding_and_dimension_statement → transcendence_degree_comparison
def iterated_aeval_properties : Prop := ∀ d (C : homogeneous_dynamical_system d) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : C.κ → Ω), 2 ≤ d → y ≠ 0 → C.J ≤ witt_ideal ℂ y → C.J ≤ morphism_lift_with_section y ∧
  ∀ n, (∀ (σ : Ω ≃ₐ[ℂ] Ω) a (c : Ω), σ ∘ y = c • iterate_system C.F a y → ∃ c' : Ω, c' ≠ 0 ∧ ⇑(σ ^ n) ∘ y = c' • iterate_system C.F (a * n) y) ∧ iterate_system C.F n y ≠ 0 ∧ C.J ≤ witt_ideal ℂ (iterate_system C.F n y) ∧ polynomial_data_structure (ratio_in_field (iterate_system C.F n y)) (ratio_in_field y) ∧ polynomial_data_structure (ratio_in_field y) (ratio_in_field (iterate_system C.F n y)) ∧ ∀ a : Ω, iterate_system C.F n (a • y) = a ^ d ^ n • iterate_system C.F n y
def comprehensive_variety_statement : Prop := ∀ N, (∀ S : Set (Fin (N + 1) → ℂ), smooth_proper_scheme_over_field S → ∀ o, (∃ y ∈ S, y o ≠ 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω),
    x o = 1 ∧ nonzero_variety x = S ∧ adjoin ℂ (Set.range x) = ⊤) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω), x ≠ 0 → smooth_proper_scheme_over_field (nonzero_variety x) ∧ sqrt_eight_lambda_eta ℂ (ratio_in_field x) + 1 = dim (nonzero_variety x) ∧
  tree_node_tree_pullback_submodule (morphism_lift_with_section x) (dim (nonzero_variety x)) ∧ (∀ P, P ∈ morphism_lift_with_section x ↔ ∀ y ∈ nonzero_variety x, eval y P = 0) ∧ (∀ S, smooth_proper_scheme_over_field S → (∀ e (P : place_type_measure_minkowski_constructions _), P.IsHomogeneous e → (aeval x P = 0 ↔ ∀ y ∈ S, eval y P = 0)) → nonzero_variety x = S) ∧
  (∀ d (f : rigid_polynomial_system ℂ N d) n, 2 ≤ d → f.primrec_fst_of_tuple^[n] '' nonzero_variety x = nonzero_variety (iterate_system f.F n x)) ∧ ∀ o, x o = 1 → zero_set_of_ideal (witt_ideal ℂ x) = {y ∈ nonzero_variety x | y o = 1} ∧ ∀ T,
    (T ∈ gen (witt_ideal ℂ x) → nonzero_variety x ⊆ closure (co T)) ∧ (is_dense_in (co T) (nonzero_variety x) ↔ ∃ᶠ y in gen (witt_ideal ℂ x), y ∈ co T)
def bipartite_resultant_existence : Prop := ∀ N M, (∀ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ), admissible_scaling_closure Z → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω),
    x ≠ 0 ∧ c ≠ 0 ∧ bounded_mv_polynomial_norm x c = Z) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω), x ≠ 0 → c ≠ 0 → admissible_scaling_closure (bounded_mv_polynomial_norm x c) ∧
  sqrt_eight_lambda_eta ℂ (ratio_in_field x ∪ ratio_in_field c) + 2 = dim (bounded_mv_polynomial_norm x c) ∧ tree_node_tree_pullback_submodule (vanishing_ideal_sum x c) (dim (bounded_mv_polynomial_norm x c)) ∧ (∀ P, P ∈ vanishing_ideal_sum x c ↔ ∀ y ∈ bounded_mv_polynomial_norm x c, eval y P = 0) ∧ (· ∘ Sum.inl) '' bounded_mv_polynomial_norm x c = nonzero_variety x ∧ (· ∘ Sum.inr) '' bounded_mv_polynomial_norm x c = nonzero_variety c
end analytic_box_measure_dynamics.T
