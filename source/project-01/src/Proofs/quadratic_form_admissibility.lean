import Proofs.measure_filter_approximation

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open special_subvariety_dynamical_conjectures
def gowers_sphere_energy_bounds {g : ℕ} (q : (Fin g → ℂ) → ℝ) : Prop := ∃ (B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (l : (Fin g → ℂ) →ᵃ[ℝ] ℝ), ∀ z, q z = B z z + l z
def quadratic_defect {g : ℕ} (q : (Fin g → ℂ) → ℝ) (v : Fin g → ℂ) : ℝ := q v + q (-v) + q (Complex.I • v) + q (-(Complex.I • v)) - 4 * q 0
section hom
variable {M D : ℕ} {θ : rigid_polynomial_system ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : abelian_function_data θ B)
def lattice_span : Submodule ℤ (Fin H.g → ℂ) := .span ℤ (Set.range H.basis)
def admissible_pair_conditions (q : (Fin H.g → ℂ) → ℝ) (κ : (Fin H.g → ℂ) → Fin H.t → ℝ) : Prop := gowers_sphere_energy_bounds q ∧ (∀ j, gowers_sphere_energy_bounds (κ · j)) ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧
  (∀ z u, IsGreatest {x | ∃ i, H.ϑ i z ≠ 0 ∧ x = ∑ j, H.χ i j * ((u j).re - κ z j)} (subring_of_pairs θ.F D (H.Φ (z, u)) - q z)) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ quadratic_defect (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧ (∀ v, quadratic_defect q (H.φ v) = D * quadratic_defect q v) ∧
  (∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < quadratic_defect (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧
  ∀ z (w : Fin H.t → ℝ), w ≠ 0 → ∀ i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j ∧ ∃ i'', H.ϑ i'' z ≠ 0 ∧ ∑ j, H.χ i'' j * w j < ∑ j, H.χ i' j * w j
def a_anticommutes_with_b (z : Fin H.g → ℂ) : Fin (M + 1) → ℂ := fun i => if H.χ i = 0 then H.ϑ i z else 0
def triple_span_set (o : Fin H.g → ℂ) : Set (Fin 3 → Fin (M + 1) → ℂ) := {x | ∃ (z z' : _) (c : Fin 3 → ℂ), x = ![c 0 • a_anticommutes_with_b H z, c 1 • a_anticommutes_with_b H z', c 2 • a_anticommutes_with_b H (z - z' + o)]}
def Std : Prop := (∀ i j, 0 ≤ H.χ i j) ∧ (∀ z, a_anticommutes_with_b H z ≠ 0 ∧ (∀ z' (c : ℂ), a_anticommutes_with_b H z' = c • a_anticommutes_with_b H z → z' - z ∈ lattice_span H) ∧ ∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ H.ϑ i z ≠ 0) ∧
  (∀ q κ, admissible_pair_conditions H q κ → ∀ z, κ (Complex.I • z) = κ z) ∧ (∀ z v, v ≠ 0 → LinearIndependent ℂ ![a_anticommutes_with_b H z, fderiv ℂ (a_anticommutes_with_b H) z v]) 
def compatible_norm_map_structure : Prop := ∀ τ : is_good_transform, ∃ (θ' : rigid_polynomial_system ℂ M D) (H' : abelian_function_data θ' ((τ ∘ ·) '' B)), θ'.F = iterated_power_tower_bounded_height_finiteness τ θ.F ∧ Std H' ∧ ∀ i, H'.χ i = 0 ↔ H.χ i = 0
def zero_locus_homogeneous_zero_locus (T : Set (Fin (M + 1) → ℂ)) : Set (Fin (M + 1) → ℂ) := {x | x ≠ 0 ∧ ∀ P, (∀ y ∈ T, ∀ c : ℂ, eval (c • y) P = 0) → eval x P = 0}
end hom
def algebraic_relation_preserved (P : ∀ {M D : ℕ} {θ : rigid_polynomial_system ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, abelian_function_data θ B → Prop) : Prop :=
  ∀ M D (θ : rigid_polynomial_system ℂ M D) B (H : abelian_function_data θ B), 2 ≤ D → P H
def relation_data_fast_growing_bounds_algebraic {g : ℕ} (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (β : Fin (2 * g) → (Fin g → ℂ) →ᵃ[ℂ] ℂ) : Set ((Fin g → ℂ) → ℂ) :=
  {η | Differentiable ℂ η ∧ ∀ l z, η (z + b l) = Complex.exp (β l z) * η z}
def quadratic_approximation_from_automorphic : Prop := ∀ g b β, ∀ η ∈ relation_data_fast_growing_bounds_algebraic (g := g) b β, η ≠ 0 → ∃ q, gowers_sphere_energy_bounds q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ quadratic_defect q v) ∧
  ∀ v, quadratic_defect q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), ∀ η' ∈ relation_data_fast_growing_bounds_algebraic b β, ∀ z (s : ℂ), η' (z + s • v) = Complex.exp (s * a z + c * s ^ 2) * η' z
def single_lattice_bound : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)), ∃ c : ℝ, ∀ β, ∀ η ∈ relation_data_fast_growing_bounds_algebraic b β, ∀ (q : (Fin g → ℂ) → ℝ) (K : ℝ) (m : ℕ), Continuous q →
  (∀ l z, q (z + b l) = q z + (β l z).re) → (∀ z, |q z| ≤ K * (1 + ‖z‖ ^ 2)) → c * K < m → η =O[𝓝 0] (‖·‖ ^ m) → η = 0
def admits_quadratic_bound : Prop := algebraic_relation_preserved fun H => ∃ q κ, admissible_pair_conditions H q κ
def transcendence_rank_axioms : Prop := algebraic_relation_preserved fun H => ∀ p₀ (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), smooth_proper_scheme_over_field (zero_locus_homogeneous_zero_locus ((H.Φ <| p₀ + ·) '' L)) ∧ Module.finrank ℂ L + 1 ≤ dim (zero_locus_homogeneous_zero_locus ((H.Φ <| p₀ + ·) '' L))
def existence_of_alpha_cocycle : Prop := algebraic_relation_preserved fun {_ _ θ _} H => ∃ α : (Fin H.g → ℂ) → Fin H.t → ℂ, (∀ j, gowers_sphere_energy_bounds (fun z => (α z j).re) ∧ gowers_sphere_energy_bounds fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ lattice_span H, ∃ a : (Fin H.g → ℂ) →ₗ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (Complex.exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ lattice_span H, ∀ j, IsOfFinOrder (Complex.exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ z u, H.Φ (z, u) ∈ θ.card_bound_diophantine_height_inequalities ↔ (∃ n : ℕ, 0 < n ∧ n • z ∈ lattice_span H) ∧ ∀ j, IsOfFinOrder (Complex.exp (u j - α z j))
def homomorphism_height_bound : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (L : Submodule ℝ (Fin g → ℂ)), let Λ := Submodule.span ℤ (Set.range b)
  L ≤ .span ℝ ((L : Set _) ∩ Λ) ∨ ∃ L', L < L' ∧ (L' : Set (Fin g → ℂ)) ⊆ closure {x | ∃ v ∈ L, x - v ∈ Λ}
def rank_preserving_extension : Prop := algebraic_relation_preserved fun {_ _ θ _} H => ∀ S, H.computable_ideal_bound_exists_computable_ideal_enumeration S → is_dense_in θ.card_bound_diophantine_height_inequalities S
def approximation_implies_lattice_rank : Prop := ∀ (A : mass_structure) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → place_type_measure_minkowski_constructions ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (reduction_valuation_roth.witt_ideal ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ∃ Λ : Submodule ℤ (κ → ℤ), reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (Set.range fun k => aeval y (a k) / aeval y (b k)) + Module.finrank ℤ Λ = Fintype.card κ ∧
      ∀ n ∈ Λ, IsOfFinOrder (∏ k, (aeval y (a k) / aeval y (b k)) ^ n k)
def stratification_existence : Prop := ∀ g n m (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (ϑ : Fin n → (Fin g → ℂ) → Fin m → ℂ), (∀ i, Differentiable ℂ (ϑ i) ∧ (∀ z, ϑ i z ≠ 0) ∧
  ∀ l, ∃ β : (Fin g → ℂ) →ᵃ[ℂ] ℂ, ∀ z, ϑ i (z + b l) = Complex.exp (β z) • ϑ i z) → let E := {x : Fin n × Fin m → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * ϑ i z j}
  dim E ≤ g + n ∧ (dim E = g + n → ring_like_structure_on_relation Set.univ E)
def standard_h_transform_preserves_structure : Prop := algebraic_relation_preserved fun {M D θ B} H => Std H → ∀ (τ : is_good_transform) (θ' : rigid_polynomial_system ℂ M D) (H' : abelian_function_data θ' ((τ ∘ ·) '' B)), θ'.F = iterated_power_tower_bounded_height_finiteness τ θ.F → Std H' → (∀ i, H'.χ i = 0 ↔ H.χ i = 0) →
  ∃ o, triple_span_set H' o = (fun x i => τ ∘ x i) '' triple_span_set H 0
def approximation_by_analytic_flow : Prop := algebraic_relation_preserved fun {_ _ _ B} H => Std H → ∀ x ∈ B, (∃ i, H.χ i = 0 ∧ x i ≠ 0) → (∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ x i ≠ 0) → ∃ p, ∃ c : ℂ, x = c • H.Φ p
def height_bound_from_ideal_condition : Prop := ∀ (A : mass_structure) (κ κ' : Type) [Fintype κ] [Fintype κ'] (J : Ideal (place_type_measure_minkowski_constructions (κ ⊕ κ'))) (J' : Ideal (place_type_measure_minkowski_constructions κ)),
  (∀ x y (c c' : ℂ), Sum.elim x y ∈ zero_set_of_ideal J → Sum.elim (c • x) (c' • y) ∈ zero_set_of_ideal J) → (∀ x ∉ zero_set_of_ideal J', ∀ k, {y | Sum.elim x y ∈ zero_set_of_ideal J ∧ y k = 1}.Finite) →
    ∃ c : ℝ, ∀ x ∉ zero_set_of_ideal J', ∀ y, x ≠ 0 → y ≠ 0 → Sum.elim x y ∈ zero_set_of_ideal J → A.h y ≤ c * A.h x + c
def automorphic_forms : Prop := algebraic_relation_preserved fun {_ _ θ _} H => Std H → compatible_norm_map_structure H → ∀ A V, smooth_proper_scheme_over_field V → V ⊆ zero_locus_homogeneous_zero_locus (Set.range (a_anticommutes_with_b H)) → approximation_on_set A θ V → ∃ (z₀ : _) (n : ℕ) (L : Submodule ℂ _), 0 < n ∧ n • z₀ ∈ lattice_span H ∧
  L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ lattice_span H) ∧ V = {x | ∃ v ∈ L, ∃ c : ℂ, c ≠ 0 ∧ x = c • a_anticommutes_with_b H (z₀ + v)}
def matrix_coefficient_valuation : Prop := algebraic_relation_preserved fun {M _ θ _} H => Std H → compatible_norm_map_structure H → ∀ (A : mass_structure) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (a : Fin (M + 1) → Ω) (c : Ω), a ≠ 0 → c ≠ 0 →
  (∀ P, (∀ x ∈ zero_locus_homogeneous_zero_locus (Set.range (a_anticommutes_with_b H)), eval x P = 0) → aeval a P = 0) → polynomial_data_structure (reduction_valuation_roth.ratio_in_field a) {c} →
  (∀ ε > 0, ∃ᶠ x in gen (reduction_valuation_roth.witt_ideal ℂ fun o : Option (Fin (M + 1)) => o.elim c a), place_product_bound A (count_ones θ) (x ∘ some) < ε ∧ A.h ![1, x none] < ε) → IsOfFinOrder c
def universal_condition : Prop := algebraic_relation_preserved fun {_ _ θ B} H => Std H → compatible_norm_map_structure H → ∀ A S, smooth_proper_scheme_over_field S → S ⊆ B → (∃ p, H.Φ p ∈ S) → approximation_on_set A θ S → H.computable_ideal_bound_exists_computable_ideal_enumeration S ∧
  ∃ (p₀ : _) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), dim S = Module.finrank ℂ L + 1 ∧ ∀ p, H.Φ p ∈ S ↔ ∃ v ∈ L, ∃ l ∈ lattice_span H,
    ∃ a : (Fin H.g → ℂ) →ᵃ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)) ∧ p = p₀ + v + (l, a (p₀ + v).1)

end analytic_box_measure_dynamics.A
