import Proofs.adelic_cover_integral_basis

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.W
open Matrix Complex
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

def bounded_integral_element_conjecture_hypothesis_coercions (B : ℝ) (d : ℂ) : Prop := IsIntegral ℤ d ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
def structure_ambient_group_axioms {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, IsIntegral ℤ ((P.coeff m).coeff μ)) ∧
    (∀ y ∈ X, P.eval₂ (MvPolynomial.eval (b y)) (a y) = 0) ∧ ∀ (σ : ℂ ≃+* ℂ) x t,
      P.eval₂ (MvPolynomial.eval₂Hom σ.toRingHom x) t = 0 → ‖t‖ ≤ Real.exp B * ‖x‖ ^ k
def integrality_conditions_main {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (y : vec_2 n ℝ) : vec_2 m ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def denominators_bounded_by {m n : ℕ} (N : ℕ) (α : Matrix (Fin m) (Fin n) ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (α i j).den ∣ q
def theta_functoriality (D₀ D : data_bundle_almost_complex_lattice_automorphic) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (N X : ℕ) : Prop := denominators_bounded_by N ι ∧ ι.rank = D₀.n ∧
  (∀ x, ι * ad D₀.L ℚ x = ad D.L ℚ (ι *ᵥ x) * ι) ∧ (∀ y ∈ D₀.X, integrality_conditions_main ι y ∈ D.X) ∧ |(transpose_relation D.L ℤ).det| ≤ X ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : sq_matrix D.n ℚ) (x : vec_2 D₀.n ℚ), (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}
def over_morphism_component_properties {m : ℕ} (A : sq_matrix m ℚ) : sq_matrix m ℝ := A.map (Rat.cast : ℚ → ℝ)
def commutant_of_lie_element (D : data_bundle_almost_complex_lattice_automorphic) : Set (sq_matrix D.n ℚ) := {ω | ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω}
structure Pair (D : data_bundle_almost_complex_lattice_automorphic) (m : ℕ) (ρ : Fin D.n → sq_matrix m ℚ) (ψ a : sq_matrix m ℚ) (z : sq_matrix m ℝ) (t : Fin 2 → sq_matrix D.n ℚ)
    (e : Fin 2 → sq_matrix m ℚ) : Prop where
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (D.L.c i k j : ℚ) • ρ k ∧ (ρ i)ᵀ * ψ + ψ * ρ i = 0 ∧ a * ρ i = ρ i * a
  cm : ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * over_morphism_component_properties ψ + over_morphism_component_properties ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {over_morphism_component_properties a} ∧ ∃ ω ∈ commutant_of_lie_element D, (∀ i, ∑ k, ω k i • ρ k = a * a * ρ i) ∧ commutant_of_lie_element D ⊆ Algebra.adjoin ℚ {ω}
  inv : ∀ i, D.matroid_isomorphism D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ commutant_of_lie_element D, ω * t i = t i * ω) ∧ e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧
    a * e i = e i * a ∧ ∀ x, t i *ᵥ x = x ↔ (∑ k, x k • ρ k) * e i = e i * ∑ k, x k • ρ k
  two : ∀ i, ∀ y ∈ D.X, integrality_conditions_main (t i) y = y → ((2 : ℝ) • ∑ k, y k • over_morphism_component_properties (ρ k) + z) ^ 2 * over_morphism_component_properties (e i) = -over_morphism_component_properties (e i) ∧
    ∀ v, over_morphism_component_properties (e i) *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (over_morphism_component_properties ψ * ((2 : ℝ) • ∑ k, y k • over_morphism_component_properties (ρ k) + z)) *ᵥ v
  prop : ∃ q : ℝ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, integrality_conditions_main (t i) y = y → ∀ v ∈ D.pp y, integrality_conditions_main (t i) v = v →
    ((∑ k, v k • over_morphism_component_properties (ρ k)) ^ 2 * over_morphism_component_properties (e i)).trace = q * (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v)
  cross : (e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree ∧ ∃ y ∈ D.X,
    (∀ i, integrality_conditions_main (t i) y = y) ∧ ∀ v ∈ D.pp y, (∀ i, integrality_conditions_main (t i) v = -v) → v = 0
def exists_good_decomposition_basis_existence_decomposition (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∃ m ρ ψ a z t e, Pair D m ρ ψ a z t e
def irreducibility_and_nonzero (D : data_bundle_almost_complex_lattice_automorphic) : Prop := D.y₀ ≠ 0 ∧ ∀ U : nat_le_mul_class D.n, (∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤
def all_decomposable : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, irreducibility_and_nonzero D → ∃ D₀ ι X, irreducibility_and_nonzero D₀ ∧ theta_functoriality D D₀ ι 1 X ∧ exists_good_decomposition_basis_existence_decomposition D₀
def section_data (D : data_bundle_almost_complex_lattice_automorphic) (Z : ℕ) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ a, a ≠ 0 → 1 ≤ Z * (int_to_rat_coe (cast_vec_int_to_rat a) ⬝ᵥ D.real_quadratic_operator y *ᵥ int_to_rat_coe (cast_vec_int_to_rat a))
def bounded_element_approximation (D₀ : data_bundle_almost_complex_lattice_automorphic) : Prop := ∀ n, ∃ c : ℕ, ∀ D ι X, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → ∀ Z y, section_data D Z y →
  ∃ α N, D.matroid_isomorphism D α ∧ denominators_bounded_by N α ∧ N ≤ (X + Z + 2) ^ c ∧
    Z * ((integrality_conditions_main α (integrality_conditions_main ι D₀.y₀) - y) ⬝ᵥ D.real_quadratic_operator y *ᵥ (integrality_conditions_main α (integrality_conditions_main ι D₀.y₀) - y)) ≤ 1
def refined_local_solution_data (D : data_bundle_almost_complex_lattice_automorphic) {κ : Type} [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) (Ξ : Finset (vec_2 D.n ℝ)) (B : ℝ)
    (s : vec_2 D.n ℝ → Fin (good_dim D.L D.y₀ + 1) → ℂ) (𝔇 : MvPolynomial (Fin (good_dim D.L D.y₀ + 1)) ℂ) : Prop :=
  (∃ A : Matrix _ κ ℤ, (∀ i j, |(A i j : ℝ)| ≤ Real.exp B) ∧ ∀ y, s y = A.map (Int.cast : ℤ → ℂ) *ᵥ θ y) ∧
  (∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions B d ∧ ∀ i, structure_ambient_group_axioms D.X B 1 (fun y => d * θ y i) s) ∧ (𝔇.totalDegree : ℝ) ≤ B ∧
  𝔇.IsHomogeneous 𝔇.totalDegree ∧ (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions B (𝔇.coeff μ)) ∧ (∀ y ∈ Ξ, MvPolynomial.eval (s y) 𝔇 ≠ 0) ∧
  IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) {x | MvPolynomial.eval x 𝔇 ≠ 0}
def paired_relation_structure {A κ κ' : Type} [Fintype κ] [Fintype κ'] (X : Set A) (B : ℝ) (d : ℂ) (w w' : ℕ) (a : A → κ → ℂ) (b : A → κ' → ℂ) :
    Prop := (∀ i, structure_ambient_group_axioms X B w' (fun y => d * a y i ^ w) b) ∧ ∀ i, structure_ambient_group_axioms X B w (fun y => d * b y i ^ w') a
def definable_by_bounded_degree_polynomials (D : data_bundle_almost_complex_lattice_automorphic) (M w : ℕ) {κ κ' : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (z : vec_2 D.n ℝ → κ' → ℂ) : Prop := 0 < w ∧
  (∀ f, D.symplectic_change_of_basis M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
  ∃ (e : ℕ) (P : κ' → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
    (∃ y ∈ D.X, ∃ i, MvPolynomial.eval (θ y) (P i) ≠ 0) ∧
    ∀ y ∈ D.X, ∃ s : ℂ, (fun i => MvPolynomial.eval (θ y) (P i)) = s • z y
def parametric_transfer_property (S : zeta_measure_structure) : Prop := ∀ D₀, irreducibility_and_nonzero D₀ → exists_good_decomposition_basis_existence_decomposition D₀ → bounded_element_approximation D₀ → ∀ n, ∃ (c : ℕ) (r : data_bundle_almost_complex_lattice_automorphic → ℕ → ℕ)
  (z : ∀ D M, vec_2 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ definable_by_bounded_degree_polynomials D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, refined_local_solution_data D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', irreducibility_and_nonzero D' → theta_functoriality D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((X + Real.log N + 2) ^ c) d ∧ ∀ α, theta_functoriality D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.smooth_decay_condition j ∧ paired_relation_structure D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (integrality_conditions_main α y)) (z D' M')
abbrev matrix_entries_in_subring_factorization_bound_matrix_iterates (e κ : ℕ) := {ν : Fin e → Fin κ // ∑ i, (ν i : ℕ) < κ}
def norm_lower_bound_polynomial_coefficients : Prop := ∀ e, ∃ c : ℕ, ∀ κ, 2 ≤ κ → ∃ a : matrix_entries_in_subring_factorization_bound_matrix_iterates e κ → Fin e → ℂ, (∀ j i, ‖a j i‖ = 1) ∧ ∀ a' : matrix_entries_in_subring_factorization_bound_matrix_iterates e κ → Fin e → ℂ,
  (κ : ℝ) ^ c * ‖a' - a‖ ≤ 1 → ∀ p : matrix_entries_in_subring_factorization_bound_matrix_iterates e κ → ℂ, ‖p‖ ≤ κ ^ c * ‖fun j => ∑ ν, p ν * ∏ i, a' j i ^ (ν.1 i : ℕ)‖
def root_continuation_monodromy {A B ι : Type} [Fintype A] [Fintype B] (ρ : ℝ) (α : ι → (B → ℂ) → A → ℂ) (f : ι → (B → ℂ) → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (α i) (Metric.ball 0 100) ∧ DifferentiableOn ℂ (f i) (Metric.ball 0 100) ∧
    ∀ x ∈ Metric.ball 0 100, ‖α i x - α i 0‖ ≤ ρ ∧ ‖f i x‖ ≤ 1) ∧ ∀ a : A → ℂ, ‖a‖ ≤ 10 → ∃ i, ‖α i 0 - a‖ ≤ ρ
def jet_extension_local : Prop := ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C], ∃ c : ℕ, ∀ (κ : ℕ) (ρ : ℝ) (ι ι' : Type)
  (α : ι → (B ⊕ C → ℂ) → A → ℂ) f (β : ι' → (A ⊕ C → ℂ) → B → ℂ) f', c ≤ κ → 0 < ρ → (κ : ℝ) ^ c * ρ ≤ 1 →
  root_continuation_monodromy ρ α f → root_continuation_monodromy ρ β f' → (∀ i j, ‖α i 0‖ ≤ 11 → ‖β j 0‖ ≤ 11 → ∀ z : C → ℂ, ‖z‖ ≤ 1 → ∃ a b z', ‖z' - z‖ ≤ ρ ∧
    ‖a‖ ≤ 12 ∧ ‖b‖ ≤ 12 ∧ α i (Sum.elim b z') = a ∧ β j (Sum.elim a z') = b ∧ f i (Sum.elim b z') = f' j (Sum.elim a z')) →
  ∃ Φ : (A → ℂ) × (B → ℂ) × (C → ℂ) → ℂ, DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ (∀ p ∈ Metric.ball 0 1, ‖Φ p‖ ≤ κ ^ c) ∧
    ∀ a b z, ‖(a, b, z)‖ ≤ 1 / 8 → (∀ i, α i (Sum.elim b z) = a → ‖Φ (a, b, z) - f i (Sum.elim b z)‖ ≤ κ ^ c / 8 ^ κ) ∧
      ∀ j, β j (Sum.elim a z) = b → ‖Φ (a, b, z) - f' j (Sum.elim a z)‖ ≤ κ ^ c / 8 ^ κ
def derivation_galois_valuation_integrality : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (O : ValuationSubring L) [IsDiscreteValuationRing O] (δ : Derivation ℤ L L),
  (∀ a : K, δ (algebraMap K L a) / algebraMap K L a ∈ O) → ∀ f : L, Module.finrank K L * (δ f / f) ∈ O
def projections_sum_norm_bound : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : Fin 3 → H →L[ℂ] H)
  (Q : Fin 3 → Fin 3 → H →L[ℂ] H), (∀ i, IsStarProjection (P i)) → (∀ i j, i ≠ j → IsStarProjection (Q i j) ∧
    P i * Q i j = Q i j ∧ P j * Q i j = Q i j ∧ ‖P i * P j - Q i j‖ ≤ 1 / 4) → (∀ v, (∀ i, P i v = v) → v = 0) →
      ‖P 0 + P 1 + P 2‖ ≤ 5 / 2

end almost_complex_lattice_automorphic.W
