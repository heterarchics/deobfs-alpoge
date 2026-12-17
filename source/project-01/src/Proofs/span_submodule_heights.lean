import Proofs.abelian_variety_heights
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights
open Module Matrix
open Fintype (card)
section feasible_set_def
variable {ι κ T Z : Type}
def span_submodule_def (e : ℕ) (y : Z → ι → Q) : Submodule Q (Z → Q) := .span Q (Set.range fun w z => product_powers e (y z) w)
def rank_in_subset (e : ℕ) (y : Z → ι → Q) (S : Set Z) : ℕ := finrank Q (span_submodule_def e fun z : S => y z)
def off_diag_param (x : T → ι → Q) (s : Q ≃+* Q) (p : T × T) : ι × ι → Q := to_function (x p.1) (s ∘ x p.2)
def is_eigenform_under_fixing_subgroup {r : ℕ} (v : galois_representation_structure_sigma_decomposition_and_lattice) (A : Matrix (Fin r) (Fin r) Q) : ℝ := ∑ i, Real.log (valuation_subring_not_mem_iff v (A i)) - Real.log (v A.det)
def Ab (p : ℕ) (v : galois_representation_structure_sigma_decomposition_and_lattice) : Prop := p.Prime ∧ IsNonarchimedean v ∧ v p = (p : ℝ)⁻¹
def relation_data_fast_growing_bounds_algebraic (k : irreducible_bounded_degree) (s : Q ≃+* Q) (Ω : ℝ) : Prop := ∃ P : Finset ℕ, Ω ≤ ∑ p ∈ P, Real.log p ∧ ∀ p ∈ P, ∃ (v : galois_representation_structure_sigma_decomposition_and_lattice) (s' : Q ≃+* Q), Ab p v ∧
  (∀ z, v z ≤ 1 → v (s' z - z) < 1) ∧ ∀ z ∈ k, s' z = s z
variable [Fintype ι] [Fintype κ]
def orthogonal_complement_set (e : ℕ) (y : Z → ι → Q) (S : Set Z) : Set Z := {b | ∀ p : tangent_space_structure e ι, (∀ a ∈ S, p ⬝ᵥ product_powers e (y a) = 0) → p ⬝ᵥ product_powers e (y b) = 0}
variable [AddCommGroup T]
omit [Fintype ι] in
def row (y : T → ι → Q) (n a b : ℕ) (z : T) := to_function (product_powers a (y (n • z))) (product_powers b (y z))
omit [Fintype ι] in
def rank_approximation_property (y : T → ι → Q) (C : ℕ) : Prop := ∀ ν a b, C * 4 ^ ν ≤ b → ∃ c : T → Q, (∀ z, c z ≠ 0) ∧
  Submodule.span Q (Set.range fun J z => c z * row y (2 ^ ν) a b z J) = span_submodule_def (a * 4 ^ ν + b) y
def bound_sum_involving_T6 (S : Set T) (b : T) : Set (T × T) := (fun a => (a, a + b)) '' S
def henselian_fiber_existence (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∀ b, (0, b) ∈ epsilon_closure (off_diag_param x s) (bound_sum_involving_T6 Γ 0) → IsOfFinAddOrder b → b = 0
omit [AddCommGroup T] in
def matrix_linearization_on_set (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∃ M : Matrix ι ι Q, ∀ a ∈ Γ, sieve_parameter_conditions (s ∘ x a) (M *ᵥ x a)
def bounded_torsion_finiteness (x : T → ι → Q) (R : ℕ) : Prop := (∀ K : AddSubgroup T, epsilon_closure x K ⊆ K → (∀ b ∈ K, 2 • b = 0 → b = 0) → (K : Set T).Finite) ∧
  ∀ l : ℕ, 0 < l → {b : T | l • b = 0}.encard ≤ (l ^ R : ℕ)
def cost_structure (k : irreducible_bounded_degree) (x : T → ι → Q) (S : Set T) (t U : ℝ) : Prop :=
  0 ≤ t ∧ 1 ≤ U ∧ (∀ a ∈ S, CompatibleResidueMapClass k (x a) ∧ quadratic_limit_function (ht ∘ x) a ≤ t) ∧ ∀ a, ht (x a) ≤ quadratic_limit_function (ht ∘ x) a + U
end feasible_set_def

def log_determinant_comparison_inequality : Prop := ∀ (v : galois_representation_structure_sigma_decomposition_and_lattice) (r r' : ℕ) (A A' : Matrix (Fin r) (Fin r) Q) (S T : Matrix (Fin r) (Fin r') Q) (l l' : Fin r → Q) (α α' : ℝ),
  A.det ≠ 0 → A'.det ≠ 0 → Function.Injective T.mulVec → (∀ i, l i ≠ 0) → A * S = diagonal l * A * T → A' * S = diagonal l' * A' * T →
  0 < α → (∀ I : Finset (Fin r), I.card = r' → α ≤ ∏ i ∈ I, v (l i) ∧ ∏ i ∈ I, v (l' i) ≤ α') →
    Real.log α - Real.log α' ≤ is_eigenform_under_fixing_subgroup v A + is_eigenform_under_fixing_subgroup v A' + 2 * Real.log (wt v (r ^ (2 * r)))
def uniform_height_bound_over_valuations_theta_abelian_variety_heights : Prop := ∀ (F : irreducible_bounded_degree) (r D : ℕ) (A : Matrix (Fin r) (Fin r) Q), FiniteDimensional ℚ F → finrank ℚ F ≤ D → A.det ≠ 0 →
  (∀ i, CompatibleResidueMapClass F (A i)) → (∀ (P : Finset ℕ) (v : ℕ → galois_representation_structure_sigma_decomposition_and_lattice), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, is_eigenform_under_fixing_subgroup (v p) A ≤ D * (∑ i, ht (A i) + r * Real.log r)) ∧
    ∀ (φ : Q →+* ℂ) (v : galois_representation_structure_sigma_decomposition_and_lattice), (∀ z, v z = ‖φ z‖) → is_eigenform_under_fixing_subgroup v A ≤ D * (∑ i, ht (A i) + r * Real.log r)
def interpolation_basis_existence : Prop := ∀ (Z J : Type) [Fintype J] (f : J → Z → Q) (A B : Set Z),
  (∀ p : J → Q, (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0) → ∃ (r : ℕ) (j : Fin r → J) (z z' : Fin r → Z),
    r = finrank Q (Submodule.span Q (Set.range fun j (b : B) => f j b)) ∧ (∀ i, z i ∈ A ∧ z' i ∈ B) ∧
    (of fun i l => f (j l) (z i)).det ≠ 0 ∧ (of fun i l => f (j l) (z' i)).det ≠ 0 ∧
    ∀ g ∈ Submodule.span Q (Set.range f), ∃ c : Fin r → Q, ∀ w ∈ A ∪ B, g w = ∑ l, c l * f (j l) w
def rank_growth_pigeonhole : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (k₀ m N J : ℕ), (∀ z, y z ≠ 0) → S.Nonempty →
  (∀ e, 0 < rank_in_subset e y S ∧ rank_in_subset e y S ≤ rank_in_subset (e + 1) y S ∧ rank_in_subset e y S ≤ (e + 1) ^ card ι) ∧
    (0 < N → (k₀ + J * N * m + 1) ^ card ι < 2 ^ J → ∃ i < J * N, N * rank_in_subset (k₀ + i * m + m) y S ≤ (N + 1) * rank_in_subset (k₀ + i * m) y S)
def valuation_determinant_lower_bound : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (p : ℕ) (v : galois_representation_structure_sigma_decomposition_and_lattice) (r k a t : ℕ) (g : Fin r → Z → Q)
  (z z' : Fin r → Z) (P P' : Z → Fin 2 → Q) (ϖ : Q) (I : Finset (Fin r)), Ab p v → (∀ w, y w ≠ 0) → (∀ i, z i ∈ S ∧ z' i ∈ S) →
  (of fun i l => g l (z i)).det ≠ 0 → (of fun i l => g l (z' i)).det ≠ 0 →
  (∀ f ∈ span_submodule_def (k + a * t) y, ∃ c : Fin r → Q, ∀ w ∈ S, f w = ∑ l, c l * g l w) → (∀ i j, (fun w => P w i * P' w j) ∈ span_submodule_def t y) →
  ϖ ≠ 0 → v ϖ < 1 → (∀ i, v (P (z' i) 0 * P' (z' i) 1 - P (z' i) 1 * P' (z' i) 0) ≤ v ϖ * (valuation_subring_not_mem_iff v (P (z' i)) * valuation_subring_not_mem_iff v (P' (z' i)))) →
  (∀ i ∈ I, P (z i) ≠ 0 ∧ P' (z i) ≠ 0 ∧ ¬ approx_mod_integer v (P (z i)) (P' (z i))) →
    a * ((I.card : ℝ) + rank_in_subset k y S - r) * -Real.log (v ϖ) ≤ is_eigenform_under_fixing_subgroup v (of fun i l => g l (z i)) + is_eigenform_under_fixing_subgroup v (of fun i l => g l (z' i))
def reduction_valuation_descent : Prop := ∀ (k : irreducible_bounded_degree) (D : ℕ), FiniteDimensional ℚ k → finrank ℚ k ≤ D → (∀ p v, Ab p v →
  (∀ z ∈ k, v z < 1 → v z ^ D ≤ (p : ℝ)⁻¹) ∧ ∃ π ∈ k, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ k, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n) ∧
    ∀ z ∈ k, z ≠ 0 → ∀ (P : Finset ℕ) (v : ℕ → galois_representation_structure_sigma_decomposition_and_lattice), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, |Real.log (v p z)| ≤ 2 * D * ht ![1, z]
def subfield_existence_discriminant_bound : Prop := ∀ (k : irreducible_bounded_degree) (Ω : ℝ), FiniteDimensional ℚ k → 0 ≤ Ω → ∃ (k₁ : irreducible_bounded_degree) (_ : NumberField k₁), k₁ ≤ k ∧
  (∀ z ∈ k, (∀ s, relation_data_fast_growing_bounds_algebraic k s Ω → s z = z) → z ∈ k₁) ∧ Real.log |(NumberField.discr k₁ : ℝ)| ≤ 2 * finrank ℚ k ^ 3 * Ω
def base_case_zero_polys : Prop := ∀ (ι Z : Type) [Fintype ι] (x : Z → ι → Q) (β e : ℕ) (K : Set Z), (∀ a, x a ≠ 0) → (∀ a b, sieve_parameter_conditions (x a) (x b) → a = b) →
  main_sieve_estimate β x → orthogonal_complement_set e x K ⊆ K → K.Finite → K.encard ≤ ((e + β + 2) ^ (2 ^ card ι) : ℕ)
def main_height_theorem_statement : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L s, additive_characteroid_structure x L →
  (∃ L', additive_characteroid_structure (off_diag_param x s) L') ∧ ∀ C, rank_approximation_property x C → rank_approximation_property (off_diag_param x s) C
def reduction_condition_transcendence_bounded_freeness : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (y : T → ι → Q) L (Γ : AddSubgroup T) e, additive_characteroid_structure y L →
  ∃ H : AddSubgroup T, Γ ≤ H ∧ orthogonal_complement_set (4 * e) y H ⊆ H ∧ ∀ g ∈ H, ∀ n ≤ e, orthogonal_complement_set n y ((· + g) '' Γ) = orthogonal_complement_set n y Γ
def primitive_root_matrix_factorization : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (k : irreducible_bounded_degree) (l : ℕ) (b : T) (h_q_4 : Q), additive_characteroid_structure x L →
  (∀ a a', sieve_parameter_conditions (x a) (x a') → a = a') → l.Prime → b ≠ 0 → l • b = 0 → IsPrimitiveRoot h_q_4 l → h_q_4 ∈ k → (∀ i, closure_under_ops_analytic_closure_operations k (L i)) → CompatibleResidueMapClass k (x b) →
    ∃ (n : ℕ) (P : Fin n → Matrix (Fin 2) (Fin (2 * l) → ι) Q), n ≤ (l * card ι + 1) ^ 3 ∧ (∀ j i, closure_under_ops_analytic_closure_operations k (P j i)) ∧ ∀ a, ∃ (j : Fin n) (c ζ : Q),
      c ≠ 0 ∧ IsPrimitiveRoot ζ l ∧ sieve_parameter_conditions (P j *ᵥ product_powers _ (x a)) ![1, c] ∧ sieve_parameter_conditions (P j *ᵥ product_powers _ (x (a + b))) ![1, ζ * c] ∧
      ∀ U : ℝ, (∀ m : ℕ, ht (x (a + m • b)) ≤ U) → ht ![1, c] ≤ l * (U + (l * card ι + 1) ^ 2)

def property_via_theta_abelian_variety_heights : Prop := induction_on_setup fun _ R _ x _ => rank_approximation_property x (iterated_power_tower_bounded_height_finiteness 2 R)
def torus_fourier_theta_series : Prop := induction_on_setup fun {_ T _} _ _ _ k _ _ x _ => ∀ γ : Q ≃+* Q, (∀ z ∈ k, γ z = z) → ∃ ρ : T ≃+ T, ∀ a, sieve_parameter_conditions (x (ρ a)) (γ ∘ x a)
def torsion_vanishing_criterion : Prop := induction_on_setup fun k R _ x _ => ∀ (k' : irreducible_bounded_degree) s (l Z : ℕ) b (ζ : Q) S t U, k ≤ k' → FiniteDimensional ℚ k' → finrank ℚ k' + l ≤ Z →
  cost_structure k' x S t U → Z ^ iterated_power_tower_bounded_height_finiteness 4 R * (t + 1) ≤ U → relation_data_fast_growing_bounds_algebraic k' s (U / Z) → l.Prime → l • b = 0 → IsPrimitiveRoot ζ l → ζ ∈ k' → CompatibleResidueMapClass k' (x b) →
  (∀ n ≤ Z ^ iterated_power_tower_bounded_height_finiteness 3 R, orthogonal_complement_set n (off_diag_param x s) (bound_sum_involving_T6 (AddSubgroup.closure S) b) = orthogonal_complement_set n (off_diag_param x s) (bound_sum_involving_T6 (AddSubgroup.closure S) 0)) → b = 0
def subgroup_is_special : Prop := induction_on_setup fun k R _ x _ => ∀ s (Z : ℕ) S t U, bounded_torsion_finiteness x R → finrank ℚ k + 1 ≤ Z → cost_structure k x S t U → Z ^ iterated_power_tower_bounded_height_finiteness 6 R * (t + 1) ≤ U →
  relation_data_fast_growing_bounds_algebraic k s (U / Z) → henselian_fiber_existence x s (AddSubgroup.closure S)
def basis_change_with_height_control : Prop := induction_on_setup fun {ι _ _} _ _ _ k R _ x _ => ∀ S t U, cost_structure k x S t U → (∀ b, b ∈ epsilon_closure x (AddSubgroup.closure S)) →
  ∃ g : (ι → Q) ≃ₗ[Q] ι → Q, (∀ y, ht (g y) ≤ ht y + iterated_power_tower_bounded_height_finiteness 1 R * (t + U)) ∧ (∃ C, ∀ y, ht y ≤ ht (g y) + C) ∧ ∀ k₁ : irreducible_bounded_degree,
    (∀ z ∈ k, (∀ s, matrix_linearization_on_set x s (AddSubgroup.closure S) → s z = z) → z ∈ k₁) → ∀ a ∈ AddSubgroup.closure S, CompatibleResidueMapClass k₁ (g (x a))
def matrix_relation_for_doubled_vectors : Prop := induction_on_setup fun {ι _ _} _ _ _ _ R β x ξ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : irreducible_bounded_degree) Y (H : ℝ), (∀ b, b ∈ orthogonal_complement_set (2 * R) x Y) →
  (∀ a ∈ Y, ∀ m ∈ ({1, 2} : Set ℕ), CompatibleResidueMapClass k₁ (g (x (m • a))) ∧ ht (g (x (m • a))) ≤ H) → galois_descent_data_galois_descent_framework β ξ (iterated_power_tower_bounded_height_finiteness 2 R * (H + 1)) ∧
    ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, closure_under_ops_analytic_closure_operations k₁ (F i)) ∧ ∀ a, sieve_parameter_conditions (F *ᵥ product_powers 4 (g (x a))) (g (x (2 • a)))
def dimension_height_lower_bound : Prop := induction_on_setup fun k R _ x _ => ∀ (Z : ℕ) S t U, cost_structure k x S t U → finrank ℚ k + U ≤ Z → (∀ b, b ∈ epsilon_closure x (AddSubgroup.closure S)) →
  1 ≤ Z ^ iterated_power_tower_bounded_height_finiteness 4 R * t
def height_reduction_via_matrix : Prop := induction_on_setup fun {ι _ _} _ _ _ _ R _ x _ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : irreducible_bounded_degree) [NumberField k₁] (F : Matrix ι (Fin 4 → ι) Q)
  (κ : ℕ) (ω : ℝ), R ≤ κ → (∀ i, closure_under_ops_analytic_closure_operations k₁ (F i)) → (∀ a, sieve_parameter_conditions (F *ᵥ product_powers 4 (g (x a))) (g (x (2 • a)))) →
  finrank ℚ k₁ + Real.log |(NumberField.discr k₁ : ℝ)| ≤ ω →
  (∀ b, b ∈ orthogonal_complement_set (ack 7 κ) x {a | CompatibleResidueMapClass k₁ (g (x a)) ∧ (ack 7 κ : ℕ) * quadratic_limit_function (ht ∘ x) a ≤ ω}) →
  (∀ a, quadratic_limit_function (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * ((ack 7 κ : ℕ) * ω)) → ∃ g' : (ι → Q) ≃ₗ[Q] ι → Q,
    ∀ a, CompatibleResidueMapClass k₁ (g (x a)) → quadratic_limit_function (ht ∘ x) a ≤ ω → ht (g' (x a)) ≤ (ack 7 κ : ℕ) * ω / κ
def integrality_and_height_lower_bound : Prop := induction_on_setup fun k R _ x ξ => ∀ (d : ℕ) S (t : ℝ), finrank ℚ k ≤ d → 0 ≤ t → bounded_torsion_finiteness x R →
  (∀ a ∈ S, CompatibleResidueMapClass k (x a) ∧ quadratic_limit_function (ht ∘ x) a ≤ t) → (∀ b, b ∈ epsilon_closure x (AddSubgroup.closure S)) →
  (∀ s, henselian_fiber_existence x s (AddSubgroup.closure S) → matrix_linearization_on_set x s (AddSubgroup.closure S)) →
    1 ≤ (2 * d) ^ ack 8 R * t ∧ poly_ring_galois_valuation_descent ξ ((2 * d) ^ ack 8 R * t)

end theta_abelian_variety_heights
