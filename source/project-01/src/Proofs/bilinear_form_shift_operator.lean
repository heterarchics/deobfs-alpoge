import Proofs.analytic_closure_props

noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def dense_predicate (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : Matrix ι ι ℤ, ∃ B : Matrix ι ι ℤ, int_matrix_to_rat_bilinear_form_shift_operator B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • int_matrix_to_rat_bilinear_form_shift_operator A - int_matrix_to_rat_bilinear_form_shift_operator B) * Y).trace = 0
def nondegenerate_set (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, (∀ y ∈ U, (x * y).trace = 0) → x = 0
def via_tendsto (U : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, (x * y).trace = 0}
def commutator_set (U U' : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, x * y - y * x ∈ U'}
def has_injective_code (J : Matrix ι ι ℝ) : Set (Matrix ι ι ℚ) := {x | J * rational_to_real_matrix x = rational_to_real_matrix x * J}
def Std (E : Matrix ι ι ℤ) : Prop := E * E = -1 ∧ ∀ i j, |E i j| ≤ 1
def mollified_bound {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R := blockDiagonal fun _ => A
def element_family_pullback_morphism {R : Type} (x : Matrix ι ι R) : ι × ι → R := fun p => x p.1 p.2
def power_sum_product_bound (θ : (ι → ℝ) → ℂ) (x : ι × ι → ℝ) : ℂ := ∏ j, θ fun i => x (i, j)
structure good_structure_bilinear_form_shift_operator (J : Matrix ι ι ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  mt : ∀ x, in_every_lie_subalgebra_containing_J J x → x ∈ C
  center_submodule : has_injective_code J = commutator_set C {0}
  nd : nondegenerate_set (C : Set (Matrix ι ι ℚ))
  least : ∃ W, IsLeast (dual_vector_structure (mollified_bound J) (evaluate_over_D (element_family_pullback_morphism (2 • (1 : Matrix ι ι ℤ))))) W ∧
    ∀ x, element_family_pullback_morphism x ∈ W ↔ x ∈ real_span_of_rat_set (C : Set (Matrix ι ι ℚ))

def norm_quotient_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (s : ℂ), s ≠ 0 → (relation_data_fast_growing_bounds_algebraic E J θ → relation_data_fast_growing_bounds_algebraic E J (s • θ)) ∧ (∀ g, four_theta_identity_degree_g g E θ → four_theta_identity_degree_g g E (s • θ)) ∧
  ∀ k Q, stabilizer_of_intermediate_field E θ k Q → stabilizer_of_intermediate_field E (s • θ) k Q

def ring_hom_valuation_descend : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (g : ℕ) (k : IntermediateField ℚ ℂ) (η : ℝ), relation_data_fast_growing_bounds_algebraic E J θ → four_theta_identity_degree_g g E θ → I ∈ k → 0 ≤ η →
  (∀ c, θ (pair_of_fin2 c) ∈ k ∧ IsIntegral ℤ (θ (pair_of_fin2 c)) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (θ (pair_of_fin2 c))‖ ≤ Real.exp η) →
  bounded_integral_family_bilinear_form_shift_operator k ((2 : ℂ) ^ g • θ) (η + g + Fintype.card ι)

def symmetric_maps_and_von_mangoldt_structure : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ),
  (∀ x y : Matrix ι ι ℝ, sigma_ratio (mollified_bound E) (element_family_pullback_morphism x) (element_family_pullback_morphism y) = (xᵀ * rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) * y).trace ∧ mollified_bound x *ᵥ element_family_pullback_morphism y = element_family_pullback_morphism (x * y)) ∧
  (hermitian_complex_structure E J → hermitian_complex_structure (mollified_bound E) (mollified_bound J)) ∧ (Std E → Std (mollified_bound E)) ∧ (relation_data_fast_growing_bounds_algebraic E J θ → relation_data_fast_growing_bounds_algebraic (mollified_bound E) (mollified_bound J) (power_sum_product_bound θ)) ∧
  (∀ k η, bounded_integral_family_bilinear_form_shift_operator k θ η → bounded_integral_family_bilinear_form_shift_operator k (power_sum_product_bound θ) (Fintype.card ι * η)) ∧
  ∀ N (σ : ℂ ≃+* ℂ) u, all_four_evals_vanish E θ N σ u → all_four_evals_vanish (mollified_bound E) (power_sum_product_bound θ) N σ (mollified_bound u)

def good_pair_condition_algebraic_independence_heights_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Submodule ℚ (Matrix ι ι ℚ)),
  via_tendsto (via_tendsto (U : Set (Matrix ι ι ℚ))) = U ∧ (∀ x, rational_to_real_matrix x ∈ real_span_of_rat_set (U : Set (Matrix ι ι ℚ)) ↔ x ∈ U) ∧
  ∀ Y, Y ∈ real_span_of_rat_set (U : Set (Matrix ι ι ℚ)) ↔ ∀ B ∈ via_tendsto (U : Set (Matrix ι ι ℚ)), (rational_to_real_matrix B * Y).trace = 0

def bounded_height_and_index : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → choice_admissibility (U : Set (Matrix ι ι ℚ)) X → choice_admissibility (via_tendsto (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (nondegenerate_set (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, dense_predicate (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)

def flattening_exists : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → choice_admissibility U X → choice_admissibility U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → choice_admissibility {x | anti_commuting_with_J E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), choice_admissibility (U : Set (Matrix ι ι ℚ)) X → choice_admissibility (U' : Set (Matrix ι ι ℚ)) X →
    choice_admissibility ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    choice_admissibility ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ choice_admissibility (commutator_set (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)

def kernel_sub : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
  (∀ T : Finset (Matrix ι ι ℤ), ∃ e : ℕ, 0 < e ∧ ∀ (N : ℤ) (A : Matrix ι ι ℤ), (∀ B ∈ T, e * N ∣ (B * A).trace) →
    ∃ A₀, (∀ B ∈ T, (B * A₀).trace = 0) ∧ approx_mod_integer N A A₀) ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (A : Matrix ι ι ℤ),
    (∀ N : ℕ, 0 < N → ∃ B, int_matrix_to_rat_bilinear_form_shift_operator B ∈ U ∧ approx_mod_integer N A B) → int_matrix_to_rat_bilinear_form_shift_operator A ∈ U

def lie_subalgebra_divisibility_bound_bilinear_form_shift_operator_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ))
  (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), closed_under_commutators (𝔫 : Set (Matrix ι ι ℚ)) → 0 < q → 0 < δ →
  (∀ u ∈ 𝒰, IsCoprime u.det q ∧ setwise_intertwiner_property (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, int_matrix_to_rat_bilinear_form_shift_operator x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, int_matrix_to_rat_bilinear_form_shift_operator x ∈ 𝔫 → (∀ y, int_matrix_to_rat_bilinear_form_shift_operator y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j

def weighted_finsupp_sum_def : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), hermitian_complex_structure E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, rational_to_real_matrix P *ᵥ x ∈ W) ∧ (∀ x ∈ W, rational_to_real_matrix P *ᵥ x = x) ∧
    (∀ x y, sigma_ratio E (rational_to_real_matrix P *ᵥ x) y = sigma_ratio E x (rational_to_real_matrix P *ᵥ y)) ∧ P ∈ has_injective_code J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c

def grid_pair : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ), hermitian_complex_structure E J → ∃ C, good_structure_bilinear_form_shift_operator J C

def lie_adjugation_intertwining : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), relation_data_fast_growing_bounds_algebraic E J θ → bounded_integral_family_bilinear_form_shift_operator k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  good_structure_bilinear_form_shift_operator J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → stabilizer_of_intermediate_field E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * int_matrix_to_rat_bilinear_form_shift_operator a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * int_matrix_to_rat_bilinear_form_shift_operator a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * w').trace = z

def weight_decomposition_proximity : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), hermitian_complex_structure E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → good_structure_bilinear_form_shift_operator J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * y).trace = (xᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (int_matrix_to_rat_bilinear_form_shift_operator z) = int_matrix_to_rat_bilinear_form_shift_operator z') ∧
    ∀ (N : ℤ) u, commuting_intertwiner_property J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (int_matrix_to_rat_bilinear_form_shift_operator u) = int_matrix_to_rat_bilinear_form_shift_operator (u + N • m)

def valuation_integrality_spectral : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), relation_data_fast_growing_bounds_algebraic E J θ → bounded_integral_family_bilinear_form_shift_operator k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  closed_under_commutators (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, in_every_lie_subalgebra_containing_J J x) → dense_predicate (𝔫 : Set (Matrix ι ι ℚ)) q →
  stabilizer_of_intermediate_field E θ k (fun N u => commuting_intertwiner_property J N u ∧ setwise_intertwiner_property (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  choice_admissibility (has_injective_code J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, dense_predicate (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

def ackermann_13 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 4 • y) → ∀ x, ρ x = x

def weighted_summable_submodule : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (κ : Type) [Fintype κ] (x : κ → ℂ)
  (S : Finset (κ → ℂ)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S) →
  ∃ k' : IntermediateField ℚ ℂ, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * S.card ∧ ∀ i, x i ∈ k'

def zmod_two : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (x : ℂ) (η : ℝ), x ∈ k → x ≠ 0 → 0 ≤ η →
  IsIntegral ℤ x → (∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ Real.exp η) → Real.exp (-(Module.finrank ℚ k * η)) ≤ ‖x‖

def uniform_scaling_bound : Prop := ∀ (L : Type) [Field L] [NumberField L] (κ : Type) [Fintype κ] (y : κ → L), y ≠ 0 →
  ∃ s : L, s ≠ 0 ∧ ∀ i, IsIntegral ℤ (s * y i) ∧ ∀ φ : L →+* ℂ, ‖φ (s * y i)‖ ≤ Real.exp (Height.logHeight y)

end bilinear_form_shift_operator
