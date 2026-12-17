module
public import Proofs.computable_nullstellensatz_approx
public import Proofs.effective_nullstellensatz_7
public import Proofs.bounded_kernel_lift_degree
public import Proofs.sparse_poly_ops
public import Proofs.multivar_poly_vanishing
public import Proofs.gaussian_theta_degree_bound
public import Proofs.cone_witt_existence

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

def nullstellensatz_degree_bound_gaussian_theta_transformations_3 (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (s : ℕ), V.bounded_size_condition s →
    ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def nullstellensatz_from_growth : Prop :=
  effective_nullstellensatz_over_field → ∀ G : ℕ → ℕ, bounded_height_framework.bounded_integral_presentation.bounded_ideal_membership_degree G →
    nullstellensatz_degree_bound_gaussian_theta_transformations_3 (fun s => G (2 * s) + 1) (fun s => G (2 * s) + (G (2 * s) + 1) * s)

def modular_coefficient_bound (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (s k : ℕ), V.bounded_size_condition s →
    ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2), A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p ι S), V.cone_good_point x →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (k₁ s k)) ∧
        V.dependent_discriminant_mod_p p ^ T s k * A = ∑ i, ∑ j, B i j * (V.kernel_eval_hom p i).coeff j

def modular_from_nullstellensatz : Prop :=
  ∀ T C : ℕ → ℕ, nullstellensatz_degree_bound_gaussian_theta_transformations_3 T C →
    modular_coefficient_bound (bound_T_k T) (bound_TC_k T C)
      (fun _ _ => 0)

def schmidt_subspace_bound_gaussian_theta_transformations_3 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (N k n : ℕ),
    V.bounded_size_condition N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, negation_vector (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → negation_vector M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
          P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ γ ∧
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p ι S), V.cone_good_point x →
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X u) * R)) →
      negation_vector (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def auxiliary_n_bound (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

def auxiliary_c_bound (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (auxiliary_n_bound T k₁ N) + 1) * (n + 1) + 1

def auxiliary_prime_bound (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (auxiliary_n_bound T k₁ N) (auxiliary_c_bound C₀ T k₁ N n) + auxiliary_c_bound C₀ T k₁ N n +
    p₀ N (N + 1) + p₁ (auxiliary_n_bound T k₁ N) + 2 * N + 2

def auxiliary_j_bound (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (auxiliary_prime_bound T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

def main_schmidt_subspace_theorem : Prop :=
  ∀ (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ),
    finite_type_bound_property B → modular_coefficient_bound T k₁ p₀ → effective_nullstellensatz_condition_gaussian_theta_transformations C₀ p₁ k' →
      schmidt_subspace_bound_gaussian_theta_transformations_3 (auxiliary_j_bound B T k₁ p₀ C₀ p₁ k')

def aux_bound_nwdl (g : ℕ) : ℕ := 2 ^ g + 2 * g

def diophantine_solution_existence : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.decomposition_data_ball_containment_transcendence ι) (g : ℕ), 𝒟.conditions g →
    ∃ V : implicit_function_data_gaussian_theta_transformations ι, V.bounded_size_condition (aux_bound_nwdl g) ∧ V.Δ = 𝒟.E ∧
      Ideal.span (Set.range V.eqn) = Ideal.span (Set.range 𝒟.rel)

def bounded_ideal_membership_property_gaussian_theta_transformations (tower_fixed_subgroup : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N : ℕ), bounded_integer_polynomial_family ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → ∀ z : ι → ℤ, (∀ j, eval z (ρ j) = 0) → eval z D ≠ 0 →
    ∃ V : implicit_function_data_gaussian_theta_transformations ι, V.bounded_size_condition (tower_fixed_subgroup N) ∧ (∀ i, eval z (V.eqn i) = 0) ∧ eval z V.Δ ≠ 0 ∧
      ∀ (R : Type) [CommRing R] (x : ι → R), (∀ i, aeval x (V.eqn i) = 0) →
        IsUnit (aeval x V.Δ) → (∀ j, aeval x (ρ j) = 0) ∧ IsUnit (aeval x D)

def quadratic_bound_gaussian_theta_transformations (N : ℕ) : ℕ := N * N + 2 * N + 2

def composite_bound_formula_gaussian_theta_transformations (G₁ G₂ T : ℕ → ℕ) (N : ℕ) : ℕ :=
  aux_bound_nwdl (G₁ (quadratic_bound_gaussian_theta_transformations N)) +
    G₂ ((T (aux_bound_nwdl (G₁ (quadratic_bound_gaussian_theta_transformations N))) * (N + 1) + 1) *
        (aux_bound_nwdl (G₁ (quadratic_bound_gaussian_theta_transformations N)) + 1) * (quadratic_bound_gaussian_theta_transformations N + 1) + 2) ^ N *
      2 ^ aux_bound_nwdl (G₁ (quadratic_bound_gaussian_theta_transformations N))

def bounded_ideal_membership_from_growth_gaussian_theta_transformations_2 : Prop :=
  ∀ (G₁ G₂ T C : ℕ → ℕ), bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.dual_differential_bound G₁ → diophantine_solution_existence →
    nullstellensatz_degree_bound_gaussian_theta_transformations_3 T C → bounded_height_framework.bounded_integral_presentation.rational_solvability_integral_bound G₂ →
      bounded_ideal_membership_property_gaussian_theta_transformations (composite_bound_formula_gaussian_theta_transformations G₁ G₂ T)

def iterated_bound_formula (tower_fixed_subgroup : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  J₀ (tower_fixed_subgroup N + N + 1) n + 8 * (tower_fixed_subgroup N + 1) ^ 2

def bounded_property_from_ideal_membership : Prop :=
  ∀ (tower_fixed_subgroup : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ), bounded_ideal_membership_property_gaussian_theta_transformations tower_fixed_subgroup → schmidt_subspace_bound_gaussian_theta_transformations_3 J₀ →
    p_adic_bound_property (iterated_bound_formula tower_fixed_subgroup J₀)


def nested_complexity_expression (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (partition_data : ℕ → ℕ → ℕ → ℕ → ℕ) (type_d : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  let N' := N + d
  let a := a₁ n + 1
  let b' := a' N' a
  let c := partition_data N' n a b' + 1
  let f := F N' a b'
  let k := 1 + a * N + b' + 2 + N + p₀ N' a + f + f * (f + 1)
  let j := J₀ (k + f) (64 * c * (n + 1)) + 4 * (n + 1) * b' * c + 1
  (c + 1) * (N' + 1) * (N' * j + type_d N' + 1)

def main_bounded_property : Prop :=
  ∀ (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (partition_data : ℕ → ℕ → ℕ → ℕ → ℕ) (type_d : ℕ → ℕ),
    p_adic_bound_property J₀ → equivalence_of_vanishing_prop → bounded_degree_bound_gaussian_theta_transformations F → root_factorization_over_alg_closed →
    witt_vector_existence_prop a' p₀ → witt_vector_evaluation_coincidence → witt_vector_nonvanishing_gaussian_theta_transformations_2 →
    cone_admissibility_from_vanishing_gaussian_theta_transformations_3 → height_bound_with_specialization a₁ partition_data → cone_bound_transfer_gaussian_theta_transformations →
    height_bound_property_gaussian_theta_transformations type_d → computable_bound_property_gaussian_theta_transformations (nested_complexity_expression J₀ F a' p₀ a₁ partition_data type_d)

def cone_existence_property_gaussian_theta_transformations_2 (G M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, ∃ b ≤ G (g + M), 𝒞.is_theta_compatible g M ∧ 𝒞.bounded_size_condition (G (g + M)) ∧
      𝒞.cone_witt_vector_condition g (g * dimension_formula_g g - 2) b fun _ => G (g + M)

def scaled_cone_bound (G F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n

def bounded_property_from_cone_gaussian_theta_transformations_3 : Prop :=
  ∀ (G M₀ F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ), cone_existence_property_gaussian_theta_transformations_2 G M₀ → computable_bound_property_gaussian_theta_transformations C →
    cone_frame_transfer F → spans_equal_under_embedding_gaussian_theta_transformations_2 →
      uniform_height_bound_fixed_g M₀ (scaled_cone_bound G F C)

end bounded_height_framework.gaussian_theta_transformations
