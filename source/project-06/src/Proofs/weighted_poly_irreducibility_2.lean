import Proofs.weighted_poly_irreducibility
import Proofs.irreducibility_degree_bounds
import Proofs.witt_poly_evaluation

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open D (complex_p_adic_instances witt_vector_generator_root_height_bounds_3_2 rename_to_fin3_fin2_root_height_bounds_3 defining_derivation nnreal_weighted_index homogeneous_eval_membership_relation eval_polynomial_at_pair uniform_degree_two witt_vector_constant_coeff index_pair_to_var rename_to_witt_poly witt_coeff_extraction_root_height_bounds_3)

def weight_vector_irreducibility_height_bounds_3 (a N : ℕ) : Fin 3 → ℕ := ![2 * N, 2 * N * a, 1]
def tag_of (ω : Fin 3 → ℕ) (p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * ω v.1

section
variable {K : Type} [Field K]
def hom (a N e : ℕ) (u : K[X][X]) : complex_p_adic_instances K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : complex_p_adic_instances K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
    MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i))
def eval_C0 (C0 : MvPolynomial (Fin 3) K) : K[X][X] := MvPolynomial.aeval ![C (X : K[X]), (X : K[X][X]), 1] C0
def lead (p n : ℕ) (v : Fin 3) : complex_p_adic_instances K :=
  MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (v, 1) - (n : complex_p_adic_instances K) * MvPolynomial.X (v, 0) ^ p * MvPolynomial.X (2, 1)
def combined_expression (p a N : ℕ) (q qs vanishing_of_t_entries : K[X][X]) : complex_p_adic_instances K :=
  hom a N (2 * N * arithmetic_expression_p_a_N p a N) q + hom a N (2 * N * arithmetic_expression_p_a_N p a N - p * (2 * N * a + 1)) qs * lead p (2 * N * a) 1 +
    hom a N (2 * N * arithmetic_expression_p_a_N p a N - p * (2 * N + 1)) vanishing_of_t_entries * lead p (2 * N) 0
def tree_eval_degree_bound (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : complex_p_adic_instances K :=
  ∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j (weighted_homogenization_irreducibility_height_bounds a N G) ^ p) * MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0
structure C0_conditions (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  hom : C0.IsWeightedHomogeneous (weight_vector_irreducibility_height_bounds_3 a N) (p * (2 * N * (a * N)))
  discriminant_of_z : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (weighted_homogenization_irreducibility_height_bounds a N G) ^ p * MvPolynomial.X j ^ (p - 1) -
    weighted_homogenization_irreducibility_height_bounds a N G ^ (p - 1) * MvPolynomial.pderiv j (weighted_homogenization_irreducibility_height_bounds a N G)
end

def coeff_eval_irreducibility_height_bounds (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (i : ℕ) : complex_p_adic_instances K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (weighted_homogenization_irreducibility_height_bounds a N G)).coeff i
def witt_eval_pair (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (computable_with_exp_bound K uniform_degree_two) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p uniform_degree_two K) (density_x a N G m0 q)

def permutation_agreement_data : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G : (WittVector p K)[X][X]),
  weighted_shape_condition a N G → ∃ C0, C0_conditions p a N (G.map (mapRingHom witt_vector_constant_coeff)) C0 ∧
    coeff_eval_irreducibility_height_bounds p K a N G 0 = rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a N (G.map (mapRingHom witt_vector_constant_coeff))) ∧ coeff_eval_irreducibility_height_bounds p K a N G 1 = tree_eval_degree_bound p a N (G.map (mapRingHom witt_vector_constant_coeff)) C0

def irreducible_factorization_statement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N l : ℕ) (G : K[X][X])
  (C0 : MvPolynomial (Fin 3) K), atlas_data_structure a N l G → Irreducible G → C0_conditions p a N G C0 →
  ∃ b, polynomial_system_hypotheses p a N G b (eval_C0 C0) (poly_resultant G (derivative G))

def homogeneity_and_nonvanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), polynomial_system_hypotheses p a N G b (eval_C0 C0) Δ → C0_conditions p a N G C0 →
  defining_derivation p K (tree_eval_degree_bound p a N G C0) = -(rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a N G) ^ (p - 1) * defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a N G))) ∧
  (defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a N G))).IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (2 * N * (a * (N - 1))) ∧
  (rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a N G)).IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (2 * N * (a * N)) ∧
  (tree_eval_degree_bound p a N G C0).IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (p * (2 * N * (a * N))) ∧
  ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a N G)) = 0 → ξ (2, 0) ≠ 0 →
    Δ.eval (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) ≠ 0 →
    eval_polynomial_at_pair G (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) = 0 ∧
      MvPolynomial.eval ξ (defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a N G))) ≠ 0

def ideal_membership_statement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), polynomial_system_hypotheses p a N G b (eval_C0 C0) Δ → C0_conditions p a N G C0 → 30 * a * N ^ 2 < p →
  ∀ q qs vanishing_of_t_entries ρ R R' : K[X][X], cost_structure p a N Δ (ceiling_quotient_formula p N : ℤ) R R' → nnreal_weighted_index a (D.arithmetic_expression_p_a_N p a N : ℕ) q →
    nnreal_weighted_index a ((D.arithmetic_expression_p_a_N p a N : ℤ) - (a + 1) * p) qs → nnreal_weighted_index a ((D.arithmetic_expression_p_a_N p a N : ℤ) - 2 * p) vanishing_of_t_entries →
    nnreal_weighted_index a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ → G ∣ C (Δ ^ p) * q - (R + eval_C0 C0 * ρ) →
    G ∣ C (Δ ^ p) * qs - derivative G ^ p * ρ → G ∣ C (Δ ^ p) * vanishing_of_t_entries - (R' + D.coeff_derivative_sum G ^ p * ρ) →
    (combined_expression p a N q qs vanishing_of_t_entries).IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (2 * N * arithmetic_expression_p_a_N p a N) ∧
    hom a N (2 * N * Δ.natDegree) (C Δ) ^ p * combined_expression p a N q qs vanishing_of_t_entries ∈
      Ideal.span {MvPolynomial.X (2, 0) ^ (2 * N * arithmetic_expression_p_a_N p a N + 2 * N * ceiling_quotient_formula p N), rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a N G), tree_eval_degree_bound p a N G C0} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a N G)) = 0 → MvPolynomial.eval ξ (tree_eval_degree_bound p a N G C0) = 0 →
      ξ (2, 0) ≠ 0 →
      eval_polynomial_at_pair R (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) +
        eval_polynomial_at_pair R' (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) *
          (MvPolynomial.eval ξ (lead p (2 * N) 0) / ξ (2, 0) ^ (p * (2 * N + 1))) ≠ 0 →
      MvPolynomial.eval ξ (combined_expression p a N q qs vanishing_of_t_entries) ≠ 0

def weighted_homogenization_map : Prop := ∀ (p : ℕ) (K : Type) [Field K] (a N T δ n : ℕ) (Δ : K[X]), Δ ≠ 0 → Δ.natDegree ≤ δ →
  (hom a N (2 * N * Δ.natDegree) (C Δ)).IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (2 * N * Δ.natDegree) ∧
  ∃ α β : complex_p_adic_instances K, MvPolynomial.X (0, 0) ^ (T * δ + n) =
      α * hom a N (2 * N * Δ.natDegree) (C Δ) ^ T + β * MvPolynomial.X (2, 0) ^ (2 * N * n) ∧
    α.IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (2 * N * (T * δ + n - T * Δ.natDegree)) ∧
    β.IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (2 * N * (T * δ))

def derivation_weighted_homogeneity : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ω : Fin 3 → ℕ) (eg D κ δ T e : ℕ)
  (kronecker_delta_index period_matrix_col0 Q schmidt_subspace_conditions : complex_p_adic_instances K), ω 2 = 1 → defining_derivation p K kronecker_delta_index ≠ 0 → defining_derivation p K period_matrix_col0 = -(kronecker_delta_index ^ (p - 1) * defining_derivation p K kronecker_delta_index) →
  (defining_derivation p K kronecker_delta_index).IsWeightedHomogeneous (tag_of ω p) eg → kronecker_delta_index.IsWeightedHomogeneous (tag_of ω p) (eg + ω 1) →
  period_matrix_col0.IsWeightedHomogeneous (tag_of ω p) (p * (eg + ω 1)) → Q.IsWeightedHomogeneous (tag_of ω p) D →
  schmidt_subspace_conditions.IsWeightedHomogeneous (tag_of ω p) δ → schmidt_subspace_conditions ^ p * Q ∈ Ideal.span {MvPolynomial.X (2, 0) ^ (D + κ), kronecker_delta_index, period_matrix_col0} →
  e ≤ T * (D + κ) →
  ∃ P A schwarz_lemma_monotonicity weighted_finsupp_sum_def : complex_p_adic_instances K, P.IsWeightedHomogeneous (tag_of ω p) (T * D + 2 * p * eg) ∧
    (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ kronecker_delta_index = 0 →
      MvPolynomial.eval ξ P = MvPolynomial.eval ξ (defining_derivation p K kronecker_delta_index) ^ (2 * p) * MvPolynomial.eval ξ Q ^ T) ∧
    schmidt_subspace_conditions ^ (p * T) * P = A * MvPolynomial.X (2, 0) ^ e + schwarz_lemma_monotonicity * kronecker_delta_index ^ p + weighted_finsupp_sum_def * period_matrix_col0 ∧
    A.IsWeightedHomogeneous (tag_of ω p) (p * T * δ + (T * D + 2 * p * eg) - e) ∧
    schwarz_lemma_monotonicity.IsWeightedHomogeneous (tag_of ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1)) ∧
    weighted_finsupp_sum_def.IsWeightedHomogeneous (tag_of ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1))

def frobenius_ghost_witt_identities : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (r : Fin 2 → WittVector p (computable_with_exp_bound K uniform_degree_two)) (m : K) (P A schwarz_lemma_monotonicity weighted_finsupp_sum_def : computable_with_exp_bound K uniform_degree_two) (e n c k : ℕ), m ≠ 0 →
  (r 1).coeff 0 = MvPolynomial.C m -
    (MvPolynomial.X (index_pair_to_var 3 0) * MvPolynomial.X (index_pair_to_var 0 0) + MvPolynomial.X (index_pair_to_var 4 0) * MvPolynomial.X (index_pair_to_var 2 0)) →
  P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 c → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 c → schwarz_lemma_monotonicity ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 c → weighted_finsupp_sum_def ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 c →
  MvPolynomial.X (index_pair_to_var 2 0) ^ (p * e) * P =
    A * map_stab p uniform_degree_two K (MvPolynomial.X 0) ^ (n + 1) + schwarz_lemma_monotonicity * (r 0).coeff 0 ^ p + weighted_finsupp_sum_def * (r 0).coeff 1 →
  1 ≤ k → 2 * (n + 1 + e) + c ≤ k →
  P ∈ (Submodule.span K {map_stab p uniform_degree_two K (MvPolynomial.X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 k r) * weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 k

def witt_vector_coeff_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (G : (WittVector p K)[X][X])
  (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
  (∀ i < 2, rename_to_witt_poly K (coeff_eval_irreducibility_height_bounds p K a N G i) = (witt_eval_pair p K a N G m0 0).coeff i) ∧
  (witt_eval_pair p K a N G m0 1).coeff 0 = MvPolynomial.C (witt_vector_constant_coeff m0) -
    (MvPolynomial.X (index_pair_to_var 3 0) * MvPolynomial.X (index_pair_to_var 0 0) + MvPolynomial.X (index_pair_to_var 4 0) * MvPolynomial.X (index_pair_to_var 2 0)) ∧
  (∀ P : complex_p_adic_instances K, ev K uniform_degree_two ζ (rename_to_witt_poly K P) = MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) P) ∧
  (MvPolynomial.eval ζ (density_x a N G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) (coeff_eval_irreducibility_height_bounds p K a N G i) = 0) ∧
  (1 ≤ a → 1 ≤ N → ∀ (e : ℕ) (P : complex_p_adic_instances K), P.IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) e →
    rename_to_witt_poly K P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K (wt a N) ((e : ℝ) / (p * (2 * N))) ∧ rename_to_witt_poly K P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 ((e : ℝ) / p)) ∧
  map_stab p uniform_degree_two K (MvPolynomial.X 0) = rename_to_witt_poly K (MvPolynomial.X (0, 0)) ^ p

def growth_bound_inequalities : Prop := nonvanishing_factorization → main_existence_proposition_irreducibility_height_bounds → permutation_agreement_data → irreducible_factorization_statement → homogeneity_and_nonvanishing → ideal_membership_statement → weighted_homogenization_map → derivation_weighted_homogeneity → frobenius_ghost_witt_identities →
  witt_vector_coeff_bounds → witt_vector_main_hypothesis

end bounded_height_framework.irreducibility_height_bounds
