import Proofs.minkowski_lattice_reduction
import Proofs.auxiliary_height_existence

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

def frame_condition_structure (A : masking_structure) : Prop := well_behaved_module A.B ∧ degree_bound_condition_algebraic_number_theory_minkowski A.dg

def local_height_with_log_weight (A : masking_structure) (q : Nat.Primes) (n : A.X q) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : ℝ :=
  A.dg.deg S + Real.log q * A.B.prime_eval_at_point q S n

def bound_expression_main_estimates_and_descent (F : Type) [Field F] [NumberField F] (m r : ℕ) : ℝ :=
  r * log_discr_bound F + 2 * (entropy_bound_m m + m * (1 + Real.log (Module.finrank ℚ F)))

def not_divisible_by_linear_comb {R : Type} [CommRing R] (ℓ : ℕ) (a b : R) : Prop := ∃ (x y : R) (m : ℕ), ¬ ℓ ∣ m ∧ x * a + y * b = m

def divisibility_avoidance {R : Type} [CommRing R] (ℓ : ℕ) (a u : R) : Prop := ∃ m : ℕ, ¬ ℓ ∣ m ∧ a ∣ m * u

def matrix_factorization_existence_main_estimates_and_descent : Prop := ∀ (R : Type) [CommRing R] (s Q : R), IsCoprime s Q →
  ∃ t t' : ∀ e : ℕ, Matrix (Fin e) (Fin e) R, ∀ e, t' e * t e = 1 ∧ matrix_step_filtration_foundations.pair_to_monomial_matrix (s, Q) e = matrix_step_filtration_foundations.pair_to_monomial_matrix ((0 : R), (1 : R)) e * t e ∧
    t (e + 1) * matrix_step_filtration_foundations.bidiagonal_matrix Q (-s) e = matrix_step_filtration_foundations.bidiagonal_matrix (1 : R) 0 e * t e

def matrix_annihilator_existence : Prop := ∀ (R : Type) [CommRing R] (s Q : R) (e : ℕ), ∃ r : Matrix (Fin e) (Fin (e + 1)) R,
  r * matrix_step_filtration_foundations.bidiagonal_matrix Q (-s) e = Q ^ e • (1 : Matrix (Fin e) (Fin e) R) ∧ ∀ i j, r i j = 0 ∨ ∃ a < e, r i j = s ^ a * Q ^ (e - 1 - a)

def step_function_sum_identity : Prop := ∀ (A : masking_structure) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R : ℕ), (A.prime_subgroup q).atom_2 n = 0 → A.finite_step_range_condition y →
  matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → A.dual_weighted_def q n y = -∑ j ∈ Finset.range (2 * R), local_height_with_log_weight A q n (y.step ((R : ℝ) - j))

def eisenstein_sum_bound : Prop := ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (q : Nat.Primes) (n : A.X q), (A.prime_subgroup q).atom_2 n = 0 →
  ∑ v, -A.dual_weighted_def q n (E.z v) - 720 * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ local_height_with_log_weight A q n (E.atom_collection (2 * E.total_rank_sum))

def sublattice_map_inequality : Prop := ∀ (A : masking_structure) (q : Nat.Primes) (n : A.X q) (s : A.computable_with_exp_bound) (Q e : ℕ) (S : A.M.Sub (Fin e)), frame_condition_structure A →
  A.B.scalar_operator_bounded q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q → A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S →
  local_height_with_log_weight A q n (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.computable_with_exp_bound) (-s) e)) : A.M.Sub (Fin (e + 1))) ≤
    local_height_with_log_weight A q n S - finite_strict_complete_distance.log_cubed_bound S * Real.log Q + bound_expression_main_estimates_and_descent A.F (2 * e + 1) e

def sublattice_intersection_inequality : Prop := ∀ (A : masking_structure) (q : Nat.Primes) (n : A.X q) (s : A.computable_with_exp_bound) (Q j : ℕ) (S : A.M.Sub (Fin (j + 1)))
  (𝔓 : Finset Nat.Primes), frame_condition_structure A → A.B.scalar_operator_bounded q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q →
  A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S → q ∉ 𝔓 → let t := matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1)
  local_height_with_log_weight A q n S - local_height_with_log_weight A q n (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 t) (⊥ : A.M.Sub Unit)) -
      local_height_with_log_weight A q n (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 t) : A.M.Sub Unit) + ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.relation_defect ℓ t S).toReal ≤
    j * Real.log Q * finite_strict_complete_distance.log_cubed_bound (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 t) : A.M.Sub Unit) + bound_expression_main_estimates_and_descent A.F (j + 2) 1

def lattice_sup_construction_main_estimates_and_descent_2 (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (Z : ℕ → A.M.Sub Unit) (r : ℕ) : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit :=
  ((Finset.range r).sup fun i => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.B.map_stab ℓ (Z i))) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.prime_subgroup ℓ).T.o

def padic_val_relation_bound_main_estimates_and_descent_2 : Prop := ∀ (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (Z : ℕ → A.M.Sub Unit) (r : ℕ) (U : A.M.Sub Unit), a ≠ 0 →
  Monotone Z → ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim *
    ∑ i ∈ Finset.range r, max (finite_strict_complete_distance.log_cubed_bound U - finite_strict_complete_distance.log_cubed_bound (Z i)) 0) ≤ (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) (lattice_sup_construction_main_estimates_and_descent_2 A ℓ a Z r)

def pairwise_relation_sum_bound : Prop := ∀ (A : masking_structure) (ℓ : Nat.Primes) (k : ℕ) (a : Fin k → A.computable_with_exp_bound) (Y : Fin k → (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit)
  (X : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (U : A.M.Sub Unit), (Pairwise fun v w => not_divisible_by_linear_comb ℓ (a v) (a w)) →
  (∀ v, A.B.op ℓ (Matrix.of fun _ _ : Unit => a v) (A.prime_subgroup ℓ).T.o ≤ Y v ∧ X ≤ Y v) →
  ∑ v, (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) (Y v) ≤ (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) X

def operator_lattice_bound : Prop := ∀ (A : masking_structure) {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (ℓ : Nat.Primes) (s a : A.computable_with_exp_bound) (Q e : ℕ) (v : Fin k),
  divisibility_avoidance ℓ a (s - N v * Q) → A.B.op ℓ (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) e) (A.B.map_stab ℓ (C.E.atom_collection e)) ≤
    lattice_sup_construction_main_estimates_and_descent_2 A ℓ a (fun i => (z v).step ((R : ℝ) - i)) (2 * R)

def number_field_element_decomposition : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (u : Fin k → 𝓞 F) (X : ℝ), (∀ v, u v ≠ 0) → 0 ≤ X →
  (Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧ (D : 𝓞 F) ∈ Ideal.span {u v, u w}) →
  ∃ (𝔓 : Finset Nat.Primes) (a : Nat.Primes → Fin k → 𝓞 F), (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (u v)) ∧
    (∀ ℓ v, a ℓ v ≠ 0 ∧ divisibility_avoidance ℓ (a ℓ v) (u v)) ∧ (∀ ℓ : Nat.Primes, Pairwise fun v w => not_divisible_by_linear_comb ℓ (a ℓ v) (a ℓ w)) ∧
    ∀ v, let x := ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ F)
      local_height_weight (u v) - k * X ≤ x ∧ x ≤ local_height_weight (u v)

def step_function_variance_bounds : Prop := ∀ (A : masking_structure) (y z : A.M.F) (R' R : ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R' → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
  (R' + y.step_mean) * (R - z.step_mean) - poly_resultant y.shift_by_neg_mean * poly_resultant z.shift_by_neg_mean ≤ ∑ j ∈ Finset.range (2 * R'), ∑ i ∈ Finset.range (2 * R),
    max (finite_strict_complete_distance.log_cubed_bound (y.step ((R' : ℝ) - j)) - finite_strict_complete_distance.log_cubed_bound (z.step ((R : ℝ) - i))) 0

def configuration_step_properties : Prop := ∀ (A : masking_structure) {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.computable_with_exp_bound) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
  A.finite_step_range_condition (scaled_approximation C s Q) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (scaled_approximation C s Q) (k * R) ∧ (scaled_approximation C s Q).step_mean = ∑ v, (z v).step_mean ∧
  (∀ j : ℕ, C.E.atom_collection (j + 1) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.atom_collection j).map (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.computable_with_exp_bound) (-s) j)) ∧
    (C.E.atom_collection (j + 1)).map (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1))) = (scaled_approximation C s Q).step ((k * R : ℕ) - (j : ℝ))) ∧
  ∑ j ∈ Finset.range (2 * (k * R)), (finite_strict_complete_distance.log_cubed_bound (C.E.atom_collection j) - j * finite_strict_complete_distance.log_cubed_bound ((scaled_approximation C s Q).step ((k * R : ℕ) - (j : ℝ)))) =
    poly_resultant (scaled_approximation C s Q) ^ 2 - (k * R : ℝ) ^ 2

def configuration_prime_sum_bound : Prop := ∀ (A : masking_structure) {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.computable_with_exp_bound) (Q : ℕ), frame_condition_structure A → (∀ v, s ≠ N v * Q) →
  0 < Q → IsCoprime s Q → ∃ (𝔓 : Finset Nat.Primes) (x : Fin k → ℝ),
    (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (s - N v * Q)) ∧
    (∀ v, local_height_weight (s - (N v : A.computable_with_exp_bound) * (Q : A.computable_with_exp_bound)) - k * Real.log (2 * H) ≤ x v ∧ x v ≤ local_height_weight (s - (N v : A.computable_with_exp_bound) * (Q : A.computable_with_exp_bound))) ∧
    ∑ v, x v * ((k * R + (scaled_approximation C s Q).step_mean) * (R - (z v).step_mean) - poly_resultant (scaled_approximation C s Q).shift_by_neg_mean * poly_resultant (z v).shift_by_neg_mean) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.relation_defect ℓ (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1)) (C.E.atom_collection (j + 1))).toReal

def distance_bound_with_functions : Prop := ∀ (A : masking_structure) {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z), ∃ (f : A.pair_type_of_A_F → ℝ) (g : Nat.Primes → ℝ),
  A.equiv_structure f g ∧ is_admissible_log_weight g (2 * (k * R) * (∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms 2000 k R H)) ∧
  ∀ (P : A.pair_type_of_A_F) (s : A.computable_with_exp_bound) (Q : ℕ) (σ : witt_vector_over_Zp P.1), 2 * H < (P.1 : ℕ) → IsUnit (Q : witt_vector_over_Zp P.1) → Q * σ = P.2 s →
    (∀ v, IsUnit (σ - (N v : witt_vector_over_Zp P.1))) → dist (A.fiber_map_x P (scaled_approximation C s Q))
      (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.fiber_map_x P (z v)) (constant_term_to_one_point σ)) ^ 2 ≤ 4 * (k * R) * f P

def implies_sublattice_map_inequality : Prop := matrix_factorization_existence_main_estimates_and_descent → matrix_annihilator_existence → sublattice_map_inequality
def algebraic_norm_height_bounds : Prop := matrix_factorization_existence_main_estimates_and_descent → sublattice_intersection_inequality
def coprime_operator_norm_boundedness : Prop := padic_val_relation_bound_main_estimates_and_descent_2 → pairwise_relation_sum_bound → operator_lattice_bound → number_field_element_decomposition → step_function_variance_bounds → configuration_step_properties →
  configuration_prime_sum_bound
def polymath16_main_hypothesis : Prop := step_function_sum_identity → eisenstein_sum_bound → sublattice_map_inequality → sublattice_intersection_inequality → configuration_step_properties →
  configuration_prime_sum_bound → distance_bound_with_functions → ∀ A : masking_structure, frame_condition_structure A → auxiliary_structure_properties A 2000

theorem polymath16_main_consequence (h : existence_of_well_behaved_module_with_bound) (f_is_additive : ∀ A : masking_structure, frame_condition_structure A → auxiliary_structure_properties A 2000) : main_existence_proposition_main_estimates_and_descent :=
  fun A₀ d₀ F _ _ frob =>
    let ⟨B, dg, h₁, h₂⟩ := h A₀ d₀ F frob
    ⟨B, dg, f_is_additive _ ⟨h₁, h₂⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
