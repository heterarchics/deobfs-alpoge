import Proofs.number_field_lattice_config
import Proofs.encoding_lipschitz_packing
import Proofs.sieve_weight_coefficient_indexing
import Proofs.vandermonde_determinant_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple flow_update good_element_structure_valuation_integral_closure_convergence)

namespace masking_structure
variable (A : masking_structure)
def equivariant_module (R : ℕ) (D : ℝ) (y : A.M.F) : Prop := A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R ∧ A.D y ≤ D
def morphism_structure (f : A.e7_structure → ℝ) (g : Nat.Primes → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧ ∀ (P : Nat.Primes) (s : Finset (A.main_hypotheses_bundle_automorphic_transfer_framework_2 →+* witt_vector_over_Zp P)), ∑ τ ∈ s, f ⟨P, τ⟩ ≤ A.dim * g P
structure step_function_structure_matrix_step_filtration_foundations (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F) where
  E : A.B.bounded_matrix_family k
  parameterized_level_map : ∀ v, E.parameterized_level_map v = shear_update_and_product_bounds.negated_fin_embedding (N v)
  scaled_ker_projection : ∀ v, E.z v = z v
  range : ∀ v, E.R v = R
  H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
variable {A} in
def step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.M.F :=
  C.E.box_sum_over_finite_set ((s : A.F), 1)
end masking_structure

def is_admissible_log_weight (g : Nat.Primes → ℝ) (X : ℝ) : Prop :=
  (∀ P, 0 ≤ g P) ∧ ∀ s : Finset Nat.Primes, ∑ P ∈ s, g P * Real.log (P : ℕ) ≤ X
def error_term_bound_sieve_bilinear_intersection_axioms (c : ℝ) (k R H : ℕ) : ℝ := c * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R))

variable (A : masking_structure) (c : ℝ)
structure box_axioms_sieve_bilinear_intersection_axioms_2 : Prop where
  box : ∀ (y z : A.M.F) (R : ℕ), 1 ≤ R → A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    is_admissible_log_weight (fun ℓ => A.B.vec_single_of_vanishing ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + c * R * Real.log (2 * R)) ∧
    A.morphism_structure (fun P => dist (A.field_map P (y ⊞₂ z)) (A.field_map P y ⊞₂ A.field_map P z) ^ 2) (fun ℓ => 8 * R * A.B.vec_single_of_vanishing ℓ y z) ∧
    A.morphism_structure (fun P => fin_sum_inclusion (A.field_map P y) (A.field_map P z) - fin_sum_inclusion y z) (fun ℓ => 4 * R * A.B.vec_single_of_vanishing ℓ y z)
  sup : ∀ U U' : A.M.Sub Unit, A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    is_admissible_log_weight (fun ℓ => A.B.prime_join_defect ℓ U U') (4 - A.degree_2 U - A.degree_2 U') ∧
    A.degree_2 U + A.degree_2 U' - 4 ≤ A.degree_2 (U ⊔ U') ∧ A.degree_2 U + A.degree_2 U' - 4 ≤ A.degree_2 (U ⊓ U') ∧
    A.morphism_structure (fun P => valued_lattice.D1_lt_d (A.truncated_composition_in_kernel P (U ⊔ U')) (A.truncated_composition_in_kernel P U ⊔ A.truncated_composition_in_kernel P U')) (fun ℓ => A.B.prime_join_defect ℓ U U') ∧
    A.morphism_structure (fun P => valued_lattice.D1_lt_d (A.truncated_composition_in_kernel P (U ⊓ U')) (A.truncated_composition_in_kernel P U ⊓ A.truncated_composition_in_kernel P U')) (fun ℓ => A.B.prime_join_defect ℓ U U')
  step : ∀ (y : A.M.F) (R : ℕ) (l : ℤ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → -A.degree_2 (y.step l) ≤ A.D y
  ext : ∀ (y : A.A₀.M.F) (R : ℕ), A.A₀.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → A.equivariant_module R (A.d₀.D y) (A.B.module_extension_map y)

structure height_axioms_sieve_bilinear_intersection_axioms_3 : Prop where
  inv : ∀ (q : Nat.Primes) (g : exists_renaming_subgroup) (n : A.X q), (∀ T, A.sub_module_closure_inductive T → A.epsilon_lift q (g • n) (A.act_on_subgroup g T) = A.epsilon_lift q n T) ∧
    ∀ y, A.finite_step_range_condition y → A.dual_weighted_def q (g • n) (g • y) = A.dual_weighted_def q n y
  minimizer_stability : ∀ (q : Nat.Primes) (n n' : A.X q), (A.filter_add_step q).atom_2 n = 0 → (A.filter_add_step q).atom_2 n' = 0 →
    (∀ T, |A.epsilon_lift q n T - A.epsilon_lift q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.dual_weighted_def q n y - A.dual_weighted_def q n' y| ≤ Real.log q * (p_adic_norm_formula y.is_rat_of * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.prime_eval_at_point q S n - A.B.prime_eval_at_point q T n| ≤ √(valued_lattice.D1_lt_d S T) * dist n chain_of_boxes.o
  ind : ∀ (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.filter_add_step q).atom_2 n = 0 →
    A.dual_weighted_def q n (x • step_function_structure_entropy_decomposition_determinant.lift_equiv T) = -(x * A.epsilon_lift q n T)
  box : ∀ (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.filter_add_step q).atom_2 n = 0 → 1 ≤ R → A.finite_step_range_condition y → A.finite_step_range_condition z →
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R → A.dual_weighted_def q n (y ⊞₂ z) ≤ A.dual_weighted_def q n y + A.dual_weighted_def q n z + c * R * Real.log (2 * R)
  classified_sets_in : ∀ (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.sub_module_closure_inductive S → A.sub_module_closure_inductive T → 0 ≤ A.B.prime_excluded_weighted_sum_group_action_invariance q S T ∧
    A.epsilon_lift q n S + A.epsilon_lift q n T + A.B.prime_excluded_weighted_sum_group_action_invariance q S T ≤ A.epsilon_lift q n (S ⊔ T) + A.epsilon_lift q n (S ⊓ T) + 4
  weight_formula_mid_range : ∀ (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.filter_add_step q).atom_2 n = 0 → A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
    0 < L → A.equivariant_module (R + L) (A.D y) (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y) ∧
    p_adic_norm_formula (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).is_rat_of ≤ p_adic_norm_formula y.is_rat_of ∧
    (∀ P, A.field_map P (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y) = measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) (A.field_map P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.dual_weighted_def q n (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y) - A.dual_weighted_def q n y ≤ L * A.epsilon_lift q n (y.step l)
  zero_t : ∀ (q : Nat.Primes) (x Θ T : A.M.F), (A.filter_add_step q).b T ((A.filter_add_step q).nonunit_iff_valuation_lt_one x) + fin_sum_inclusion T.is_rat_of Θ.is_rat_of -
    p_adic_norm_formula T.is_rat_of * √(2 * A.B.bilinear_form_difference_local_relation_admissible_filter q Θ x) ≤ (A.filter_add_step q).b T ((A.filter_add_step q).nonunit_iff_valuation_lt_one (x ⊞₂ Θ))
  cross : ∀ (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.finite_step_range_condition w → A.finite_step_range_condition Θ → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Θ R →
    0 < N → A.B.bilinear_form_difference_local_relation_admissible_filter q (m • Θ) (m • w) ≤ m * (A.B.vec_single_of_vanishing q ((N : ℝ≥0) • w) Θ + m * p_adic_norm_formula Θ.is_rat_of ^ 2 / (2 * N))

structure intersection_axioms : Prop where
  le : ∀ (q : Nat.Primes) (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.prime_sum_log_relation q a U U' ∧ A.B.prime_sum_log_relation q a U U' ≤ local_height_weight a * valued_lattice.rel U U'
  three_way_shifted_sum : ∀ (q : Nat.Primes) (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (U U' u_sub : A.M.Sub Unit), a ≠ 0 →
    A.B.prime_sum_log_relation q a U u_sub ≤ A.B.prime_sum_log_relation q a U U' + A.B.prime_sum_log_relation q a U' u_sub
  index : ∀ (q : Nat.Primes) (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (U U' V : A.M.Sub Unit), a ≠ 0 → A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    A.B.prime_sum_log_relation q a (U ⊔ U') V ≤ A.B.prime_sum_log_relation q a U V + A.B.prime_sum_log_relation q a U' V + A.B.prime_excluded_weighted_sum_group_action_invariance q U U' ∧
    A.B.prime_sum_log_relation q a V (U ⊓ U') ≤ A.B.prime_sum_log_relation q a V U + A.B.prime_sum_log_relation q a V U' + A.B.prime_excluded_weighted_sum_group_action_invariance q U U' ∧
    adjusted_log_norm q a * valued_lattice.rel U U' - A.B.prime_sum_log_relation q a U U' ≤ A.B.prime_excluded_weighted_sum_group_action_invariance q U U'

structure lattice_reduction_axioms_sieve_bilinear_intersection_axioms : Prop where
  sieve_bilinear_field : ∀ (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.finite_step_range_condition (z v) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R) → Nonempty (A.step_function_structure_matrix_step_filtration_foundations k R H N z)
  height : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2), (∀ v, s ≠ N v) → A.equivariant_module (k * R)
    (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * log_house s + 2 * (k * R) * degree_dependent_constant A.F + error_term_bound_sieve_bilinear_intersection_axioms c k R H) (C.box_sum_over_finite_set s)
  red : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z), ∃ (f : A.e7_structure → ℝ) (g : Nat.Primes → ℝ), A.morphism_structure f g ∧
    is_admissible_log_weight g (2 * (k * R) * (∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms c k R H)) ∧ ∀ (P : A.e7_structure) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2), 2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : witt_vector_over_Zp P.1))) → dist (A.field_map P (C.box_sum_over_finite_set s))
        (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.field_map P (z v)) (constant_term_to_one_point (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
  power_param : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.box_sum_over_finite_set u) ≤ ∑ v, A.D (z v) +
    Real.log u * (p_adic_norm_formula (C.box_sum_over_finite_set u).is_rat_of * (∑ v, p_adic_norm_formula (z v).is_rat_of - p_adic_norm_formula (C.box_sum_over_finite_set u).is_rat_of)) + (k + 1) * error_term_polynomial c k R H
  step : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    is_admissible_log_weight g (∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms c k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.box_sum_over_finite_set 0)) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.box_sum_over_finite_set ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
  level : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (q : Nat.Primes) (s u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s →
    (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.prime_sum_log_relation q (u ^ G) ((C.box_sum_over_finite_set 0).step a) ((C.box_sum_over_finite_set s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.box_sum_over_finite_set 0) + error_term_bound_sieve_bilinear_intersection_axioms c k R H

structure entropy_admissibility : Prop where
  nonneg : 0 ≤ c
  box : box_axioms_sieve_bilinear_intersection_axioms_2 A c
  twist : height_axioms_sieve_bilinear_intersection_axioms_3 A c
  len : intersection_axioms A
  base_structure_exists : lattice_reduction_axioms_sieve_bilinear_intersection_axioms A c

def box_twist_holds_for_2000 : Prop := ∀ A : masking_structure, entropy_admissibility A 2000

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
