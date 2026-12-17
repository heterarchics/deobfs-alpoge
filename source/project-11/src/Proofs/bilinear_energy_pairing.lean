import Proofs.degree_truncation_shift
import Proofs.step_function_entropy
import Proofs.height_prime_eventual_bound
import Proofs.height_prime_bounds
import Proofs.hasse_deriv_submodule_bound
import Proofs.cone_partial_sum_bounds
import Proofs.clamp_lipschitz_bounds
import Proofs.lattice_distance_structure_2
import Proofs.prime_join_defect

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

variable {A : adelic_structure} (d : entropy_structure A)

def phi_function (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ :=
  d.deg T + Real.log q * A.local_weight_at_prime q T n

def dual_function (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ :=
  d.D y - Real.log q * (A.pl q).b y n

def pairing_function (A : adelic_structure) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  gaussian_prime_sum_bounds.full_log_series A U U' - Real.log q * A.prime_join_defect q U U'

def energy_function_bilinear_lipschitz_energy {k : ℕ} (E : bounded_matrix_family A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.support_pair (0, 1)) + 186 * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum)

abbrev group_action_on_subunit_bilinear_lipschitz_energy (A : adelic_structure) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (T : A.M.Sub Unit) : A.M.Sub Unit :=
  (A.act.hom g).app Unit T

def bilinear_form_q_theta_x {A : adelic_structure} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).scale_selection x) - inner_product_form x.shift_by_neg_mean z.shift_by_neg_mean

def exists_good_step_bound : Prop :=
  ∀ (A : adelic_structure) (d : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
    (u : ℤ) ∣ s → E.twisted_all_steps_in_complement (0, 1) → E.twisted_all_steps_in_complement ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * gaussian_prime_sum_bounds.truncated_log_sum A u G ((E.support_pair (0, 1)).step a) ((E.support_pair ((s : ℚ), 1)).step ((a : ℝ) -
          G * k)) ≤
        energy_function_bilinear_lipschitz_energy d E

def group_action_invariance_bilinear_lipschitz_energy : Prop :=
  ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (n : A.X q),
    (∀ T, A.local_weight_at_prime q (group_action_on_subunit_bilinear_lipschitz_energy A g T) (g • n) = A.local_weight_at_prime q T n) ∧
    (∀ T, A.sub_module_closure_inductive T → phi_function d q (g • n) (group_action_on_subunit_bilinear_lipschitz_energy A g T) = phi_function d q n T) ∧
    (∀ y, A.finite_step_range_condition y → dual_function d q (g • n) (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) = dual_function d q n y) ∧
    ∀ y z, A.Sub_scaled q (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g z) = A.Sub_scaled q y z

def lipschitz_bound_adelic : Prop :=
  ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).atom_2 n = 0 →
    (A.pl q).atom_2 n' = 0 →
    (∀ T, |phi_function d q n T - phi_function d q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |dual_function d q n y - dual_function d q n' y| ≤ Real.log q * (norm_from_origin y.shift_by_neg_mean * dist n n')) ∧
    (∀ S T : A.M.Sub Unit, |A.local_weight_at_prime q S n - A.local_weight_at_prime q T n| ≤ √(valued_lattice.join_meet_val_diff S T) * dist n chain_of_boxes.o) ∧
    (∀ y, A.finite_step_range_condition y → -dual_function d q n y ≤ Real.log q * dist n chain_of_boxes.o * norm_from_origin y.shift_by_neg_mean) ∧
    ∀ y w : A.M.F, dual_function d q ((A.pl q).scale_selection w) y ≤ d.D y - Real.log q * inner_product_form y.shift_by_neg_mean w.shift_by_neg_mean

def subadditivity_and_linearity : Prop :=
  ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q), (A.pl q).atom_2 n = 0 →
    (∀ (T : A.M.Sub Unit) (c : ℝ≥0),
      dual_function d q n (c • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) = -(c * phi_function d q n T)) ∧
    ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.joint_deficiency_lower_bound C → 1 ≤ R → A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
      matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
      dual_function d q n (y ⊞₂ z) ≤
        dual_function d q n y + dual_function d q n z + C * R * Real.log (2 * R)

def modular_inequality_sub_sup_bilinear_lipschitz_energy : Prop :=
  ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q)
    (S T : A.M.Sub Unit), A.sub_module_closure_inductive S → A.sub_module_closure_inductive T → 0 ≤ pairing_function A q S T ∧
    phi_function d q n S + phi_function d q n T + pairing_function A q S T ≤
      phi_function d q n (S ⊔ T) + phi_function d q n (S ⊓ T) + 4

def step_extension_bound : Prop :=
  ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
    (A.pl q).atom_2 n = 0 → A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → 0 < L →
    A.finite_step_range_condition (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y) ∧
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
    d.D (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
    norm_from_origin (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y).shift_by_neg_mean ≤ norm_from_origin y.shift_by_neg_mean ∧
    (∀ P, A.res_functorial_map P (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y) =
      measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) (A.res_functorial_map P y)) ∧ ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
      dual_function d q n (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y) - dual_function d q n y ≤
        L * phi_function d q n (y.step c)

def pairwise_coprime_sum_bound : Prop :=
  ∀ (A : adelic_structure) (_ : entropy_structure A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → gaussian_prime_sum_bounds.truncated_log_sum A m φ U U' ≤ gaussian_prime_sum_bounds.truncated_log_sum
        A m φ' U U') ∧
    (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m → gaussian_prime_sum_bounds.truncated_log_sum A m φ (U ⊔
        U') V ≤
          gaussian_prime_sum_bounds.truncated_log_sum A m φ U V + gaussian_prime_sum_bounds.truncated_log_sum A m φ U' V + pairing_function A q U
              U' ∧
        gaussian_prime_sum_bounds.truncated_log_sum A m φ V (U ⊓ U') ≤
          gaussian_prime_sum_bounds.truncated_log_sum A m φ V U + gaussian_prime_sum_bounds.truncated_log_sum A m φ V U' + pairing_function A q U
              U') ∧
    ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
      Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
      ∑ f, (Real.log (m f) * φ f * valued_lattice.rel U U' - gaussian_prime_sum_bounds.truncated_log_sum A (m f) (φ f) U U') ≤
        pairing_function A q U U'

def discrepancy_group_invariance : Prop :=
  ∀ (A : adelic_structure) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
    gaussian_prime_sum_bounds.truncated_log_sum A m φ (group_action_on_subunit_bilinear_lipschitz_energy A g U) (group_action_on_subunit_bilinear_lipschitz_energy A g U') = gaussian_prime_sum_bounds.truncated_log_sum
        A m φ U U'

def bilinear_subadditivity_bilinear_lipschitz_energy : Prop :=
  ∀ (A : adelic_structure) (q : Nat.Primes) (x Θ T : A.M.F),
    (A.pl q).b T ((A.pl q).scale_selection x) + inner_product_form T.shift_by_neg_mean Θ.shift_by_neg_mean - norm_from_origin T.shift_by_neg_mean * √(2 * bilinear_form_q_theta_x q Θ x) ≤
      (A.pl q).b T ((A.pl q).scale_selection (x ⊞₂ Θ))

def scaled_bilinear_bound_bilinear_lipschitz_energy : Prop :=
  ∀ (A : adelic_structure) (_ : entropy_structure A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ)
    (m : ℝ≥0), A.finite_step_range_condition w → A.finite_step_range_condition Θ → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Θ R → 0 < N →
    bilinear_form_q_theta_x q (m • Θ) (m • w) ≤ m * (A.Sub_scaled q ((N : ℝ≥0) • w) Θ + m * norm_from_origin Θ.shift_by_neg_mean ^ 2 / (2 * N))

structure all_hypotheses_bundle_bilinear_lipschitz_energy : Prop where
  good_step_bound : exists_good_step_bound
  galois_point_extension : group_action_invariance_bilinear_lipschitz_energy
  lipschitz : lipschitz_bound_adelic
  partial_sum_in_set : subadditivity_and_linearity
  parallelogram_ineq : modular_inequality_sub_sup_bilinear_lipschitz_energy
  step_extension_bound_holds : step_extension_bound
  truncated_log_sum : pairwise_coprime_sum_bound
  discrepancy_group_invariance_proof : discrepancy_group_invariance
  upper_set : bilinear_subadditivity_bilinear_lipschitz_energy
  bilinear_form_q_theta_x : scaled_bilinear_bound_bilinear_lipschitz_energy

end multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
