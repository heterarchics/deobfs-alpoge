import Proofs.equidistribution_diagonal_bound
import Proofs.minkowski_approximation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.E.pair_correlation_complexity
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure alg_closure_zmod_p_probabilistic_independence_bounds)

section Algebra
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def place_compatible (D : ℕ) (x : tree_node_tree_pullback_submodule dep → witt_vector_over_Zp p) (y : ι → witt_vector_over_Zp p) : Prop :=
  ∀ β : tree_node_tree_pullback_submodule dep, (WittVector.frobenius)^[D + β.1.2] (x β) = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1)

def lifting_coefficient_condition (π : ∀ N : ℝ, computable_with_exp_bound (alg_closure p) dep →ₗ[alg_closure p] filtration_dual p dep (alg_closure p) N) (e : computable_with_exp_bound (alg_closure p) dep) (y : ι → witt_vector_over_Zp p) : Prop :=
  MvPolynomial.constantCoeff e = 1 ∧ ∀ N : ℝ, N ≤ p → ∀ (T : Finset ι) (θ : ℝ),
    ((weight_le_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure p) (indicator_function_graded_ideal_witt_constructions T) θ).map (LinearMap.mulLeft (alg_closure p) e)).map (π N) =
      dual_annihilator_of_submodule p dep (alg_closure p) N (comap_submodule_graded_ideal_witt_constructions dep (alg_closure p) y (indicator_function_graded_ideal_witt_constructions T) θ)

def dual_pairing_structure {A : Type} [Ring A] [Algebra (alg_closure p) A] (D : ℕ) (t : spanning_communicator_condition (graded_ideal_witt_constructions.shifted_j dep) →₀ A)
    (ϱ : computable_with_exp_bound (alg_closure p) dep →ₐ[alg_closure p] A) (e : computable_with_exp_bound (alg_closure p) dep) (x : tree_node_tree_pullback_submodule dep → witt_vector_over_Zp p) : Prop :=
  ∃ J ∈ span_power p (alg_closure p) t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ e - val t x * J ∈ span_power p (alg_closure p) t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Algebra

def main_lifting_existence_algebraic_number_theory_minkowski : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ∃ χ : (ι → witt_vector_over_Zp p) → computable_with_exp_bound (alg_closure p) dep, lifting_structure_graded_ideal_witt_constructions p dep (alg_closure p) π e ∧ (∀ y, lifting_coefficient_condition π (χ y) y) ∧
    ∀ (A : Type) [Ring A] [Algebra (alg_closure p) A] (D : ℕ) (t : spanning_communicator_condition (graded_ideal_witt_constructions.shifted_j dep) →₀ A), multiplicative_homomorphism_structure p (alg_closure p) t →
      (∀ I (β : tree_node_tree_pullback_submodule dep), p ^ (D + β.1.2 + 1) ≤ iterated_power_tower_bounded_height_finiteness p I β → t I = 0) →
      ∃ ϱ ν, Lift p (alg_closure p) D t e ϱ ν ∧ ∀ x y, place_compatible D x y → dual_pairing_structure D t ϱ (χ y) x

def bounded_lift_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : finite_strict_complete_distance.{0} (alg_closure p)) (κ : ℝ) (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions), P.density_condition_good_points_density j κ → ∀ c : ℕ, ∀ᶠ D in atTop, ∀ u : transfer_cocycle_data X D c,
    ∃ m : cell_lifting_data X P D, ∀ (x : B → witt_vector_over_Zp p) (T : Finset B) (Y : ℝ → Ω.Sub Unit), T.Nonempty →
      (∀ a, (X.Y 0 (chi_extended T) 0 a).map_algEndo (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D)) →
      ∀ d (a : ℝ), a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - unitary_approximation_setup.height_data_distance p j D d β) → (m.a.G.sub_2 {d}).map_algEndo (option_elim_selector m.a.T x) ≤ m.lift (Y a)

section full_setup_data
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : full_setup_structure dep)
structure lift_data_structure (y : ι → witt_vector_over_Zp S.p) (T : Finset ι) (Y : ℝ → S.Ω.Sub Unit) : Prop where
  len : ∀ a, finite_strict_complete_distance.r_log_bound (S.X.M S.P ⊓ Y a ⊔ S.X.computable_with_exp_bound S.P) = finite_strict_complete_distance.r_log_bound (S.X.M S.P ⊓ S.X.Y 0 (chi_extended (gen_set_at_j dep T)) 0 a ⊔ S.X.computable_with_exp_bound S.P)
  move : ∃ (x : tree_node_tree_pullback_submodule dep → witt_vector_over_Zp S.p) (e : computable_with_exp_bound (alg_closure S.p) dep), lifting_coefficient_condition S.h.π e y ∧ dual_pairing_structure S.exponent_phase S.m.a.T S.h.ϱ e x ∧
    ∀ d (a : ℝ), a ≤ ∑ β ∈ gen_set_at_j dep T, (S.P.A + S.P.Δ - 3 - unitary_approximation_setup.height_data_distance S.p (alg_hom_rename dep) S.exponent_phase d β) →
      (S.m.a.G.sub_2 {d}).map_algEndo (option_elim_selector S.m.a.T x) ≤ S.m.lift (Y a)
def conjugate_form_structure (Z : S.Ω.Sub Unit) (b : Submodule (alg_closure S.p) (filtration_dual S.p dep (alg_closure S.p) S.P.N)) : Prop :=
  (∃ y T Y θ, (gen_set_at_j dep T).Nonempty ∧ lift_data_structure S y T Y ∧
    Z = S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.computable_with_exp_bound S.P ∧
    b = dual_annihilator_of_submodule S.p dep (alg_closure S.p) S.P.N (comap_submodule_graded_ideal_witt_constructions dep (alg_closure S.p) y (indicator_function_graded_ideal_witt_constructions T) θ)) ∨ S.Pair Z b
end full_setup_data

def approximation_bound_statement_algebraic_number_theory_minkowski : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniform_property_below_epsilon dep (total_bound (count_in_set dep) C₀) 1 fun S C => ∀ t, S.field_data t C₀ → ∀ y T Y θ, (gen_set_at_j dep T).Nonempty → lift_data_structure S y T Y →
    valued_lattice.discr_abs_ge_one (S.sub_with_lift t (S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.computable_with_exp_bound S.P))
      (S.minimal_sub_object t (dual_annihilator_of_submodule S.p dep (alg_closure S.p) S.P.N (comap_submodule_graded_ideal_witt_constructions dep (alg_closure S.p) y (indicator_function_graded_ideal_witt_constructions T) θ))) ≤ C * S.P.ε * S.X.integral_operator_analytic S.P

def submodule_epsilon_bound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  uniform_property_below_epsilon dep (max_bound_times_six (count_in_set dep)) 1 fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : galois_setting α),
    (x.holds_free_lattice_evaluation fun a => conjugate_form_structure S (Z a) (b a)) → (y.holds_free_lattice_evaluation fun a => conjugate_form_structure S (Z a) (b a)) →
    |valued_lattice.rel (x.eval Z) (y.eval Z) - S.X.integral_operator_analytic S.P * (relative_rank_complement (x.eval b) (y.eval b) /
      Module.finrank (alg_closure S.p) (filtration_dual S.p dep (alg_closure S.p) S.P.N))| ≤ C * (expression_node_count x + expression_node_count y) * S.P.ε * S.X.integral_operator_analytic S.P

def evaluation_well_definedness_algebraic_number_theory_minkowski : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n)
  (κ σ : ℝ) (l : ℝ≥0) {ι A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  (dep : ι → ℕ) (Z : A → product_finite_type → ZMod (p ^ n)) (w : G.dimension_parameters dep → A → witt_vector_over_Zp p) (Z' : A' → product_finite_type → ZMod (p ^ n))
  (w' : G.dimension_parameters dep → A' → witt_vector_over_Zp p) (x : galois_setting (G.step_data_transference_main dep (ι → witt_vector_over_Zp p))), full_conditions_bundle ζ ξ κ l → proper_analytic_action_data (fun ω α => Z α ω) →
    matrix_submodule_retraction (Matrix.of w) → proper_analytic_action_data (fun ω α => Z' α ω) → matrix_submodule_retraction (Matrix.of w') →
    valued_lattice.val (x.eval (step_map_x ξ Z w σ)) = valued_lattice.val (x.eval (step_map_x ξ Z' w' σ))

def asymptotic_existence_statement : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n)
  (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.dimension_parameters dep → product_finite_type → ZMod (p ^ n))
  (s : Finset (ι → witt_vector_over_Zp p)), p ≠ 2 → (∀ i, dep i ≤ n) → full_conditions_bundle ζ ξ κ l → proper_analytic_action_data (fun ω α => E α ω) →
    ∃ (d : enriched_data ζ κ (alg_hom_rename dep) E) (c : ℕ), ∀ᶠ D in atTop, ∃ u : transfer_cocycle_data d.holds_commutation_under_algebra_map D c, ∀ y ∈ s, ∀ x, place_compatible D x y →
      ∀ (T : Finset (tree_node_tree_pullback_submodule dep)) (a : ℝ), (d.holds_commutation_under_algebra_map.Y 0 (chi_extended T) 0 a).map_algEndo (u.U x).1 ≤
        step_map_x ξ E (fun α => Pi.single α 1) 1
          ⟨fun i => (WittVector.frobenius)^[dep i - 1] (y i), chi_extended T, 0, a - c / (p : ℝ) ^ D⟩

def main_theorem_hypotheses_algebraic_number_theory_minkowski_3 : Prop := main_density_estimate_pair_correlation_complexity → shifted_volume_bound → solution_count_bound → approximation_bound_statement_algebraic_number_theory_minkowski
def equidistribution_hypotheses : Prop := existence_of_solution_pair_correlation_complexity → approximation_bound_statement_algebraic_number_theory_minkowski → main_bound_with_z_theta → main_bound_with_weights → main_density_estimate_pair_correlation_complexity → uniform_counting_error → submodule_epsilon_bound
def final_conclusion_power_of_two_bounds : Prop := main_lifting_existence_algebraic_number_theory_minkowski → bounded_lift_existence → evaluation_well_definedness_algebraic_number_theory_minkowski → asymptotic_existence_statement → submodule_epsilon_bound →
  approximation_bound_property_algebraic_number_theory_minkowski diagonal_complexity

end bounded_height_framework_2.algebraic_number_theory_minkowski
