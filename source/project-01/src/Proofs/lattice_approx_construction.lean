import Proofs.weighted_triple_shift_equivariance
import Proofs.probabilistic_independence_bounds_7
import Proofs.iterative_good_step_sequence

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

structure parameter_constraints_germ_weight_and_complexity_bounds (p n : ℕ) (l θ R : ℝ≥0) (t J : ℝ) : Prop where
  computable_height_growth_bound_under_hypotheses : 7 ≤ p
  sum : θ + R = 3 * l
  le : θ ≤ 2 * l ∧ l ≤ R ∧ R ≤ 2 * l
  zero_adjoined_range : n * Real.log p ≤ t ^ 2 ∧ 4 ≤ t ∧ t ^ 2 ≤ J
  entropy_bound_expression : 16 * l * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

def pre (c : ℝ≥0) (x : reduction_structure_residue_map_module_structure W j) : reduction_structure_residue_map_module_structure W (j + 1) := fun L => c • algebraic_zeros_property W (zmod_digit_extraction p 0 ∘ L) ⊞₂ x (zmod_divide_by_p p j ∘ L)
def digit_value {D : dense_data_structure W} {η l : ℝ} (L : step_finite_decomposition D η l) : ℕ → ∀ j, reduction_structure_residue_map_module_structure W j
  | i + 1, j + 1 => lift_one_plus (digit_value L i j)
  | _, j => L.G j
structure splitting_condition_structure (l θ R : ℝ≥0) (t : ℝ) (x : reduction_structure_residue_map_module_structure W (j + 1)) (x' : reduction_structure_residue_map_module_structure W j) (q : reduction_structure_residue_map_module_structure W (j + 1)) : Prop where
  Z_equiv : eqv_and_measurable_structure x ∧ eqv_and_measurable_structure x' ∧ eqv_and_measurable_structure q
  le : Le x (algebraic_zeros_property W) ∧ Le x' (algebraic_zeros_property W) ∧ Le q fun E => R • algebraic_zeros_property W E
  split : ∀ {Δ : Type} A₁ A₂ (Z : product_finite_type → Δ) (c : Fin 3 → W.M.F), proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A₁ A₂) → Indep (computable_pair_computable_function_closure_5_2 A₁ A₂) Z → (∀ v, stabilizer_of_fixed_point Z (c v)) →
    dist (weighted_triple_map_definition θ fun v => (l • x (linear_form_shift A₁ A₂ (degree_triple v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ c v)
      ((q (linear_form_shift A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ weighted_triple_map_definition θ c) ^ 2 ≤ 20 * l * t * hermitian_norm (proj_onto_special_set (weighted_triple_map_definition θ c))
def theta_weighted_combination (θ : ℝ≥0) (y : reduction_structure_residue_map_module_structure W (j + 1)) (y' : reduction_structure_residue_map_module_structure W j) (E E₂ : product_finite_type → ZMod (p ^ (j + 1))) : W.M.F :=
  weighted_triple_map_definition θ fun v => y (linear_form_shift E E₂ ((degree_triple v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂
def equivalence_via_theta_combination (θ : ℝ≥0) (y : reduction_structure_residue_map_module_structure W (j + 1)) (y' : reduction_structure_residue_map_module_structure W j) (y₄ : reduction_structure_residue_map_module_structure W (j + 1)) : Prop :=
  Eqv y₄ ∧ ∀ E E₂, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E₂) → y₄ E = proj_onto_config_range E (theta_weighted_combination θ y y' E E₂)

section Source
variable {Δ : Type} {Q : ℕ} [NeZero Q] (Z : product_finite_type → Δ) (x : Δ → ZMod Q) (a : W.M.F)
structure local_data_structure_lattice_approximation_construction (j : ℕ) (m J : ℝ) : Prop where
  loc : Loc Z
  bool_generator : proper_analytic_action_data (x ∘ Z)
  fix : stabilizer_of_fixed_point Z a
  size : 2 * (p : ℝ) ^ j ≤ m ∧ m * J ^ 5 ≤ Q ∧ Real.log Q ≤ J
def construct_equivariant_map (l : ℝ≥0) (V : product_finite_type → ℤ) : W.M.F := proj_onto_config_range V (a ⊞₂ l • algebraic_zeros_property W (poly_aeval (x ∘ Z) V))
def is_equivariant_with_constraint (l : ℝ≥0) (Y : reduction_structure_residue_map_module_structure W j) : Prop := Eqv Y ∧ ∀ E, proper_analytic_action_data E → Indep E Z → Y E = construct_equivariant_map Z x a l (term_inv E)
def good_shift_structure {Γ : Type} (J : ℝ) (T : product_finite_type → Γ) (S : Γ → ℤ) (g : equiv_relabeling_as_monodromy_matrix) : Prop :=
  loc_rename g T = T ∧ probability_x (fun ω => loc_rename g (x ∘ Z) ω ≠ poly_aeval (x ∘ Z) (S ∘ T) ω) ≤ J⁻¹ ^ 3
def equivariant_projection (j : ℕ) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : product_finite_type → Γ) (S : Γ → ℤ), Indep T Z →
  (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (T ω)) → ∃ g, good_shift_structure Z x J T S g ∧ dist (g • a) a ≤ d
def is_analytic_transition (q : reduction_structure_residue_map_module_structure W j) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : product_finite_type → Γ) (S : Γ → ℤ), Indep T Z → (∀ ω, |(S (T ω) : ℝ)| ≤ m) →
  proper_analytic_action_data (real_span_lie (p ^ j) (S ∘ T)) → ∃ g, good_shift_structure Z x J T S g ∧ dist (g • a ⊞₂ q (real_span_lie _ (S ∘ T))) (a ⊞₂ q (real_span_lie _ (S ∘ T))) ≤ d
def ge_pow_two (r : reduction_structure_residue_map_module_structure W j) (d : ℝ) : Prop := approximate_independence_bound d r Z (fun z => ((x z).val : ZMod (p ^ j))) a
end Source

def g_interpolation_def {D : dense_data_structure W} {η l : ℝ} (L : step_finite_decomposition D η l) (n : ℕ) (E : product_finite_type → Fin n → ZMod (p ^ n)) : W.M.F :=
  box_finset_sum Finset.univ fun i : Fin n => epsilon_bound_lo η l • (L.G (n - i)).up n fun ω => E ω i
structure chain_of_boxes (n : ℕ) (q : ℕ → ℕ) where
  idx : ℕ → ℕ
  box : ∀ i : Fin n, Box (q i) (q (i + 1))
  two_element_finset : ∀ i : Fin n, (box i).box_dim = idx i ∧ (box i).box_nat = idx (i + 1)
abbrev chain_of_boxes.X {n q} (c : chain_of_boxes n q) (i : ℕ) : product_finite_type → ZMod (q i) := coeff_in_W_of_sum_mem (q i) (c.idx i)
abbrev chain_of_boxes.name {n q} (c : chain_of_boxes n q) (i : ℕ) : pair_index_type_entropy_decomposition_determinant := valuation_subring_not_mem_iff (q i) (c.idx i)
def good_bound_structure_ackermann_iterate_bounds_3 {D : dense_data_structure W} {η l : ℝ} (L : step_finite_decomposition D η l) {n q} (c : chain_of_boxes n q) (I : Finset pair_index_type_entropy_decomposition_determinant) (δ : ℝ) (u : W.M.F) : Prop :=
  ∀ E : product_finite_type → Fin n → ZMod (p ^ n), proper_analytic_action_data E → Indep E (prime_homogeneity_conjecture I) →
    dist (g_interpolation_def L n (fun ω i => E ω i + real_span_lie _ (term_inv (c.X i)) ω) ⊞₂ u) (g_interpolation_def L n E ⊞₂ u) ≤ δ

end bounded_height_framework_2.E.lattice_approximation_construction
