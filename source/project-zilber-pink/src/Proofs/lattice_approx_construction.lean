import Proofs.weighted_triple_approximation
import Proofs.probabilistic_independence_map
import Proofs.lift_extension_structure

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

structure good_parameters_structure_diophantine_approximation_parameters (p n : ℕ) (l θ R : ℝ≥0) (t J : ℝ) : Prop where
  valuation_bound_abs_norm_power : 7 ≤ p
  sum : θ + R = 3 * l
  le : θ ≤ 2 * l ∧ l ≤ R ∧ R ≤ 2 * l
  matrix_eq_entrywise : n * Real.log p ≤ t ^ 2 ∧ 4 ≤ t ∧ t ^ 2 ≤ J
  mutual_info_fano_fintype : 16 * l * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

def pre (c : ℝ≥0) (x : divisibility_structure W j) : divisibility_structure W (j + 1) := fun L => c • gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ x (divide_to_zmod_p_pow_j p j ∘ L)
def approximation_bound_with_error {D : dense_data_structure W} {η l : ℝ} (L : iterative_sequence_structure D η l) : ℕ → ∀ j, divisibility_structure W j
  | i + 1, j + 1 => lift_one_plus (approximation_bound_with_error L i j)
  | _, j => L.G j
structure splitting_condition_structure (l θ R : ℝ≥0) (t : ℝ) (x : divisibility_structure W (j + 1)) (x' : divisibility_structure W j) (q : divisibility_structure W (j + 1)) : Prop where
  Z_is_equivalence : eqv_and_measurable_structure x ∧ eqv_and_measurable_structure x' ∧ eqv_and_measurable_structure q
  le : Le x (gamma_condition W) ∧ Le x' (gamma_condition W) ∧ Le q fun E => R • gamma_condition W E
  split : ∀ {Δ : Type} A₁ A₂ (Z : saturation_set → Δ) (c : Fin 3 → W.M.F), proper_analytic_action_data (pair_height_add A₁ A₂) → Indep (pair_height_add A₁ A₂) Z → (∀ v, stabilizer_of_coloring Z (c v)) →
    dist (weighted_triple_map_definition θ fun v => (l • x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ c v)
      ((q (height_inv_real_le_two A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ weighted_triple_map_definition θ c) ^ 2 ≤ 20 * l * t * p_adic_norm_formula (proj_onto_set (weighted_triple_map_definition θ c))
def theta_weighted_combination (θ : ℝ≥0) (y : divisibility_structure W (j + 1)) (y' : divisibility_structure W j) (E E₂ : saturation_set → ZMod (p ^ (j + 1))) : W.M.F :=
  weighted_triple_map_definition θ fun v => y (height_inv_real_le_two E E₂ ((degree_triple v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂
def equivalence_via_theta_combination (θ : ℝ≥0) (y : divisibility_structure W (j + 1)) (y' : divisibility_structure W j) (y₄ : divisibility_structure W (j + 1)) : Prop :=
  Eqv y₄ ∧ ∀ E E₂, proper_analytic_action_data (pair_height_add E E₂) → y₄ E = preserves_truncation E (theta_weighted_combination θ y y' E E₂)

section Source
variable {Δ : Type} {Q : ℕ} [NeZero Q] (Z : saturation_set → Δ) (x : Δ → ZMod Q) (a : W.M.F)
structure local_data_structure_lattice_approximation_construction (j : ℕ) (m J : ℝ) : Prop where
  loc : Loc Z
  equiv_extension_preserves_injectivity : proper_analytic_action_data (x ∘ Z)
  fix : stabilizer_of_coloring Z a
  size : 2 * (p : ℝ) ^ j ≤ m ∧ m * J ^ 5 ≤ Q ∧ Real.log Q ≤ J
def construct_equivariant_map (l : ℝ≥0) (V : saturation_set → ℤ) : W.M.F := preserves_truncation V (a ⊞₂ l • gamma_condition W (coprimality_of_Z_up (x ∘ Z) V))
def is_equivariant_with_constraint (l : ℝ≥0) (Y : divisibility_structure W j) : Prop := Eqv Y ∧ ∀ E, proper_analytic_action_data E → Indep E Z → Y E = construct_equivariant_map Z x a l (inv_apply_2 E)
def good_shift_structure {Γ : Type} (J : ℝ) (T : saturation_set → Γ) (S : Γ → ℤ) (g : equiv_relabeling_as_monodromy_matrix) : Prop :=
  loc_action g T = T ∧ probability_x (fun ω => loc_action g (x ∘ Z) ω ≠ coprimality_of_Z_up (x ∘ Z) (S ∘ T) ω) ≤ J⁻¹ ^ 3
def equivariant_projection (j : ℕ) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : saturation_set → Γ) (S : Γ → ℤ), Indep T Z →
  (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (T ω)) → ∃ g, good_shift_structure Z x J T S g ∧ dist (g • a) a ≤ d
def strong_etale_finite (q : divisibility_structure W j) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : saturation_set → Γ) (S : Γ → ℤ), Indep T Z → (∀ ω, |(S (T ω) : ℝ)| ≤ m) →
  proper_analytic_action_data (real_span_lie (p ^ j) (S ∘ T)) → ∃ g, good_shift_structure Z x J T S g ∧ dist (g • a ⊞₂ q (real_span_lie _ (S ∘ T))) (a ⊞₂ q (real_span_lie _ (S ∘ T))) ≤ d
def covering_condition_weight_decomposition_proximity (r : divisibility_structure W j) (d : ℝ) : Prop := approx_shift_invariance d r Z (fun z => ((x z).val : ZMod (p ^ j))) a
end Source

def g_interpolation_def {D : dense_data_structure W} {η l : ℝ} (L : iterative_sequence_structure D η l) (n : ℕ) (E : saturation_set → Fin n → ZMod (p ^ n)) : W.M.F :=
  span_of_finset_pairwise Finset.univ fun i : Fin n => epsilon_bound_lo η l • (L.G (n - i)).up n fun ω => E ω i
structure chain_of_boxes (n : ℕ) (q : ℕ → ℕ) where
  idx : ℕ → ℕ
  box : ∀ i : Fin n, Box (q i) (q (i + 1))
  two_element_finset : ∀ i : Fin n, (box i).box_dim = idx i ∧ (box i).box_nat = idx (i + 1)
abbrev chain_of_boxes.X {n q} (c : chain_of_boxes n q) (i : ℕ) : saturation_set → ZMod (q i) := submodule_finite_support_basis (q i) (c.idx i)
abbrev chain_of_boxes.name {n q} (c : chain_of_boxes n q) (i : ℕ) : pair_index_type_entropy_decomposition_determinant := trace_JAJA (q i) (c.idx i)
def weighted_homogeneous_support_condition {D : dense_data_structure W} {η l : ℝ} (L : iterative_sequence_structure D η l) {n q} (c : chain_of_boxes n q) (I : Finset pair_index_type_entropy_decomposition_determinant) (δ : ℝ) (u : W.M.F) : Prop :=
  ∀ E : saturation_set → Fin n → ZMod (p ^ n), proper_analytic_action_data E → Indep E (coordinate_projection_probabilistic_independence_bounds I) →
    dist (g_interpolation_def L n (fun ω i => E ω i + real_span_lie _ (inv_apply_2 (c.X i)) ω) ⊞₂ u) (g_interpolation_def L n E ⊞₂ u) ≤ δ

end bounded_height_framework.E.lattice_approximation_construction
