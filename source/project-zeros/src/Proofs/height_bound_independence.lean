module

public import Proofs.approximation_transfer_2
public import Proofs.mapped_points_distance_bound
public import Proofs.step_convolution_rank_bound
import Proofs.sl2_approximation
import Proofs.step_projection_volume
import Proofs.projection_orth_decomp
import Proofs.lattice_step_functions
import Proofs.step_function_integration
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations
import Proofs.normed_cone_structure
import Proofs.convex_cone_partial_sums
import Proofs.admissible_density_projection
import Proofs.cone_construction_norm
import Proofs.independent_family_props
import Proofs.convex_finsum_properties
import Proofs.step_function_lipschitz_2
import Proofs.one_point_embedding_data
import Proofs.admissible_group_action

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.step_function_convolution_height

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space independent_family_measure
open matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem monotone_in_R_approximation_bounds_3 {K : Type} [Field K] {M : finite_strict_complete_distance K} {y : M.F} {ρ R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ)
    (hρ : ρ ≤ R) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hR : (ρ : ℝ) ≤ R := by exact_mod_cast hρ
  refine ⟨h1, ?_, ?_⟩
  · apply top_unique
    rw [← h2]
    exact y.anti (by linarith)
  · apply le_bot_iff.mp
    rw [← h3]
    exact y.anti (by linarith)

theorem projection_idempotent_on_bounded {K : Type} [Field K] {M : finite_strict_complete_distance K} {y : M.F} {R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) :
    matrix_step_filtration_foundations.trunc_id_of_bounded R y = y := by
  unfold matrix_step_filtration_foundations.trunc_id_of_bounded
  rw [measure_minkowski_constructions.asymptotic_bounds_and_scaling.norm_bound_idempotent h]
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq]
  simp only [zero_add, sub_zero, div_one, one_mul]
  exact (h.1 a).symm

theorem list_foldr_approx_scale {K : Type} [Field K] {M : finite_strict_complete_distance K} {ι : Type} (u : ι → M.F) {R : ℕ}
    (hu : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (u i) R) (l : List ι) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using lattice_element_bounds_and_evaluations.zero_element_property
  | cons a l ih =>
    have h := convolution_preserves_rank_bound (hu a) ih
    have e : (a :: l).length * R = R + l.length * R := by
      rw [List.length_cons]
      ring
    rw [e]
    exact h

theorem rounding_preserves {Γ : Type} {Z : product_finite_type → Γ} {y : w.A.M.F} (h : stabilizer_of_coloring Z y) (t : ℝ≥0) (R : ℕ) :
    stabilizer_of_coloring Z (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) := by
  intro g hg
  have e : g • matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y) = matrix_step_filtration_foundations.trunc_id_of_bounded R (g • (t • y)) := by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    exact embedding_weighted_sum_approximation.truncation_commutes_with_hom (w.A.act.hom g) (w.A.log_bound_invariant g Unit) R (t • y)
  rw [e, smul_comm g t y, h g hg]

theorem foldr_box_preservation {ι Γ : Type} (Z : product_finite_type → Γ) (u : ι → w.A.M.F) (l : List ι) (h : ∀ i ∈ l, stabilizer_of_coloring Z (u i)) :
    stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  intro g hg
  induction l with
  | nil => exact smul_zero_eq_zero_indexed_family_kernel_3 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [smul_add_distributive, h a List.mem_cons_self g hg, ih fun i hi => h i (List.mem_cons_of_mem a hi)]

theorem independence_from_complement {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    (A : ∀ α, product_finite_type → Γ' α) (hA : uniform_random_variable fun ω α => A α ω) (p : σ → Prop) [DecidablePred p] [Fintype {β // p β}] (a : σ)
    (ha : ¬ p a) : uniform_random_variable (shifted_pair (A a) fun ω (β : {β // p β}) => A β ω) := by
  have hpi := (indep_pi_iff (E := A)).mp hA
  have h2 := indep_equiv_map hA (Equiv.piEquivPiSubtypeProd p Γ')
  have h3 : uniform_random_variable (shifted_pair (fun ω (β : {β // p β}) => A β ω) fun ω (β : {β // ¬ p β}) => A β ω) := h2
  obtain ⟨extension_defect, -, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h3
  have hI' : Indep (A a) fun ω (β : {β // p β}) => A β ω := by
    refine (hI.mono (indep_self _) ?_).symm
    intro ω ω' h
    exact congrFun h ⟨a, ha⟩
  exact indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hpi.1 a, extension_defect, hI'⟩

theorem matrix_transform_independent_of_height {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) (y : Fin k → w.A.M.F)
    (R₁ R₂ : ℕ) (h₁ : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R₁) (h₂ : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R₂) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R₁ h₁).mk_step_function_data.support_pair p = (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R₂ h₂).mk_step_function_data.support_pair p := by
  have hd := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R₁ h₁) (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R₂ h₂) rfl p hp
  have h0 : ∑ v, dist ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R₁ h₁).z v) ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R₂ h₂).z v) = 0 :=
    Finset.sum_eq_zero fun v _ => by
      show dist (y v) (y v) = 0
      exact dist_self _
  exact dist_le_zero.mp (hd.trans h0.le)

theorem norm_additive {L : Type*} [valued_complete_lattice L] (x y : step_function_structure_entropy_decomposition_determinant L) : (x ⊞₂ y).is_rat_of = x.is_rat_of ⊞₂ y.is_rat_of := by
  unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
  rw [step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, op_commutativity x (y.translate_step (-y.step_mean)), step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, step_function_structure_entropy_decomposition_determinant.step_add_compose,
    step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, op_commutativity y x]
  congr 1
  ring

theorem scalar_mul_distributes_over_foldr {ι : Type} (c : ℝ≥0) (f : ι → w.A.M.F) (l : List ι) :
    (l.map fun i => c • (f i).is_rat_of).foldr (· ⊞₂ ·) 0 = c • ((l.map f).foldr (· ⊞₂ ·) 0).is_rat_of := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    rw [step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih, norm_additive, normed_smul_metric_space.smul_dist_add]

end spectral_character_approximation.step_function_convolution_height
