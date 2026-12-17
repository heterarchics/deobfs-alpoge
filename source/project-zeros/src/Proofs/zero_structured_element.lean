module
public import Proofs.action_distance_zmod_shift
public import Proofs.conditional_projection_equiv
public import Proofs.diophantine_approx_matrices
public import Proofs.modular_approximation_bounds
public import Proofs.convolution_measurable_entropy
public import Proofs.step_function_energy
public import Proofs.scalar_matrix_commute
public import Proofs.projection_orth_decomp
public import Proofs.uniform_random_var_equiv
public import Proofs.independent_family_props
public import Proofs.renaming_agreement_properties
public import Proofs.projection_norm_lipschitz
public import Proofs.equidistribution_relabeling
public import Proofs.ball_truncation_lattice
public import Proofs.dual_span_decomposition
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.kernel_equivariance_local
public import Proofs.admissible_group_action
public import Proofs.joint_measure_shifts
public import Proofs.step_function_integration

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}
namespace matrix_word_data

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem composition_preserves_property_predicate_height_bounds {f : Γ' → Γ} (hf : uniform_fiber_cardinality f) (X : product_finite_type → Γ') (hX : uniform_random_variable X) :
    uniform_random_variable fun o => f (X o) :=
  hX.comp hf

def preimage_2 (f : Γ' → Γ) (hf : uniform_fiber_cardinality f) (y : approximation_data_field_sieve_construction w Γ) : approximation_data_field_sieve_construction w Γ' :=
  y.preimage_2 f (composition_preserves_property_predicate_height_bounds hf)

end Comap

section Zero

variable {Γ : Type} [Fintype Γ]

theorem zero_element_equivalence : Eqv fun _ : product_finite_type → Γ => (0 : w.A.M.F) := by
  intro g _ _
  exact smul_zero_eq_zero_indexed_family_kernel_3 g

theorem zero_mean_is_zero : (0 : w.A.M.F).step_mean = 0 :=
  step_function_structure_entropy_decomposition_determinant.F_map_mean_zero

theorem zero_fixes_every_X (X : product_finite_type → Γ) : stabilizer_of_coloring X (0 : w.A.M.F) := by
  intro g _
  exact smul_zero_eq_zero_indexed_family_kernel_3 g

def zero_2 : approximation_data_field_sieve_construction w Γ where
  Y _ := 0
  eqv := zero_element_equivalence
  mean _ _ := zero_mean_is_zero
  fix X _ := zero_fixes_every_X X

def add (y y' : approximation_data_field_sieve_construction w Γ) : approximation_data_field_sieve_construction w Γ := y.cycle_add y'

end Zero

section section_start_2_2

variable {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem tow_mean_of_local_zero (Z : product_finite_type → Θ) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) : (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z).step_mean = 0 :=
  (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)).1

theorem equivalence_of_perturbed_element (ρ : ℝ≥0) (φ : Γ → Θ) (y : approximation_data_field_sieve_construction w Γ) :
    Eqv fun X : product_finite_type → Γ => y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o) := by
  intro g X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  simp only
  rw [smul_add_distributive, smul_comm, W_equivariance g hL, y.eqv g X hX]
  rfl

theorem perturbed_mean_is_zero (ρ : ℝ≥0) (φ : Γ → Θ) (y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    (y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)).step_mean = 0 := by
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, y.mean X hX, tow_mean_of_local_zero _ hL, mul_zero, add_zero]

theorem perturbed_fixes_X (ρ : ℝ≥0) (φ : Γ → Θ) (y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    stabilizer_of_coloring X (y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) := by
  have h₁ := y.fix X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  have h₂ : stabilizer_of_coloring X (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) :=
    (W_Z_satisfies_predicate hL).mono fun ω ω' h => congrArg φ h
  intro g hg
  rw [smul_add_distributive, smul_comm, h₁ g hg, h₂ g hg]

def perturbed_element_construction (ρ : ℝ≥0) (φ : Γ → Θ) (y : approximation_data_field_sieve_construction w Γ) : approximation_data_field_sieve_construction w Γ where
  Y X := y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)
  eqv := equivalence_of_perturbed_element ρ φ y
  mean := perturbed_mean_is_zero ρ φ y
  fix := perturbed_fixes_X ρ φ y

end section_start_2_2

section Push

variable {Γ Φ : Type} [Fintype Γ] [Fintype Φ]

open Classical in
def pushforward_map_predicate_height_bounds (y : approximation_data_field_sieve_construction w (Γ × Φ)) (X : product_finite_type → Γ) : w.A.M.F :=
  if h : ∃ U : product_finite_type → Φ, uniform_random_variable (shifted_pair X U) then preserves_truncation X (y.Y (shifted_pair X h.choose)) else 0

theorem pushforward_map_eq (y : approximation_data_field_sieve_construction w (Γ × Φ)) (X : product_finite_type → Γ) (U : product_finite_type → Φ) (h : uniform_random_variable (shifted_pair X U)) :
    pushforward_map_predicate_height_bounds y X = preserves_truncation X (y.Y (shifted_pair X U)) := by
  have hex : ∃ U : product_finite_type → Φ, uniform_random_variable (shifted_pair X U) := ⟨U, h⟩
  rw [pushforward_map_predicate_height_bounds, dif_pos hex]
  obtain ⟨g, h_g_le_x, hgU⟩ := uniform_random_variable.conj_pair_local hex.choose_spec h
  have hfix : stabilizer_of_coloring X (preserves_truncation X (y.Y (shifted_pair X hex.choose))) := field_lifting_and_implicit_function.holds_for_shifted X _
  have hp : loc_action g (shifted_pair X hex.choose) = shifted_pair (loc_action g X) (loc_action g hex.choose) := rfl
  calc preserves_truncation X (y.Y (shifted_pair X hex.choose))
      = g • preserves_truncation X (y.Y (shifted_pair X hex.choose)) := (hfix g h_g_le_x).symm
    _ = preserves_truncation (loc_action g X) (g • y.Y (shifted_pair X hex.choose)) := barycenter_equivariance_probabilistic_independence_bounds_3 g X _
    _ = preserves_truncation X (y.Y (shifted_pair X U)) := by rw [y.eqv g _ hex.choose_spec, hp, h_g_le_x, hgU]

theorem pushforward_map_equivariant (y : approximation_data_field_sieve_construction w (Γ × Φ)) : Eqv (pushforward_map_predicate_height_bounds y) := by
  intro g X hX
  by_cases hex : ∃ U : product_finite_type → Φ, uniform_random_variable (shifted_pair X U)
  · obtain ⟨U, hU⟩ := hex
    have hp : loc_action g (shifted_pair X U) = shifted_pair (loc_action g X) (loc_action g U) := rfl
    have hU' : uniform_random_variable (shifted_pair (loc_action g X) (loc_action g U)) := by rw [← hp]; exact hU.loc_action g
    rw [pushforward_map_eq y X U hU, pushforward_map_eq y _ _ hU', barycenter_equivariance_probabilistic_independence_bounds_3, y.eqv g _ hU, hp]
  · have hex' : ¬ ∃ U : product_finite_type → Φ, uniform_random_variable (shifted_pair (loc_action g X) U) := by
      rintro ⟨U', hU'⟩
      apply hex
      refine ⟨loc_action g⁻¹ U', ?_⟩
      have hu := hU'.loc_action g⁻¹
      have hp : loc_action g⁻¹ (shifted_pair (loc_action g X) U') = shifted_pair (loc_action g⁻¹ (loc_action g X)) (loc_action g⁻¹ U') := rfl
      rwa [hp, kernel_distance_bounds.group_action_cancel] at hu
    rw [pushforward_map_predicate_height_bounds, dif_neg hex, pushforward_map_predicate_height_bounds, dif_neg hex', smul_zero_eq_zero_indexed_family_kernel_3]

theorem pushforward_map_mean_zero (y : approximation_data_field_sieve_construction w (Γ × Φ)) (X : product_finite_type → Γ) (hX : uniform_random_variable X) : (pushforward_map_predicate_height_bounds y X).step_mean = 0 := by
  by_cases hex : ∃ U : product_finite_type → Φ, uniform_random_variable (shifted_pair X U)
  · obtain ⟨U, hU⟩ := hex
    rw [pushforward_map_eq y X U hU]
    exact field_lifting_and_implicit_function.zero_component_preserved X (y.mean _ hU)
  · rw [pushforward_map_predicate_height_bounds, dif_neg hex]
    exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero

theorem pushforward_map_fixpoint (y : approximation_data_field_sieve_construction w (Γ × Φ)) (X : product_finite_type → Γ) (hX : uniform_random_variable X) : stabilizer_of_coloring X (pushforward_map_predicate_height_bounds y X) := by
  by_cases hex : ∃ U : product_finite_type → Φ, uniform_random_variable (shifted_pair X U)
  · obtain ⟨U, hU⟩ := hex
    rw [pushforward_map_eq y X U hU]
    exact field_lifting_and_implicit_function.holds_for_shifted X _
  · rw [pushforward_map_predicate_height_bounds, dif_neg hex]
    intro g _
    exact smul_zero_eq_zero_indexed_family_kernel_3 g

def push (y : approximation_data_field_sieve_construction w (Γ × Φ)) : approximation_data_field_sieve_construction w Γ where
  Y := pushforward_map_predicate_height_bounds y
  eqv := pushforward_map_equivariant y
  mean := pushforward_map_mean_zero y
  fix := pushforward_map_fixpoint y

end Push

section definable_set_via_polynomials

variable {Γ : Type} [Fintype Γ]

theorem scaled_tower_equivariant (θ : ℝ≥0) (y : approximation_data_field_sieve_construction w Γ) : Eqv fun X => step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (y.Y X) := by
  intro g X hX
  simp only
  rw [flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ((y.fix X hX).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hX.1) θ, y.eqv g X hX]

theorem scaled_tower_mean_zero_predicate_height_bounds (θ : ℝ≥0) (y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (y.Y X)).step_mean = 0 := by
  unfold probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps
  split_ifs with h
  · have hn : (indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant h.choose).step_mean = 0 :=
      (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (entropy_decomposition_determinant.probabilistic_independence_bounds.top_level_finset_satisfies_property h.choose)).1
    refine field_lifting_and_implicit_function.zero_component_preserved _ ?_
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, y.mean X hX, hn, mul_zero, add_zero]
  · exact y.mean X hX

theorem scaled_tower_fixpoint (θ : ℝ≥0) (y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    stabilizer_of_coloring X (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (y.Y X)) :=
  flow_preserves_measurability hX.1 (y.fix X hX) θ

def scale_tower (θ : ℝ≥0) (y : approximation_data_field_sieve_construction w Γ) : approximation_data_field_sieve_construction w Γ where
  Y X := step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (y.Y X)
  eqv := scaled_tower_equivariant θ y
  mean := scaled_tower_mean_zero_predicate_height_bounds θ y
  fix := scaled_tower_fixpoint θ y

end definable_set_via_polynomials

end matrix_word_data
end spectral_character_approximation
