module

public import Proofs.pi_submodule_lattice
import Proofs.graded_step_window
import Proofs.floor_clip_step_function

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

structure pair_with_step_bound (M : finite_strict_complete_distance.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z'
  int : is_step_function_matrix_step_filtration_foundations z R
namespace pair_with_step_bound
variable (c : pair_with_step_bound M)
theorem pair_snd_has_int_bound : is_step_function_matrix_step_filtration_foundations c.z' c.R := step_idempotent_family_filtration.z_prime_satisfies_step_condition c.H_dominates_image c.int
theorem dist_zero_scalar_mul (n : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.H_dominates_image.smul n
def smul (n : ℕ) : pair_with_step_bound M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.dist_zero_scalar_mul n, c.int.smul n⟩
def pair_filter_map (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ singletons_iInf fun _ => c.z.step m) ⊔ singletons_iInf fun _ => c.z.step (m + 1)) ⊓ singletons_iInf fun _ => c.z'.step (-m)
private theorem pair_exists_witness : step_idempotent_family_filtration.step_idempotent_structure c.z c.z' c.R (step_idempotent_family_filtration.exists_step_idempotent_family c.H_dominates_image c.int).choose :=
  (step_idempotent_family_filtration.exists_step_idempotent_family c.H_dominates_image c.int).choose_spec
theorem pair_filter_map_monotone (ι : Type) [Fintype ι] : Monotone (c.pair_filter_map ι) := step_idempotent_family_filtration.sup_step_monotone
theorem pair_filter_map_preserves_measure (ι : Type) [Fintype ι] (S : M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (c.pair_filter_map ι S) = finite_strict_complete_distance.log_cubed_bound S := c.pair_exists_witness.length_preserved_by_graded S
theorem pair_filter_map_top_is_top (ι : Type) [Fintype ι] : c.pair_filter_map ι ⊤ = ⊤ := c.pair_exists_witness.map_top_is_top
theorem comap_bot_is_bot (ι : Type) [Fintype ι] : c.pair_filter_map ι ⊥ = ⊥ := c.pair_exists_witness.projection_of_bot_is_bot_spectral_projection_determinant
theorem comap_map_le_x {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.pair_filter_map ι A).map t ≤ c.pair_filter_map κ (A.map t) := c.pair_exists_witness.map_map_le_map_submodule t A
theorem comap_le_comap_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.pair_filter_map ι (B.reindex_T t) ≤ (c.pair_filter_map κ B).reindex_T t := c.pair_exists_witness.map_comap_le_map_submodule t B
theorem comap_sup_eq_sup_comap {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.pair_filter_map (ι ⊕ κ) (A.Sub_sum B) = (c.pair_filter_map ι A).Sub_sum (c.pair_filter_map κ B) := c.pair_exists_witness.mul_commutes_graded_component_idempotent_decomposition_3 A B
def map_gen_x : finite_strict_complete_distance.submodule_morphism M M where
  full_step_window_sub ι _ := ⟨c.pair_filter_map ι, c.pair_filter_map_monotone ι⟩
  length_preserved_by_graded ι _ := c.pair_filter_map_preserves_measure ι
  map_top_is_top ι _ := c.pair_filter_map_top_is_top ι
  map_le := c.comap_map_le_x
  le_comap := c.comap_le_comap_map
  mul_commutes_graded_component_idempotent_decomposition_3 := c.comap_sup_eq_sup_comap
theorem comap_unit_satisfies_pairing (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' (c.pair_filter_map Unit S) := c.pair_exists_witness.of_unit_submodule_satisfies_property S
theorem comap_unit_eq_self {S : M.Sub Unit} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S) : c.pair_filter_map Unit S = S := c.pair_exists_witness.id_on_unit_submodule h
theorem eval_comap_eq_eval (x : M.F) : inner_product_form (c.map_gen_x.to_module_map x) c.z = inner_product_form x c.z := by
  have law : step_function_structure_entropy_decomposition_determinant.joint_step_measure (c.map_gen_x.to_module_map x) c.z = step_function_structure_entropy_decomposition_determinant.joint_step_measure x c.z := step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b =>
    (step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula x c.z a b).trans (c.pair_exists_witness.invariant_under_graded_component_idempotent_decomposition (x.step a) b).symm
  rw [step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, law]
end pair_with_step_bound

theorem pair_with_step_bound.idempotent_decomposition_from_equivalence (c : pair_with_step_bound M) : ∃ π : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo (π i) ⊤) ∧
    ∀ S : M.Sub Unit, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S ↔ ∀ m, S.map_algEndo (π m) ≤ S :=
  have h := c.pair_exists_witness
  ⟨step_idempotent_family_filtration.stab_sup_pi _, h.idempotent_idempotent, fun _ _ => h.orthogonal_idempotent_symmetric, h.idempotent_sum_equals_one, h.step_decomposition_via_idempotent, h.step_as_supremum_of_idempotents, h.step_prime_as_supremum_of_idempotents,
    h.stab_iff_stabilizes_all_pi⟩
theorem pairing_extension_with_step_bound {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : pair_with_step_bound M, c.R = R ∧ c.z = step_function_truncate R ((δ⁻¹ • n).is_unit_translation θ) ∧
      (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have pos : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ.bot_lt
  have eq := step_idempotent_family_filtration.comp_floor_clip_eq_scaled (θ := θ) (R := R) pos n
  exact ⟨⟨_, _, R, h.comp _ (step_idempotent_family_filtration.floor_clip_is_step_function pos) (step_idempotent_family_filtration.neg_floor_clip_is_step_function pos), eq ▸ exists_bounded_of_nat R _⟩, rfl, eq,
    fun _ => h.mirror_comp_preserves_set _ (step_idempotent_family_filtration.floor_clip_is_step_function pos) (step_idempotent_family_filtration.neg_floor_clip_is_step_function pos), fun _ => step_idempotent_family_filtration.step_of_neg_floor_clip pos n'⟩
theorem pairing_extension {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : pair_with_step_bound M, c.R = R ∧ c.z = step_function_truncate R ((δ⁻¹ • n).is_unit_translation θ) ∧
      ∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S :=
  (pairing_extension_with_step_bound h hδ θ R).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩
end matrix_step_filtration_foundations
namespace probabilistic_independence_bounds
export matrix_step_filtration_foundations (pair_with_step_bound)
end probabilistic_independence_bounds
end entropy_decomposition_determinant
