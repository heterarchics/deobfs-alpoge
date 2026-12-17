module
public import Proofs.pi_map_submodule_rank
import Proofs.step_window_graded_submodule
import Proofs.floor_clamp_monotone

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
  weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z'
  int : is_step_function_matrix_step_filtration_foundations z R
namespace pair_with_step_bound
variable (c : pair_with_step_bound M)
private theorem pair_exists_witness : step_idempotent_family_filtration.step_idempotent_structure c.z c.z' c.R (step_idempotent_family_filtration.exists_idempotent_family c.weight_inverse_exists c.int).choose :=
  (step_idempotent_family_filtration.exists_idempotent_family c.weight_inverse_exists c.int).choose_spec
theorem pair_snd_has_int_bound : is_step_function_matrix_step_filtration_foundations c.z' c.R := step_idempotent_family_filtration.z_prime_satisfies_R c.weight_inverse_exists c.int
theorem antipodal_smul (n : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.weight_inverse_exists.smul n
def smul (n : ℕ) : pair_with_step_bound M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.antipodal_smul n, c.int.smul n⟩
def chain_equals (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ singletons_iInf fun _ => c.z.step m) ⊔ singletons_iInf fun _ => c.z.step (m + 1)) ⊓ singletons_iInf fun _ => c.z'.step (-m)
theorem cardinal_monotone (ι : Type) [Fintype ι] : Monotone (c.chain_equals ι) := fun _ _ h => step_idempotent_family_filtration.monotone_of_graded_component h
theorem pair_filter_map_preserves_measure (ι : Type) [Fintype ι] (S : M.Sub ι) : finite_strict_complete_distance.theta_log_map (c.chain_equals ι S) = finite_strict_complete_distance.theta_log_map S := c.pair_exists_witness.length_preserved_by_graded S
theorem pair_filter_map_top_is_top (ι : Type) [Fintype ι] : c.chain_equals ι ⊤ = ⊤ := c.pair_exists_witness.quotient_top_decomposition
theorem comap_bot_is_bot (ι : Type) [Fintype ι] : c.chain_equals ι ⊥ = ⊥ := c.pair_exists_witness.determinant_bot_eq_bot
theorem comap_map_le_x {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.chain_equals ι A).map t ≤ c.chain_equals κ (A.map t) := c.pair_exists_witness.saturated_map_le t A
theorem comap_le_comap_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.chain_equals ι (B.preimage_2 t) ≤ (c.chain_equals κ B).preimage_2 t := c.pair_exists_witness.map_comap_le_map_submodule t B
theorem comap_sup_eq_sup_comap {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.chain_equals (ι ⊕ κ) (A.sum_submodule B) = (c.chain_equals ι A).sum_submodule (c.chain_equals κ B) := c.pair_exists_witness.saturated_commutes_with_quotient A B
def map_gen_x : finite_strict_complete_distance.chain_transfer_class M M where
  to_onnf_abbrev ι _ := ⟨c.chain_equals ι, c.cardinal_monotone ι⟩
  length_preserved_by_graded ι _ := c.pair_filter_map_preserves_measure ι
  quotient_top_decomposition ι _ := c.pair_filter_map_top_is_top ι
  map_le := c.comap_map_le_x
  le_comap := c.comap_le_comap_map
  saturated_commutes_with_quotient := c.comap_sup_eq_sup_comap
theorem comap_unit_satisfies_pairing (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' (c.chain_equals Unit S) := c.pair_exists_witness.saturated_is_complemented S
theorem comap_unit_eq_self {S : M.Sub Unit} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S) : c.chain_equals Unit S = S := c.pair_exists_witness.saturated_eq_self_if_complemented h
theorem isometry_preserves_dist_via_between (x : M.F) : fin_sum_inclusion (c.map_gen_x.to_module_map x) c.z = fin_sum_inclusion x c.z := by
  have key : ∀ S : M.Sub Unit, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (step_idempotent_family_filtration.to_onnf_abbrev c.z c.z' S)) c.z = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) c.z :=
      fun S => by
    have h₁ := c.int.meet_val_sum_identity (step_idempotent_family_filtration.to_onnf_abbrev c.z c.z' S)
    rw [c.pair_exists_witness.length_preserved_by_graded, Finset.sum_congr rfl fun i _ => c.pair_exists_witness.dim_saturated_step_eq_real S _] at h₁
    linarith [c.int.meet_val_sum_identity S]
  rw [step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps]
  simp only [show ∀ a, (c.map_gen_x.to_module_map x).step a = step_idempotent_family_filtration.to_onnf_abbrev c.z c.z' (x.step a) from fun _ => rfl,
    key]
end pair_with_step_bound

theorem pair_with_step_bound.idempotent_step_decomposition (c : pair_with_step_bound M) : ∃ π : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (π i) ⊤) ∧
    ∀ S : M.Sub Unit, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S ↔ ∀ m, S.sub_map_by_endomorphism (π m) ≤ S :=
  ⟨step_idempotent_family_filtration.div_nat_map _, c.pair_exists_witness.diff_idempotent, fun _ _ h => c.pair_exists_witness.orthogonal_idempotents_vanish h, c.pair_exists_witness.sum_idempotents_eq_one,
    c.pair_exists_witness.annihilator_step_decomposition, c.pair_exists_witness.step_as_sup_annihilators, c.pair_exists_witness.step_prime_as_sup_annihilators, c.pair_exists_witness.equality_characterization⟩
theorem chain_approximation_with_step_bound {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : pair_with_step_bound M, c.R = R ∧ c.z = trunc_id_of_bounded R ((δ⁻¹ • n).translate_step θ) ∧
      (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have h_delta_prime_bound : (0 : ℝ) < δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)
  have hφ := step_idempotent_family_filtration.function_satisfies_property_step_idempotent_family_filtration (θ := θ) (R := R) h_delta_prime_bound
  have hφ' := step_idempotent_family_filtration.negated_reflection_satisfies_property (θ := θ) (R := R) h_delta_prime_bound
  rw [← step_idempotent_family_filtration.composition_evaluation_formula h_delta_prime_bound n]
  have int : is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.comp _ hφ n) R := step_idempotent_family_filtration.composition_evaluation_formula h_delta_prime_bound n ▸ trunc_satisfies_bound R _
  exact ⟨⟨_, _, R, h.comp _ hφ hφ', int⟩, rfl, rfl, fun S hS => h.invariant_under_reparametrization _ hφ hφ' hS,
    fun m lo hi => step_idempotent_family_filtration.step_supremum_identity h_delta_prime_bound n' lo hi⟩
theorem exists_C {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : pair_with_step_bound M, c.R = R ∧ c.z = trunc_id_of_bounded R ((δ⁻¹ • n).translate_step θ) ∧
      ∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S :=
  (chain_approximation_with_step_bound h hδ θ R).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
end matrix_step_filtration_foundations
namespace probabilistic_independence_bounds
export matrix_step_filtration_foundations (pair_with_step_bound)
end probabilistic_independence_bounds
end entropy_decomposition_determinant
