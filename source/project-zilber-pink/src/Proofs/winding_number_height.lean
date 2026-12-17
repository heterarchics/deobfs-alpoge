module
public import Proofs.winding_number_monotonicity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

private theorem polynomial_map_trivial (q : ℕ) (x : Fin (q + 1) → M.W) :
    multiplicative_action_instance M.W (submodule_finite_support_basis K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [mulVec_apply_x, submodule_finite_support_basis]
private theorem truncation_factorization (q : ℕ) : submodule_finite_support_basis K (q + 1) 0 = submodule_finite_support_basis K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [submodule_finite_support_basis, trunc, Matrix.mul_apply, eq_comm]

namespace integral_element_structure
variable (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem recursive_bound_step_filtration_winding_number_lattice (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.bounded_function_def g (q + 1) X ≤
    finite_strict_complete_distance.theta_log_map (M := M) (𝔟.box_sum_over_finite_set (matrix_to_pair g) ⊓ X 0) + 𝔟.bounded_function_def g q fun i => X (i + 1) := by
  set Y : ℕ → M.Sub Unit := fun i => if i = 0 then ⊥ else X i
  have existence_of_differentiable_determinant_function : 𝔟.cons_vector g (q + 1) ⊓ singletons_iInf (fun i : Fin (q + 1) => X i) ⊓ (⊥ : M.Sub Unit).preimage_2 (submodule_finite_support_basis K (q + 1) 0) =
      𝔟.cons_vector g (q + 1) ⊓ singletons_iInf fun i : Fin (q + 1) => Y i := by
    refine Sub.ext fun x => ?_
    simp only [submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, polynomial_map_trivial, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x, pi_mem_iff_forall,
      Fin.forall_fin_succ, Y]
    aesop
  have hY : finite_strict_complete_distance.theta_log_map (M := M) (𝔟.cons_vector g (q + 1) ⊓ singletons_iInf fun i : Fin (q + 1) => Y i) = 𝔟.bounded_function_def g q fun i => X (i + 1) :=
    (𝔟.basis_bot_shift hg (X := Y) (by simp [Y])).trans (by simp [Y])
  have is_unit_preserved_under_ring_map : (𝔟.cons_vector g (q + 1) ⊓ singletons_iInf fun i : Fin (q + 1) => X i).map (submodule_finite_support_basis K (q + 1) 0) ≤
      𝔟.box_sum_over_finite_set (matrix_to_pair g) ⊓ X 0 := by
    refine le_inf ((Sub.sub_map_mono _ inf_le_left).trans_eq ?_) ?_
    · rw [truncation_factorization, ← Sub.sub_map_map_comp, 𝔟.map_trunc_compatibility_filtration_winding_number_lattice_3 hg (by omega), 𝔟.map_one_action_eq hg]
    · rintro _ ⟨x, hx, rfl⟩
      rw [polynomial_map_trivial]
      exact (pi_mem_iff_forall _ x).1 hx.2 0
  rw [bounded_function_def, finite_strict_complete_distance.rank_map_decomposition (submodule_finite_support_basis K (q + 1) 0), existence_of_differentiable_determinant_function, hY]
  gcongr
  exact finite_strict_complete_distance.val_strictMono_x.monotone is_unit_preserved_under_ring_map

theorem sum_bound_by_meets (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.bounded_function_def g q X ≤ ∑ i : Fin q, finite_strict_complete_distance.theta_log_map (M := M) (𝔟.box_sum_over_finite_set (matrix_to_pair g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [basis_zero_index]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.recursive_bound_step_filtration_winding_number_lattice hg q X).trans (by simpa using ih _)

theorem meet_simplification : finite_strict_complete_distance.theta_log_map (𝔟.box_sum_over_finite_set (matrix_to_pair g)) = 𝔟.rank_in_subset := by
  refine 𝔟.norm_of_eq_step_size fun h => hg ?_
  simp_all [matrix_to_pair, Matrix.det_fin_two]

theorem exact_sum_for_threshold_sequence (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.bounded_function_def g q X = ∑ i : Fin q, finite_strict_complete_distance.theta_log_map (M := M) (𝔟.box_sum_over_finite_set (matrix_to_pair g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [𝔟.basis_zero_index]
  | succ q ih =>
    rcases hX 0 with h0 | htop
    · rw [𝔟.basis_bot_shift hg h0, ih fun i => (hX (i + 1)).imp id fun h j hj => h (j + 1) (by omega),
        Fin.sum_univ_succ]
      simp [h0, finite_strict_complete_distance.rank_bot_zero]
    · obtain rfl : X = fun _ => ⊤ := funext fun j => htop j j.zero_le
      simpa [𝔟.basis_zero_index, 𝔟.meet_simplification hg] using
        𝔟.basis_top_linear_increment hg (q := 0) (X := fun _ => ⊤) (fun _ _ => rfl) (q + 1)

theorem linear_bound_by_height (z : M.F) (q : ℕ) : 𝔟.winding_number_def g z q ≤ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.box_sum_over_finite_set (matrix_to_pair g))) z * q := by
  set S := 𝔟.box_sum_over_finite_set (matrix_to_pair g)
  have hc (y : M.F) (a : ℝ) : (const S).integrand_def g q y a = ∑ i : Fin q, finite_strict_complete_distance.theta_log_map (M := M) (S ⊓ y.step (a - i)) := by
    rw [integrand_def, bounded_function_def, const_theta_identity S hg, pi_map_inf, card_pi_unit_eq_sum]
  have h0 (a : ℝ) : 𝔟.integrand_def g q 0 a = (const S).integrand_def g q 0 a := by
    rw [hc, integrand_def, 𝔟.exact_sum_for_threshold_sequence hg]
    intro i
    simp only [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    by_cases h : a - i ≤ 0
    · exact .inr fun j hj => ite_eq_left (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
    · exact .inl (ite_eq_right h)
  rw [← constant_sub_formula hg S, integral_difference_formula, integral_difference_formula]
  refine integral_mono (𝔟.integrable_bezout_difference g q z 0) ((const S).integrable_bezout_difference g q z 0) fun a => ?_
  rw [h0, hc z]
  gcongr
  exact 𝔟.sum_bound_by_meets hg q _

theorem sup_norm_upper_bound (z : M.F) : 𝔟.derivation_image g z ≤ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.box_sum_over_finite_set (matrix_to_pair g))) z :=
  le_of_tendsto (𝔟.bezout_tendsto_limit hg z) (eventually_atTop.2 ⟨1, fun q hq =>
    (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.linear_bound_by_height hg z q)⟩)

end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
