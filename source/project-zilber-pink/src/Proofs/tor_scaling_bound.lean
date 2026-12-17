import Proofs.witt_operator_conjecture


open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski

namespace torus_twist_bound
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem tor_scaling_bound {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : filtration_pair M}
    (hC : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun b : Bool => if b then N₂.up else N₁.up) (fun b => if b then N₂.bounded_of_succ else N₁.bounded_of_succ))
    {y : M.F} (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (N₁.up ⊞₂ N₂.up) (N₁.bounded_of_succ ⊞₂ N₂.bounded_of_succ) y) {c : ℝ} (hF : N₁.bounded_lattice_approximation p D c y) (t : Kˣ) :
    witt_congruence_pair (units_to_order_iso_sub (N₁.tor p D t⁻¹) • y) (units_to_order_iso_sub (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.exists_C
  have H₁ : measurable_sq_integrable C fun q => q false :=
    ⟨measurable_pi_apply _, measurable_filtration_measure.cell_indicator_is_Lp2 C (measurable_pi_apply _) fun a => (coord false a).1⟩
  have H₂ : measurable_sq_integrable C fun q => q true :=
    ⟨measurable_pi_apply _, measurable_filtration_measure.cell_indicator_is_Lp2 C (measurable_pi_apply _) fun a => (coord true a).1⟩
  have e₁ : element_from_sq_integrable H₁ = N₁ := uniqueness_of_graded_object H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : element_from_sq_integrable H₂ = N₂ := uniqueness_of_graded_object H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (element_from_sq_integrable (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.tag_of _ = C.tag_of _ ⊞₂ C.tag_of _
    rw [← C.lp_to_step_additive]
    exact congrArg C.tag_of eL
  have bounded_of_succ : (element_from_sq_integrable (H₁.add H₂)).bounded_of_succ = N₁.bounded_of_succ ⊞₂ N₂.bounded_of_succ := by
    rw [← e₁, ← e₂]
    show C.tag_of _ = C.tag_of _ ⊞₂ C.tag_of _
    rw [← C.lp_to_step_additive, ← neg_add]
    exact congrArg (fun f => C.tag_of (-f)) eL
  have transitive_via : (element_from_sq_integrable (H₁.add H₂)).good_matrix_predicate y := by
    show step_function_structure_entropy_decomposition_determinant.good_matrix_predicate _ _ y
    rw [up, bounded_of_succ]
    exact hk
  have F₀ : (element_from_sq_integrable (H₁.add H₂)).bounded_lattice_approximation p D 0 y := filtration_pair.bounded_lattice_approximation.zero_base_norm_bound_properties transitive_via
  have F₁ : (element_from_sq_integrable H₁).bounded_lattice_approximation p D c y := e₁ ▸ hF
  have F₂ : (element_from_sq_integrable H₂).bounded_lattice_approximation p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := product_filtration_bound_module_map_teichmuller H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [factors_through_composition H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : units_to_order_iso_sub ((element_from_sq_integrable (H₁.add H₂)).tor p D t) • y = y :=
    unit_action_trivial_on_full_stabilizer fun a => by rw [filtration_pair.tor_coe]; exact filtration_pair.stab_of_distinguished (transitive_via a) _
  have Z_satisfies_relation := torsion_filtration_bound H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at Z_satisfies_relation
  have := Z_satisfies_relation.symm.smul (units_to_order_iso_sub (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end torus_twist_bound
end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
