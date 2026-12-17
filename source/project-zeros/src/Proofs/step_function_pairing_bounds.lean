module

public import Proofs.euclidean_realization_pairing
public import Proofs.bounded_lattice_norm_limit
public import Proofs.quadrant_measure_gaussian
import Proofs.modular_relation_identities
import Proofs.measure_continuity_integrability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation

theorem integral_z1z2_equals_pq (p q s : ℝ) : ∫ z, z.1 * z.2 ∂gaussian_triangular_measure p q s = p * q := by
  have m := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  have i := m.integrable (by norm_num)
  have sq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using (variance_of_integral_eq_zero (X := fun x => x) aemeasurable_id'
      integral_id_gaussianReal).symm.trans (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) :=
    fun z => by ring
  rw [linear_transform_gaussian_integral p q s (by fun_prop)]
  simp_rw [e]
  rw [integral_add, integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ => x ^ 2),
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y)]
  · simp [sq, integral_id_gaussianReal]
  exacts [(m.integrable_sq.comp_fst _).const_mul _, (i.mul_prod i).const_mul _]

variable {C R J : Type} {r : tagged_rmk C R} {ρ : relation_data_indexed_norm_entropy_fiber r} {c₀ : C} {r₀ : R}

theorem rho_K_lower_bound (ρ : relation_data_indexed_norm_entropy_fiber r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b :=
  (ρ.glb_characterization_of k₀ γ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

theorem le_each_member (ρ : relation_data_indexed_norm_entropy_fiber r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.glb_characterization_of k₀ γ c b).1 ⟨0, le_rfl, by rw [h, zero_mul, sub_zero]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : gaussian_embedding_chernoff r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem rel_U_zero_join_K_eq_one (ρ : relation_data_indexed_norm_entropy_fiber r) (j : J) :
    ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  rw [ρ.M.rel_sup_right_eq_submodule_relation_properties, ρ.rel_U_K_eq_n, ← hc j, h.kernel_pairing_r0_pc hc hr j le_rfl]; simp

variable (W : bounded_lattice_hom_structure ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem sub_module_dim_one (j : J) : W.N.top_val = 1 := by
  rw [← finite_strict_complete_distance.val_eq_M_val, gaussian_measure_step_approximation.sub_val_eq_rel_toReal W le_sup_right, rel_U_zero_join_K_eq_one h hc hr ρ j]; rfl

theorem read_rho_well_defined (j : J) : step_function_props fun b => W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine measurable_filtration_measure.antitone_val_converges (fun a b hab => (W.read Unit).monotone
    (ρ.monotonicity_of_fiber_count_bounds _ _ le_rfl hab)) ((gaussianReal 0 1).map fun z => √(G j j) * z)
    ((memLp_map_measure_iff (by fun_prop) (by fun_prop)).2
      ((memLp_id_gaussianReal' 2 (by norm_num)).const_mul _)) (fun a => ?_) ?_
  · rw [gaussian_measure_step_approximation.read_val_eq_rel_toReal W (rho_K_lower_bound ρ _ _ _ _) (le_each_member ρ _ (hc j) _ _),
      h.measure_rel_pc_base hc hr ρ j, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      Real.exp_zero, one_mul]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [map_measureReal_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      probReal_univ]
    exact sub_module_dim_one h hc hr W j

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
  (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem meet_of_reads_eq (a b : ℝ) : finite_strict_complete_distance.is_pow_of_succ (M := W.N) (W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j') 0 b)) = bivariate_gaussian_probability p q s a b := by
  rw [← gaussian_measure_step_approximation.read_inf_distributes W (rho_K_lower_bound ρ _ _ _ _) (le_each_member ρ _ (hc j) _ _) (rho_K_lower_bound ρ _ _ _ _)
      (le_each_member ρ _ (hc j') _ _), ← finite_strict_complete_distance.val_unfold,
    gaussian_measure_step_approximation.read_val_eq_rel_toReal W (le_inf (rho_K_lower_bound ρ _ _ _ _) (rho_K_lower_bound ρ _ _ _ _))
      (inf_le_left.trans (le_each_member ρ _ (hc j) _ _)), h.measure_rel_infimum_two_pc hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem pairing_of_reads_eq_G {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j') 0 b)) : normed_smul_metric_space.inner_product_form x y = G j j' := by
  have law : step_function_structure_entropy_decomposition_determinant.joint_step_measure x y = gaussian_triangular_measure p q s := step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness x y fun a b => by
    rw [Ici_measure_formula, hx, hy, finite_strict_complete_distance.val_unfold, meet_of_reads_eq h hc hr W hp hq hs]
  rw [step_function_structure_entropy_decomposition_determinant.invariant_x, law, integral_z1z2_equals_pq, hq]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation
