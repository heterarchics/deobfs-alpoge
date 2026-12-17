module

public import Proofs.gaussian_embedding_measures
public import Proofs.lattice_hom_norm_duality
public import Proofs.gaussian_measure_approximation
import Proofs.subobject_lattice_measure
import Proofs.measure_tendsto_sublevel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation

theorem integral_product_measure (p q s : ℝ) : ∫ z, z.1 * z.2 ∂gaussian_triangular_measure p q s = p * q := by
  have sq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have one : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable one_le_two
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have form : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) := fun z => by ring
  rw [gaussian_triangular_integral_change_of_vars p q s (f := fun z => z.1 * z.2) (by fun_prop)]
  simp only [form]
  rw [integral_add ((sq.comp_fst _).const_mul _) ((one.mul_prod one).const_mul _), integral_const_mul,
    integral_const_mul, integral_prod_mul (fun t : ℝ => t) fun t : ℝ => t, integral_fun_fst fun t : ℝ => t ^ 2, second]
  simp

variable {C R J : Type} {r : tagged_rmk C R} {ρ : relation_data_indexed_norm_entropy_fiber r} {c₀ : C} {r₀ : R}

theorem k_bound_le (ρ : relation_data_indexed_norm_entropy_fiber r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.K k₀ ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b :=
  (ρ.is_glb_fiber_count_bounds k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem le_each_member (ρ : relation_data_indexed_norm_entropy_fiber r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.is_glb_fiber_count_bounds k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero, h]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : gaussian_embedding_chernoff r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem rel_measure_origin_eq_one (ρ : relation_data_indexed_norm_entropy_fiber r) (j : J) : ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  have one := h.one_eq_mk_zero_zero_gamma_ordered_group_construction hc hr j le_rfl 0 0
  rw [hc] at one
  simp [ρ.M.rel_sup_right, ρ.rel_U_K_eq, one]

variable (W : algebraic_cocycle_data ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem m_invariant_equals_one_step_function_valuation (j : J) : W.N.top_val = 1 := by
  rw [← finite_strict_complete_distance.val_eq_M_val, gaussian_measure_step_approximation.norm_sub_equals_rel_toReal W le_sup_right, rel_measure_origin_eq_one h hc hr ρ j, ENNReal.toReal_one]

theorem read_is_well_defined (j : J) : step_function_props fun b => W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine measurable_filtration_measure.antitone_measure_continuity (fun _ _ hb => (W.read Unit).mono (ρ.monotone_fiber_count_bounds _ _ le_rfl hb))
    ((gaussianReal 0 1).map fun z => √(G j j) * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 ((memLp_id_gaussianReal 2).const_mul _)
  · rw [gaussian_measure_step_approximation.read_val_equals_rel_toReal W (k_bound_le ρ _ _ _ _) (le_each_member ρ _ (hc j) _ _), h.rel_measure_single hc hr, Real.exp_zero, one_mul,
      map_measureReal_apply (by fun_prop) measurableSet_Ici]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [finite_strict_complete_distance.val_eq_M_val, m_invariant_equals_one_step_function_valuation h hc hr W j, probReal_univ]

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem meet_of_reads_eq_formula (a b : ℝ) : finite_strict_complete_distance.log_cubed_bound (M := W.N) (W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j') 0 b)) = bivariate_gaussian_probability p q s a b := by
  rw [← gaussian_measure_step_approximation.read_preserves_meet W (k_bound_le ρ _ _ _ _) (le_each_member ρ _ (hc j) _ _) (k_bound_le ρ _ _ _ _) (le_each_member ρ _ (hc j') _ _),
    ← finite_strict_complete_distance.val_unfold, gaussian_measure_step_approximation.read_val_equals_rel_toReal W (le_inf (k_bound_le ρ _ _ _ _) (k_bound_le ρ _ _ _ _))
      (inf_le_left.trans (le_each_member ρ _ (hc j) _ _)), h.rel_measure_two_index_intersection hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem pairing_of_reads_eq_G {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j') 0 b)) : normed_smul_metric_space.inner_product_form x y = G j j' := by
  have law : step_function_structure_entropy_decomposition_determinant.joint_step_measure x y = gaussian_triangular_measure p q s := step_function_structure_entropy_decomposition_determinant.pair_measure_unique x y fun a b => by
    rw [quadrant_measure_formula, hx, hy, finite_strict_complete_distance.val_unfold, meet_of_reads_eq_formula h hc hr W hp hq hs]
  rw [step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, law, integral_product_measure, hq]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation
