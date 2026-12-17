module

public import Proofs.weighted_sum_integral_bounds

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.gaussian_integral_characterization
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem matrix_factorization_with_zero_constraint (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : finite_strict_complete_distance.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v (fun k => (a k).elim ⊤ (step_sub_unit y)) =
        weighted_sup_of_submodules v' fun k => (a' k).elim ⊤ (step_sub_unit fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := rational_matrix_integer_clearing_entropy_decomposition_determinant.{u} v
  refine ⟨fun j k => if ∃ p ∈ a k, Z p.1 ∧ 0 < p.2 then 0 else w j k,
    fun k => (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2), fun P y hy => ?_⟩
  rw [hw, ← matrix_sub_unit_commutes]
  refine iSup_congr fun k => ?_
  beta_reduce
  rcases a k with _ | ⟨x, b⟩
  · simp
  by_cases hx : Z x
  · rcases le_or_gt b 0 with hb | hb
    · simp [hx, hb, hb.not_gt, step_sub_unit, hy x hx, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    · simp only [hx, hb, hb.not_ge, step_sub_unit, hy x hx, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, Option.elim_some, Option.mem_def,
        Option.some.injEq, exists_eq_left', and_self, ite_true, ite_false, Int.cast_zero, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled,
        matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3]
      exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_zero _).symm
  · simp [hx, step_sub_unit]

theorem tendsto_limit_of_constrained_evaluations {I : Type*} (l : Filter I) (M : I → finite_strict_complete_distance.{u} ℚ) (hM : ∀ i, (M i).top_val = 1)
    (y : ∀ i, A → (M i).F) (N : finite_strict_complete_distance.{u} ℚ) (hN : N.top_val = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (weight_level_equals_N : ∀ a, ¬Z a → ∀ b, (z a).C_measure_equals {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      has_standard_column_property v → Tendsto (fun i => integrated_counting_function v (fun k => y i (a k)) β) l (𝓝 (integrated_counting_function v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => finite_strict_complete_distance.log_cubed_bound (M := M i) (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun k => (a k).elim ⊤ (step_sub_unit (y i)))) l
      (𝓝 (finite_strict_complete_distance.log_cubed_bound (M := N) (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun k => (a k).elim ⊤ (step_sub_unit z)))) := by
  obtain ⟨v', a', e⟩ := matrix_factorization_with_zero_constraint.{u} Z v a
  rw [e N z hz]
  refine (tendsto_step_function_limit (A := {a // ¬Z a}) l M hM (fun i a => y i a.1) N hN (fun a => z a.1)
    (fun a => weight_level_equals_N a.1 a.2) (fun w c β hw => ?_) v' a').congr fun i => by rw [e (M i) (y i) (hy i)]
  have read : ∀ {P : finite_strict_complete_distance.{u} ℚ} (x : A → P.F), x a₀ = 0 →
      (fun k => (c k).elim 0 fun a => x a.1) = fun k => x ((c k).elim a₀ Subtype.val) := fun x hx =>
    funext fun k => by cases c k <;> simp [hx]
  rw [read z (hz a₀ h₀)]
  exact (h w _ β hw).congr fun i => by rw [read (y i) (hy i a₀ h₀)]

theorem evaluation_invariance_under_homomorphism {K : Type} [Field K] {M N : finite_strict_complete_distance.{u} K} {φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2} (hφ : finite_strict_complete_distance.preserves_length φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun k => finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (y k)) β = integrated_counting_function v y β := by
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [counting_function_with_offset, matrix_sub_unit_commutes, matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image, finite_strict_complete_distance.isometry_step_commutes, ← φ.hom_commutes_with_smul_span, ← φ.hom_map_finset_sup_hom_submodule_lattice_action_2, hφ ρ]

end entropy_decomposition_determinant.gaussian_integral_characterization
