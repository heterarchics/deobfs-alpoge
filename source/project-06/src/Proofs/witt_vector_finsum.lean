import Proofs.det_congruence_pmod

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace det_scalar_compatibility

variable {p : ℕ} [Fact p.Prime]

theorem rename_mul {Γ : Type} (a b : exists_renaming_subgroup) (Z : product_finite_type → Γ) : loc_rename (a * b) Z = loc_rename a (loc_rename b Z) :=
  rfl

theorem one_scalar_witt_vector_identity {m : ℕ} (v : witt_vector_finsupp p) : witt_vector_group_action (1 : transfer_structure_congruence p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_over_Zp p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold witt_vector_group_action
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [witt_vector_of_poly, single_finsupp_probabilistic_independence_bounds, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem finsum_zero_eq_zero {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) : witt_vector_finsupp_sum r 0 = 0 := by
  simp [witt_vector_finsupp_sum, Finsupp.finsetSum_apply, decode_node]

theorem finfun_eval_at_index {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) (k : A) : witt_vector_finsupp_sum r (decode_node A k) = r k := by
  simp only [witt_vector_finsupp_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((decode_node A).injective.ne hb)) (by simp), ite_eq_left rfl]

theorem finsum_nonzero_has_support {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) (l : ℕ) (h : witt_vector_finsupp_sum r l ≠ 0) :
    ∃ k, decode_node A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [witt_vector_finsupp_sum, Finsupp.finsetSum_apply, hl]

theorem matrix_row_finsum_property {A σ : Type} [Fintype A] {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w) (α : σ) :
    (witt_vector_finsupp_sum (w α)).witt_vector_is_unit_coeff := by
  have kernel_nonzero : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact kernel_nonzero (funext h)
  exact ⟨decode_node A l, by rw [finfun_eval_at_index]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end det_scalar_compatibility

open det_scalar_compatibility in
theorem namespace_holds_witt_vector_fundamentals : det_scalar_compatibility := by
  intro hC hM p _ _ W _ D S U lam m hU hUI h_theta_param R A σ _ _ _ Z w a g morphism_evaluation_at_points hw
  have hZ' : uniform_random_variable (fun ω α => loc_rename g (fun ω α => Z α ω) ω α) := morphism_evaluation_at_points.loc_rename g
  have line : ∀ α (j : Fin (m + 1)), (g * module_action_property m Z) • map_field_element R.hφ (R.Λ.line (witt_vector_finsupp_sum (w α)) ((j : ℕ) + 1)) =
      module_action_property m (fun α => loc_rename g (Z α)) • map_field_element R.hφ (R.Λ.line (witt_vector_finsupp_sum (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI h_theta_param R (module_action_property m fun α => loc_rename g (Z α)) (g * module_action_property m Z) 1 (witt_vector_finsupp_sum (w α))
      ((j : ℕ) + 1) (finsum_zero_eq_zero _) (matrix_row_finsum_property hw α) (by omega) rfl (one_smul_2 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := finsum_nonzero_has_support _ l hl
        rw [rename_mul, hC p m Z morphism_evaluation_at_points k]
        exact (hC p m (fun α => loc_rename g (Z α)) hZ' k).symm)
    rwa [one_scalar_witt_vector_identity] at key
  unfold build_multilinear_map_from_structure
  rw [smul_smul, probabilistic_independence_bounds.smul_finsum_x, probabilistic_independence_bounds.smul_finsum_x]
  congr 1
  funext α
  rw [probabilistic_independence_bounds.smul_finsum_x, probabilistic_independence_bounds.smul_finsum_x]
  congr 1
  funext j
  rw [smul_comm (g * module_action_property m Z), smul_comm (module_action_property m _), line α j]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
