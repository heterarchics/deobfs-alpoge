module
public import Proofs.cone_eval_mod_p
public import Proofs.cone_measure_telescoping
public import Proofs.witt_vector_frobenius
public import Proofs.cone_construction_properties
public import Proofs.good_matrix_transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.identity_matrix_row_update
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)

variable {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : encoding_function_type W (m + 1)} {Z : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1))}

theorem sum_smul_identity_matrix_eq (u : Fin (r + 1) → witt_vector_over_Zp p) :
    ∑ k, u k • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) k = u := by
  funext l
  simp [Finset.sum_apply, Matrix.one_apply]

theorem update_row_identity_unit (i : Fin (r + 1)) (u : Fin (r + 1) → witt_vector_over_Zp p) (hu : u i = 1) :
    matrix_linear_independent ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).updateRow i u) := by
  apply spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) i u
  rw [sum_smul_identity_matrix_eq] at h
  rw [h, hu, Matrix.det_one, one_smul]
  exact isUnit_one

theorem update_row_eval_eq_identity (hξ : full_level_property S U lam m ξ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (i : Fin (r + 1))
    (v : Fin (r + 1) → witt_vector_over_Zp p) (boolean_component_weight : v i = 1) (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0)
    (ha : ∀ l j, a (l, j) = a (i, j)) :
    ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).updateRow i v) a = ξ Z 1 a ∧
      matrix_linear_independent ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).updateRow i v) := by
  have key : ∀ s : Finset (Fin (r + 1)), i ∉ s →
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) γ)) a = ξ Z 1 a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [Matrix.updateRow_eq_self]
    | @insert γ s hγs ih =>
      intro hi
      have h_lt_self : γ ≠ i := fun h => hi (h ▸ Finset.mem_insert_self γ s)
      have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      obtain ⟨M, hM⟩ : ∃ M, M = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) γ) := ⟨_, rfl⟩
      have hframe : matrix_linear_independent M := by
        rw [hM]
        refine update_row_identity_unit i _ ?_
        simp [Finset.sum_apply, Matrix.one_apply, his]
      have h_pos_zero_two : (fun j => a (γ, j)) = fun j => a (i, j) := funext (ha γ)
      have h_approx_cond_14 := hξ.2.rel_update Z M a i γ 0 (v γ) h_lt_self.symm one_point_weighted_sum_probabilistic_independence_bounds hframe (fun m => by simp only [h_pos_zero_two, add_zero, le_refl])
      have h_matrix_def_2 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) i + ∑ x ∈ insert γ s, v x • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) x) =
          M.updateRow i (M i + ((p : witt_vector_over_Zp p) ^ 0 * v γ) • M γ) := by
        rw [hM, Matrix.updateRow_idem, Matrix.updateRow_self, Matrix.updateRow_ne h_lt_self,
          Finset.sum_insert hγs, pow_zero, one_mul]
        congr 1
        abel
      have h2 : ξ Z M a = ξ Z 1 a := by
        rw [hM]
        exact ih his
      rw [h_matrix_def_2]
      exact h_approx_cond_14.trans h2
  have hv' : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) i + ∑ γ ∈ Finset.univ.erase i, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) γ = v := by
    conv_rhs => rw [← sum_smul_identity_matrix_eq v]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), boolean_component_weight, one_smul]
  refine ⟨?_, update_row_identity_unit i v boolean_component_weight⟩
  rw [← hv']
  exact key _ (by simp)

end spectral_character_approximation.cone_evaluation_bounds.identity_matrix_row_update
