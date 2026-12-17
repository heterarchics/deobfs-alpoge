module

public import Proofs.step_filtration_morphism
public import Proofs.poly_degree_bounds_2
import Proofs.filtration_qth_power_scaling

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace pair_valuation_existence
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem hasse_deriv_mul_X_levniz (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, ← add_assoc, coeff_X_mul,
      Nat.choose_succ_succ' (n + 1 + j) j, show n + (j + 1) = n + 1 + j by ring, Nat.cast_add]
    ring

theorem hasse_deriv_linear_mul_levniz (α β : K) (j : ℕ) (f : K[X]) : hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, hasse_deriv_mul_X_levniz,
    smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem linear_factor_power_divisibility (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    rw [pow_succ' _ i, mul_assoc, hasse_deriv_linear_mul_levniz, mul_add]
    refine dvd_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_dvd_mul_left _ (ih (j + 1))
    · rw [pow_succ' _ j, mul_assoc, mul_left_comm _ (C α)]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih j) _)

def modified_hasse_deriv_operator (D : matrix_step_function_data_structure M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, matrix_row_to_poly (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem modified_hasse_deriv_eval (D : matrix_step_function_data_structure M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    modified_hasse_deriv_operator D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, matrix_row_to_poly (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem modified_hasse_deriv_degree_bound (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    (modified_hasse_deriv_operator D v₀ j f).degree < (e + j * (k - 2) : ℕ) := degree_lt_of_conditional_natDegree fun kernel_nonzero => by
  have h₀ : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul kernel_nonzero
  have h₁ : j ≤ f.natDegree := not_lt.1 fun h => h₀ (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h₂ : f.natDegree < e := (natDegree_lt_iff_degree_lt (by rintro rfl; simp at h₀)).2 hf
  have h₃ : (∏ v ∈ Finset.univ.erase v₀, matrix_row_to_poly (D.g v) 0).natDegree ≤ k - 2 + 1 := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ => linear_form_degree_bound_charpoly_coeff_vector_truncation _ 0).trans ?_)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h₄ := natDegree_pow_le_of_le j h₃
  have h₅ := natDegree_hasseDeriv_le f j
  refine natDegree_mul_le.trans_lt ?_
  rw [mul_add] at h₄
  omega

section Normal
variable (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem derivative_map_submodule_bound (j e : ℕ) :
    (D.atom_collection e).map (linear_map_matrix_rep (modified_hasse_deriv_operator D v₀ j) e (e + j * (k - 2))) ≤ D.atom_collection (e + j * (k - 2)) := by
  rw [filtration_infimum_characterization, filtration_infimum_characterization]
  refine le_iInf fun v => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (iInf_le _ v)).trans (block_submodule_map_between_matrices _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_)
  rcases eq_or_ne v v₀ with rfl | frame_derivative_formula
  · refine ⟨modified_hasse_deriv_operator D v j (matrix_row_to_poly (D.g v) 1 ^ (e - 1 - i)),
      (modified_hasse_deriv_degree_bound D hk v j (degree_bound_of_entry_power _ hi)).trans_le (Nat.cast_le.2 (by simp only [id]; omega)), ?_⟩
    rw [basis_poly_from_matrix_entry, matrix_row_to_poly, h₀, C_0, zero_mul, zero_add, ← C_pow, id, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, C_pow]
  · have ha : D.g v 0 0 ≠ 0 := fun h => D.union_translated_tiles frame_derivative_formula (by rw [h, h₀, zero_mul, mul_zero])
    obtain ⟨f, hf⟩ : matrix_row_to_poly (D.g v) 0 ^ i ∣ modified_hasse_deriv_operator D v₀ j (basis_poly_from_matrix_entry (D.g v) e i) :=
      (linear_factor_power_divisibility _ _ i j _).trans (mul_dvd_mul_right
        (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨frame_derivative_formula, Finset.mem_univ v⟩)) j) _)
    refine ⟨f, degree_lt_of_conditional_natDegree fun kernel_nonzero => ?_, hf⟩
    have deg : (matrix_row_to_poly (D.g v) 0).natDegree = 1 := natDegree_linear ha
    have hl : matrix_row_to_poly (D.g v) 0 ^ i ≠ 0 := pow_ne_zero i (by rintro h; simp [h] at deg)
    have := (natDegree_lt_iff_degree_lt (hf ▸ mul_ne_zero hl kernel_nonzero)).2 (modified_hasse_deriv_degree_bound D hk v₀ j (basis_poly_degree_lt_e (D.g v) hi))
    rw [hf, natDegree_mul hl kernel_nonzero, natDegree_pow, deg] at this
    simp only [id]
    omega

theorem step_bound_at_unit_value (hoff : D.twisted_all_steps_in_complement (0, 1)) (e : ℕ) :
    D.atom_collection e ≤ singletons_iInf fun j : Fin e => (D.atom_collection (e + j * (k - 2))).map (pair_to_monomial_matrix (0, 1) _) := by
  intro x hx
  refine (pi_sub_mem_iff _ _).2 fun j => ?_
  have hc : (∏ v ∈ Finset.univ.erase v₀, D.g v 0 1) ^ (j : ℕ) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => by simpa [matrix_step_function_data_structure.valuation_eventually_max] using hoff.2 v)
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  refine (Submodule.smul_mem_iff _ hc).1 ⟨_, derivative_map_submodule_bound D hk h₀ j e ⟨x, hx, rfl⟩, funext fun _ => ?_⟩
  rw [mulVec_apply_x, Finset.sum_eq_single ⟨0, hpos⟩ (fun r _ h => ?_) (by simp), mulVec_apply_x,
    Finset.sum_eq_single j (fun i _ h => ?_) (by simp)]
  · rw [linear_map_matrix_rep, modified_hasse_deriv_eval, mul_coeff_zero, hasseDeriv_coeff, coeff_zero_eq_eval_zero]
    simp [pair_to_monomial_matrix, eval_prod, matrix_row_to_poly]
  · simp [linear_map_matrix_rep, modified_hasse_deriv_eval, hasseDeriv_coeff, coeff_X_pow, Fin.val_inj, h.symm]
  · have : (r : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [pair_to_monomial_matrix, this]
end Normal

theorem height_step_bound_by_matrix_transform (D : matrix_step_function_data_structure M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e') (h : D.atom_collection e ≤ singletons_iInf fun j : Fin e => A j) :
    D.depth_height_bound e e' ≤ bool_injection g A e' := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  refine iSup_le fun i => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (h.trans_eq (submodule_map_by_identity_matrix A e).symm)).trans ?_
  refine block_submodule_map_between_matrices 1 hg (LinearMap.mulLeft K (X ^ (i : ℕ))) id (fun _ _ h => hA h) fun r hr =>
    ⟨((g 0 0)⁻¹ ^ r) • X ^ (i : ℕ), (degree_smul_le _ _).trans_lt (pow_degree_bound_polynomial_basis_filtration_scaling ?_), ?_⟩
  · have := i.2
    simp only [id]
    omega
  · have : (C (g 0 0) : K[X]) ^ r * C (g 0 0)⁻¹ ^ r = 1 := by rw [← mul_pow, ← C_mul, mul_inv_cancel₀ hc, C_1, one_pow]
    simp only [LinearMap.mulLeft_apply, basis_poly_from_matrix_entry, matrix_row_to_poly, h₁, id, smul_eq_C_mul, C_pow]
    simp only [Matrix.one_apply_eq, C_1, one_mul, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, C_0,
      add_zero, one_ne_zero, zero_mul, zero_add, one_pow, mul_one, mul_pow]
    linear_combination (-X ^ r * X ^ (i : ℕ)) * this

theorem matrix_transform_map_bound {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {q e : ℕ} (h : q ≤ e) :
    (bool_injection g A e).map (truncated_inverse_product g q e) ≤ singletons_iInf fun j : Fin q => A j := by
  have : truncated_inverse_product g q e * matrix_to_companion_matrix g e = trunc K q e :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (charpoly_det_nonzero hg e).isUnit
  rw [bool_injection, matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings, this]
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_sub_mem_iff _ _).2 fun j => ?_
  rw [mulVec_apply_x, Finset.sum_eq_single (j.castLE h) (fun i _ h => ?_) (by simp)]
  · simpa [trunc] using (pi_sub_mem_iff _ _).1 hx (j.castLE h)
  · rw [trunc, ite_eq_right fun h' => h (Fin.ext h'.symm), zero_smul]

theorem step_complement_identity (D : matrix_step_function_data_structure M k) {β : ℝ} (h : D.top_index β ≠ 0) (n : ℕ) : D.top_index (β - n) = D.top_index β + n := by
  simp only [matrix_step_function_data_structure.top_index, Int.ceil_sub_natCast] at h ⊢
  omega

variable [Infinite K]
theorem step_height_bound_zero_entry (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0) (hoff : D.twisted_all_steps_in_complement (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) : (D.mk_step_function_data.step β).truncation_submodule g q ≤
      singletons_iInf fun j : Fin q => (D.mk_step_function_data.ef (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  have h_y_bound_2 : D.twisted_all_steps_in_complement (matrix_to_pair g) :=
    ⟨by simp [matrix_to_pair, hc], fun v => by simpa [matrix_step_function_data_structure.valuation_eventually_max, matrix_to_pair, h₁, hc] using hoff.2 v⟩
  refine (D.map_of_lower_bound_eq_bound_element_action hg h_y_bound_2 (D.top_index β) q q le_rfl).ge.trans ?_
  rcases eq_or_ne (D.top_index β) 0 with h | h
  · rw [h, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  have mono : Monotone fun j : ℕ => (D.atom_collection (D.top_index β + j * (k - 2))).map (pair_to_monomial_matrix (0, 1) _) := fun i j h =>
    D.map_divisor_monotone hoff.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  refine (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (height_step_bound_by_matrix_transform D hg h₁ mono (Nat.le_add_right _ q) (step_bound_at_unit_value D hk h₀ hoff _))).trans
    ((matrix_transform_map_bound hg _ (Nat.le_add_left q _)).trans (pi_submodule_mono fun j => ?_))
  rw [matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, D.bound_element_eval_at_valid_point _ hoff, ← step_complement_identity D h, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat]

theorem step_height_bound_general (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.twisted_all_steps_in_complement (matrix_to_pair g)) (β : ℝ) (q : ℕ) : (D.mk_step_function_data.step β).truncation_submodule g q ≤
      singletons_iInf fun j : Fin q => (D.mk_step_function_data.ef (matrix_to_pair g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  let v₀ : Fin k := ⟨0, by omega⟩
  let γ : Matrix (Fin 2) (Fin 2) K := !![D.g v₀ 0 1, -g 0 1; -D.g v₀ 0 0, g 0 0]
  have row : ∀ (a : Matrix (Fin 2) (Fin 2) K) j, (a * γ) 0 j = a 0 0 * γ 0 j + a 0 1 * γ 1 j := fun a j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hγ : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    simp only [γ, Matrix.det_fin_two_of] at h
    simp only [matrix_step_function_data_structure.valuation_eventually_max, matrix_to_pair]
    linear_combination h)
  have union_translated_tiles : Pairwise fun v w => (D.g v * γ) 0 0 * (D.g w * γ) 0 1 ≠ (D.g v * γ) 0 1 * (D.g w * γ) 0 0 :=
    fun v w h e => D.union_translated_tiles h (mul_right_cancel₀ hγ (by
      simp only [row] at e
      rw [Matrix.det_fin_two]
      linear_combination e))
  let E : matrix_step_function_data_structure M k := ⟨fun v => D.g v * γ, fun v => by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) hγ, union_translated_tiles,
    D.z, D.R, D.int⟩
  have fib : E.mk_step_function_data.ef (0, 1) = D.mk_step_function_data.ef (matrix_to_pair g) := by
    rw [step_transform_by_invertible_matrix D E γ hγ (fun _ => rfl) rfl]
    simp [γ, matrix_to_pair]
  have truncation_submodule : (E.mk_step_function_data.step β).truncation_submodule (g * γ) q = (D.mk_step_function_data.step β).truncation_submodule g q := by
    rw [step_transform_by_gl_action D E (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) (fun _ => rfl) rfl]
    exact integral_element_structure.gl_action_lattice_eq _ _ g q
  rw [← fib, ← truncation_submodule]
  refine step_height_bound_zero_entry E hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩
    (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ) ?_ β q
  · simp [E, row, γ, mul_comm]
  · simpa [E, row, γ, matrix_step_function_data_structure.valuation_eventually_max, matrix_to_pair] using hoff.2 v
  · simp [row, γ, mul_comm]

end pair_valuation_existence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
