module
public import Proofs.step_function_transforms
public import Proofs.matrix_polynomial_degree_bounds
import Proofs.filtration_scaling_relations

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace growth_bound_structure
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem hasse_deriv_mul_X_rule (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_single (0, j)]
  · simp
  · rintro ⟨a, b⟩ h kernel_nonzero
    have ha : a ≠ 0 := by rintro rfl; simp_all [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [hasseDeriv_X (k := a + 1) (by omega), zero_mul]
  · simp

theorem hasse_deriv_linear_factor_rule (α β : K) (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_add, map_smul, map_smul,
      hasse_deriv_mul_X_rule]
  simp only [smul_eq_C_mul]; ring

theorem linear_factor_divisibility (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    obtain ⟨a, ha⟩ := ih (j + 1)
    obtain ⟨b, hb⟩ := ih j
    rw [show (C α * X + C β) ^ (i + 1) * f = (C α * X + C β) * ((C α * X + C β) ^ i * f) by ring,
      hasse_deriv_linear_factor_rule]
    generalize C α * X + C β = l at *
    exact ⟨a + C α * b, by linear_combination l * ha + l * C α * hb⟩

def modified_hasse_deriv_operator (D : matrix_step_function_data_structure M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, matrix_row_to_poly (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem modified_hasse_deriv_eval (D : matrix_step_function_data_structure M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    modified_hasse_deriv_operator D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, matrix_row_to_poly (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem degree_bound_polynomial_basis_filtration_scaling (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ}
    (hf : f.degree < e) :
    (modified_hasse_deriv_operator D v₀ j f).degree < (e + j * (k - 2) : ℕ) := by
  rw [modified_hasse_deriv_eval]
  set P := ∏ v ∈ Finset.univ.erase v₀, matrix_row_to_poly (D.g v) 0
  refine natDegree_lt_implies_degree_lt fun kernel_nonzero => ?_
  have h1 : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul kernel_nonzero
  have h2 : j ≤ f.natDegree := not_lt.1 fun h => h1 (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h3 := (natDegree_lt_iff_degree_lt fun h => h1 (by simp [h])).2 hf
  have h5 : P.natDegree ≤ k - 1 := (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ 1 fun v _ => matrix_column_poly_degree_le_one _ _).trans
        (by simp [Finset.card_erase_of_mem])
  have := (natDegree_mul_le (p := P ^ j)).trans
    (add_le_add (natDegree_pow_le_of_le j h5) (natDegree_hasseDeriv_le f j))
  have h_sub_ne_zero : j * (k - 1) = j * (k - 2) + j := by rw [← Nat.mul_succ]; congr; omega
  omega

section Normal
variable (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem evaluation_map_inequality (j e : ℕ) :
    (D.atom_collection e).map (linear_map_coeff_matrix (modified_hasse_deriv_operator D v₀ j) e (e + j * (k - 2))) ≤ D.atom_collection (e + j * (k - 2)) := by
  rw [filtration_infimum_characterization, filtration_infimum_characterization]
  refine le_iInf fun v => (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (iInf_le _ v)).trans ?_
  refine map_submodule_bound_via_degree_factorization _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_
  have hT := degree_bound_polynomial_basis_filtration_scaling D hk v₀ j (basis_poly_degree_lt_e (D.g v) hi)
  by_cases boolean_component_weight : v = v₀
  · subst boolean_component_weight
    have hc : D.g v 0 1 ≠ 0 := fun h => D.det v (by simp [Matrix.det_fin_two, h₀, h])
    have hl : matrix_row_to_poly (D.g v) 0 = C (D.g v 0 1) := by simp [matrix_row_to_poly, h₀]
    refine ⟨C ((D.g v 0 1)⁻¹ ^ i) * modified_hasse_deriv_operator D v j (ext_galois_basis (D.g v) e i), ?_, ?_⟩
    · rw [degree_C_mul (pow_ne_zero _ (inv_ne_zero hc))]
      have hb : (ext_galois_basis (D.g v) e i).degree < (e - i : ℕ) :=
        product_degree_bound_polynomial_basis_filtration_scaling_3 (by rw [hl, ← C_pow, natDegree_C]) (matrix_entry_power_degree_strict_bound (D.g v) hi) le_rfl
      simpa [show e - i + j * (k - 2) = e + j * (k - 2) - i by omega] using degree_bound_polynomial_basis_filtration_scaling D hk v j hb
    · show _ = matrix_row_to_poly (D.g v) 0 ^ i * _
      rw [hl, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc]
      simp
  · have hα : D.g v 0 0 ≠ 0 := fun h => D.reduced_matrix_construction boolean_component_weight (by rw [h, h₀]; ring)
    obtain ⟨w, hw⟩ : matrix_row_to_poly (D.g v) 0 ^ i ∣ matrix_row_to_poly (D.g v) 0 ^ j * hasseDeriv j (ext_galois_basis (D.g v) e i) :=
      linear_factor_divisibility _ _ i j _
    set Q := ∏ u ∈ (Finset.univ.erase v₀).erase v, matrix_row_to_poly (D.g u) 0
    have hP : modified_hasse_deriv_operator D v₀ j (ext_galois_basis (D.g v) e i) = matrix_row_to_poly (D.g v) 0 ^ i * (Q ^ j * w) := by
      rw [modified_hasse_deriv_eval, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨boolean_component_weight, Finset.mem_univ v⟩)]
      linear_combination Q ^ j * hw
    refine ⟨Q ^ j * w, natDegree_lt_implies_degree_lt fun kernel_nonzero => ?_, hP⟩
    rw [hP] at hT
    have hl : matrix_row_to_poly (D.g v) 0 ^ i ≠ 0 :=
        pow_ne_zero _ fun h => hα (by simpa [matrix_row_to_poly] using congrArg (coeff · 1) h)
    have := (natDegree_lt_iff_degree_lt (mul_ne_zero hl kernel_nonzero)).2 hT
    rw [natDegree_mul hl kernel_nonzero, natDegree_pow, matrix_row_to_poly, natDegree_linear hα] at this
    simp only [id]; omega

theorem ext_class_step_bound (hoff : D.bounded_prime_predicate (0, 1)) (e : ℕ) :
    D.atom_collection e ≤ singletons_iInf fun j : Fin e => (D.atom_collection (e + j * (k - 2))).map (row_vector_from_pair (0, 1) _) := by
  intro x hx
  refine (pi_mem_iff_forall _ _).2 fun j => ?_
  set c := eval 0 (∏ v ∈ Finset.univ.erase v₀, matrix_row_to_poly (D.g v) 0)
  have hc : c ≠ 0 := by
    simp only [c, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by simpa [matrix_row_to_poly, matrix_step_function_data_structure.linear_combination_of_evaluations] using hoff.2 v
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  set y := multiplicative_action_instance M.W (linear_map_coeff_matrix (modified_hasse_deriv_operator D v₀ j) e (e + j * (k - 2))) x
  have h0 : y ⟨0, hpos⟩ = c ^ (j : ℕ) • x j := by
    simp only [y, mulVec_apply_x, linear_map_coeff_matrix, modified_hasse_deriv_eval, mul_coeff_zero, hasseDeriv_coeff, coeff_X_pow]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero, eval_pow]
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [ite_eq_right_iff.2 fun h => (hij (Fin.ext h.symm)).elim, mul_zero, zero_smul])
      (by simp)]
    simp [c]
  refine ⟨(c ^ (j : ℕ))⁻¹ • y, Submodule.smul_mem _ _ (evaluation_map_inequality D hk h₀ j e ⟨x, hx, rfl⟩),
      ?_⟩
  funext u
  rw [mulVec_apply_x, Finset.sum_eq_single ⟨0, hpos⟩ (fun i _ hi => by
    simp [row_vector_from_pair, zero_pow fun h : (i : ℕ) = 0 => hi (Fin.ext h)]) (by simp)]
  simp [row_vector_from_pair, h0, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc)]
end Normal

private theorem sup_map_matrix_inequality {A : ℕ → M.Sub Unit} {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ r j, T r j ≠ 0 → A j ≤ A r) : (singletons_iInf fun j : Fin e => A j).map T ≤ singletons_iInf fun r :
        Fin e' => A r := by
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_mem_iff_forall _ _).2 fun r => ?_
  have : (fun _ : Unit => multiplicative_action_instance M.W T x r) = ∑ j, T r j • fun _ : Unit => x j := by
    funext u; simp [mulVec_apply_x, Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases eq_or_ne (T r j) 0 with h | h
  · simp [h]
  · exact Submodule.smul_mem _ _ (hT r j h ((pi_mem_iff_forall _ _).1 hx j))

theorem evaluation_step_bound (D : matrix_step_function_data_structure M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e')
        (h : D.atom_collection e ≤ singletons_iInf fun j : Fin e => A j) :
    D.shifted_supremum_submodule e e' ≤ sigma_w_bound g A e' := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hX (r : ℕ) : matrix_row_to_poly g 0 ^ r * C ((g 0 0)⁻¹ ^ r) = X ^ r := by
    rw [matrix_row_to_poly, h₁, C_0, add_zero, mul_pow, mul_right_comm, ← C_pow, ← C_mul, ← mul_pow,
      mul_inv_cancel₀ hc]
    simp
  have hfl : (singletons_iInf fun r : Fin e' => A r) ≤ sigma_w_bound g A e' := by
    intro x hx
    have hx' : x = ∑ r : Fin e', fin_enum_to_poly_ring e' (matrix_row_to_poly g 0 ^ (r : ℕ) * C ((g 0 0)⁻¹ ^ (r : ℕ))) (x r) := by
      funext s
      simp only [hX, fin_enum_to_poly_ring, Finset.sum_apply, coeff_X_pow]
      simp [Fin.val_inj]
    rw [hx']
    exact Submodule.sum_mem _ fun r _ => shifted_eval_in_submodule hg A
        (fun s hs => hA hs ((pi_mem_iff_forall _ _).1 hx r))
      (degree_C_le.trans_lt (by norm_cast; omega))
  rw [matrix_step_function_data_structure.shifted_supremum_submodule]
  refine iSup_le fun i => ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h).trans (sup_map_matrix_inequality fun r j hrj => hA ?_)).trans hfl
  by_contra
  refine hrj ?_
  simp only [poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, coeff_X_pow]
  exact if_neg (by omega)

theorem map_bound {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {q e : ℕ} (h : q ≤ e) :
    (sigma_w_bound g A e).map (trunc_times_inverse g q e) ≤ singletons_iInf fun j : Fin q => A j := by
  rw [sigma_w_bound, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, trunc_times_inverse, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (matrix_map_det_nonzero hg e).isUnit,
    Matrix.mul_one]
  exact sup_map_matrix_inequality fun r j hrj => (congrArg A (not_not.1 fun h => hrj (if_neg h))).ge

theorem d_function_shift_eq_succ (D : matrix_step_function_data_structure M k) {β : ℝ} (h : D.property_R_monotone_with_params β ≠ 0) (n : ℕ) : D.property_R_monotone_with_params (β - n) = D.property_R_monotone_with_params β + n := by
  simp only [matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_sub_natCast] at *
  omega

variable [Infinite K]
theorem step_valuation_bound_polynomial_basis_filtration_scaling (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
    (hoff : D.bounded_prime_predicate (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) :
        (D.prime_power_vanishing.step β).cons_vector g q ≤
      singletons_iInf fun j : Fin q => (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hz : D.bounded_prime_predicate (matrix_to_pair g) :=
    ⟨by simp [matrix_to_pair, h₁, hc], fun v => by simpa [matrix_step_function_data_structure.linear_combination_of_evaluations, matrix_to_pair, h₁, hc] using hoff.2 v⟩
  have transfer_prop_a : (0 : ℝ) ≤ k - 2 := by rw [sub_nonneg]; exact_mod_cast hk
  have hA : Monotone fun j : ℕ => (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) :=
      fun i j hij =>
    (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)).anti (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) transfer_prop_a) β)
  have hE : D.atom_collection (D.property_R_monotone_with_params β) ≤
      singletons_iInf fun j : Fin (D.property_R_monotone_with_params β) => (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)).step (β - ((j : ℕ) : ℝ) * (k - 2 : ℝ)) := by
    refine (ext_class_step_bound D hk h₀ hoff _).trans (pi_map_mono fun j => le_of_eq ?_)
    have e1 : β - ((j : ℕ) : ℝ) * (k - 2 : ℝ) = β - ((j * (k - 2) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hk]; ring
    rw [e1, step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, step_function_props.step_eval_eq]
    change _ = (D.make_bound_element (D.property_R_monotone_with_params _)).box_sum_over_finite_set (0, 1)
    rw [D.eq_map_step_submodule_rank_defects _ hoff, d_function_shift_eq_succ D (by have := j.2; omega)]
  rw [show D.prime_power_vanishing.step β = D.make_bound_element (D.property_R_monotone_with_params β) from rfl, ← D.divided_power_map_matrix hg hz _ q q le_rfl]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _
      (evaluation_step_bound D hg h₁ hA (by omega) hE)).trans (map_bound hg _ (by omega))

theorem step_height_bound_under_shift (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.bounded_prime_predicate (matrix_to_pair g)) (β : ℝ) (q : ℕ) : (D.prime_power_vanishing.step β).cons_vector g q ≤
      singletons_iInf fun j : Fin q => (D.prime_power_vanishing.box_sum_over_finite_set (matrix_to_pair g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  obtain ⟨v₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨γ, block_matrix_product_first_entry, h_upper_unipotent_apply, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one⟩ : ∃ γ : Matrix (Fin 2) (Fin 2) K, γ 0 0 = -D.g v₀ 0 1 ∧ γ 0 1 =
      -g 0 1 ∧
      γ 1 0 = D.g v₀ 0 0 ∧ γ 1 1 = g 0 0 := ⟨!![-D.g v₀ 0 1, -g 0 1; D.g v₀ 0 0, g 0 0], by simp⟩
  have differentiability_of_matrix_determinant : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    rw [Matrix.det_fin_two, block_matrix_product_first_entry, h_upper_unipotent_apply, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one] at h
    simp only [matrix_step_function_data_structure.linear_combination_of_evaluations, matrix_to_pair]; linear_combination -h)
  let γ' : GL (Fin 2) K :=
      ⟨γ, γ⁻¹, Matrix.mul_nonsing_inv _ differentiability_of_matrix_determinant.isUnit, Matrix.nonsing_inv_mul _ differentiability_of_matrix_determinant.isUnit⟩
  let D' : matrix_step_function_data_structure M k := { D with
    g := fun v => D.g v * γ
    det := fun v => by simp [D.det v, differentiability_of_matrix_determinant]
    reduced_matrix_construction := fun v w hvw h => D.reduced_matrix_construction hvw <| sub_eq_zero.1 <| by
      refine (mul_eq_zero.1 ?_).resolve_right differentiability_of_matrix_determinant
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at h ⊢
      linear_combination h }
  have last_component_5 : D'.prime_power_vanishing.box_sum_over_finite_set (0, 1) = D.prime_power_vanishing.box_sum_over_finite_set (matrix_to_pair g) := by
    rw [transforms_under_matrix D D' γ differentiability_of_matrix_determinant (fun _ => rfl) rfl (0, 1)]
    simp [matrix_to_pair, h_upper_unipotent_apply, h_block_one]
  rw [← integral_element_structure.gl_action_right_mul_invariance _ γ' g q, ← step_transforms_under_GL2 D D' γ' (fun _ => rfl) rfl β, ← last_component_5]
  refine step_valuation_bound_polynomial_basis_filtration_scaling D' hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩ ?_ ?_ β q
  · simp only [D', Matrix.mul_apply, Fin.sum_univ_two, block_matrix_product_first_entry, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; ring
  · convert hoff.2 v using 1
    simp only [matrix_step_function_data_structure.linear_combination_of_evaluations, D', matrix_to_pair, Matrix.mul_apply, Fin.sum_univ_two, h_upper_unipotent_apply, h_block_one]; ring
  · rw [Matrix.det_mul]; exact mul_ne_zero hg differentiability_of_matrix_determinant
  · show (g * γ) 0 1 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h_upper_unipotent_apply, h_block_one]; ring

end growth_bound_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
