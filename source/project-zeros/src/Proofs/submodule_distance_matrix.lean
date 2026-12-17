module

public import Proofs.block_matrix_lattice
public import Proofs.joint_measure_shifts

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace entropy_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
open normed_smul_metric_space (inner_product_form inner_symm_normed_cone_structure)
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem submodule_distance_bound {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.sub_module_closure_inductive S) (hV : A.sub_module_closure_inductive V)
    (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : matrix_bounded_by_entropy_decomposition_determinant g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties S V) (fromCols t (x • (t * g))) ≤ d.entropy_adjusted_by_matrix S t + finite_strict_complete_distance.is_pow_of_succ V * Real.log |(x : ℝ)| +
      4 * entropy_bound_m (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have h_surj_9 := good_closed_under_sum_type hS hV
  have hle : (V.map (t * g) : A.M.Sub κ) ≤ S.map t := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t h
  have h1 := inverse_four_R_nnreal d hS hV hle hx
  have h2 := distance_bound_unit_determinant d hS h_surj_9 (t := t) (t' := fromCols t (t * g))
    (g := fromCols (1 : Matrix ι ι ℚ) g)
    (fun k j => by
      rcases j with i | i
      exacts [by simpa using norm_bound_identity_matrix k i, by simpa using hg k i])
    (by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]; exact sup_le le_rfl h)
    (by rw [Matrix.mul_fromCols, Matrix.mul_one, sub_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]; exact le_top)
    (by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup]; exact sup_eq_left.2 hle)
  simp only [Fintype.card_sum, ← add_assoc, ← two_mul] at h2
  linarith [entropy_bound_m_is_monotone (Nat.add_le_add_right (Nat.le_mul_of_pos_left (Fintype.card ι) two_pos)
      (Fintype.card ι')),
    nonneg_entropy_decomposition_determinant_5 (2 * Fintype.card ι + Fintype.card ι')]
theorem submodule_equiv_submatrix (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι' ℚ) :
    d.entropy_adjusted_by_matrix (equiv_index e S) t = d.entropy_adjusted_by_matrix S (t.submatrix id e) := by
  simpa [Matrix.submatrix_submatrix] using d.index_relabeling_invariance_height_and_prime_bounds e (Equiv.refl κ) hS (t.submatrix id e)
def fin_succ_equiv_sum_entropy_matrix_height_bounds (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev sub_fin_succ (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := matrix_step_filtration_foundations.singletons_iInf fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

private def last_row_indicator_matrix (n : ℕ) : Matrix (Fin (n + 1)) Unit ℚ :=
  fun i _ => if i = Fin.last n then 1 else 0

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem distance_log_ratio_initial (hU : A.sub_module_closure_inductive (U 0)) (hr : r 0 ≠ 0) :
    d.entropy_adjusted_by_matrix (sub_fin_succ U 0) (row r 0) = finite_strict_complete_distance.is_pow_of_succ (U 0) * Real.log |(r 0 : ℝ)| := by
  have e : sub_fin_succ U 0 = equiv_index (Equiv.ofUnique Unit (Fin 1)) (U 0) := sub_ext_submodule_lattice_operations fun y => by
    rw [pi_mem_iff_forall, mem_reindex_iff_comp]
    simp [Fin.forall_fin_one]
  have height_bound_bilinear : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by ext; simp [row]
  rw [e, submodule_equiv_submatrix d _ hU, height_bound_bilinear, d.height_scalar_mult_height_and_prime_bounds hU _ hr, d.height_identity_matrix_zero hU, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, zero_add]
theorem distance_recurrence_bound (hU : ∀ i, A.sub_module_closure_inductive (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) :
    d.entropy_adjusted_by_matrix (sub_fin_succ U (n + 1)) (row r (n + 1)) ≤ d.entropy_adjusted_by_matrix (sub_fin_succ U n) (row r n) +
      finite_strict_complete_distance.is_pow_of_succ (U (n + 1)) * Real.log |(x : ℝ)| + 4 * entropy_bound_m (2 * (n + 1) + 1) := by
  classical
  have hS : A.sub_module_closure_inductive (sub_fin_succ U n) := fintype_submodule_property fun j => hU j
  have dg_deg_bot_eq : sub_fin_succ U (n + 1) = equiv_index (fin_succ_equiv_sum_entropy_matrix_height_bounds (n + 1)) (add_bounded_sub_properties (sub_fin_succ U n) (U (n + 1))) := by
    refine sub_ext_submodule_lattice_operations fun y => ?_
    rw [pi_mem_iff_forall, Fin.forall_fin_succ', mem_reindex_iff_comp]
    simp only [add_bounded_sub_properties, mem_sub_sup, pi_mem_iff_forall]
    simp [fin_succ_equiv_sum_entropy_matrix_height_bounds]
  have height_bound_bilinear : (row r (n + 1)).submatrix id (fin_succ_equiv_sum_entropy_matrix_height_bounds (n + 1)) =
      fromCols (row r n) (x • (row r n * last_row_indicator_matrix n)) := by
    ext _ (i | _) <;> simp [row, fin_succ_equiv_sum_entropy_matrix_height_bounds, last_row_indicator_matrix, Matrix.mul_apply, hr]
  have hnorm : matrix_bounded_by_entropy_decomposition_determinant (last_row_indicator_matrix n) 1 := fun i _ => by unfold last_row_indicator_matrix; split_ifs <;> simp
  have is_unit_preserved_under_ring_map : ((U (n + 1)).map (last_row_indicator_matrix n) : A.M.Sub (Fin (n + 1))) ≤ sub_fin_succ U n := by
    rintro _ ⟨v, boolean_component_weight, rfl⟩
    refine pi_mem_iff_forall.2 fun j => ?_
    by_cases hj : j = Fin.last n
    · subst hj
      have e : (fun _ : Unit => base_tag_true A.M.W (last_row_indicator_matrix n) v (Fin.last n)) = v :=
        funext fun u => by cases u; simp [mulVec_apply_x, last_row_indicator_matrix]
      rw [e]
      simpa using anti (Nat.le_succ n) boolean_component_weight
    · have e : (fun _ : Unit => base_tag_true A.M.W (last_row_indicator_matrix n) v j) = 0 :=
        funext fun u => by simp [mulVec_apply_x, last_row_indicator_matrix, hj]
      rw [e]
      exact Submodule.zero_mem _
  rw [dg_deg_bot_eq, submodule_equiv_submatrix d _ (good_closed_under_sum_type hS (hU _)), height_bound_bilinear]
  have := submodule_distance_bound d hS (hU (n + 1)) (row r n) hnorm is_unit_preserved_under_ring_map hx
  simp only [Fintype.card_fin, Fintype.card_unit] at this
  exact this
theorem distance_cumulative_bound (hU : ∀ i, A.sub_module_closure_inductive (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0)
    (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.entropy_adjusted_by_matrix (sub_fin_succ U n) (row r n) ≤ finite_strict_complete_distance.is_pow_of_succ (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, finite_strict_complete_distance.is_pow_of_succ (U (i + 1))) * Real.log |(x : ℝ)| +
      n * (4 * entropy_bound_m (2 * n + 1)) := by
  induction n with
  | zero => rw [distance_log_ratio_initial d (hU 0) hr₀]; simp
  | succ n ih =>
    have step := distance_recurrence_bound d hU anti hr hx n
    have hm : (n : ℝ) * (4 * entropy_bound_m (2 * n + 1)) ≤ n * (4 * entropy_bound_m (2 * (n + 1) + 1)) := by
      have := entropy_bound_m_is_monotone (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)
      gcongr
    rw [Finset.sum_range_succ]
    push_cast at step hm ⊢
    nlinarith [step, ih, hm]
theorem step_function_sum_equals_R_plus_norm {z : A.M.F} {R : ℕ} (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) :
    ∑ i ∈ Finset.range (2 * R), finite_strict_complete_distance.is_pow_of_succ (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.step_mean := by
  have h := hz.eq_integral_step
  rw [A.mass, mul_one] at h
  rw [← Finset.sum_range_reflect, add_comm (R : ℝ), h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 2
  rw [show 2 * R - 1 - j + 1 = 2 * R - j by omega, Nat.cast_sub hj.le]
  push_cast
  ring
theorem real_inequality_bound_log_real_inequality_bounds (R : ℕ) :
    (2 * R : ℕ) * (4 * entropy_bound_m (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  unfold entropy_bound_m
  push_cast
  have l_pos : 0 ≤ Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) ≤ 4 * Real.log (2 * R) := by
    have e : 4 * Real.log (2 * (R : ℝ)) = Real.log ((2 * R) ^ 4) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have h3 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ R)
    nlinarith
  have key := mul_le_mul (show 2 * (2 * (R : ℝ)) + 1 ≤ 5 * R by linarith) hL l_pos (by positivity)
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 8 * R)
  nlinarith
theorem distance_log_bound {z : A.M.F} {R : ℕ} (hfin : A.finite_step_range_condition z) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) (hx : 1 ≤ |x|) :
    d.entropy_adjusted_by_matrix (step_submodule_from_function z R) (power_matrix_unit_fin x R) ≤
      z.step_mean * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  refine (distance_cumulative_bound d (U := fun i => z.step (((i : ℕ) : ℝ) - R))
    (r := fun i => x ^ ((i : ℤ) - R)) (fun i => hfin.2 _)
    (fun i j hij => z.anti (sub_le_sub_right (Nat.cast_le.2 hij) _)) (zpow_ne_zero _ hx0)
    (fun i => by
      rw [show ((i + 1 : ℕ) : ℤ) - R = ((i : ℤ) - R) + 1 by push_cast; ring, zpow_add_one₀ hx0,
        mul_comm])
    hx (2 * R)).trans ?_
  have h0 : finite_strict_complete_distance.is_pow_of_succ (z.step (((0 : ℕ) : ℝ) - R)) = 1 := by
    rw [Nat.cast_zero, zero_sub, hz.2.1, finite_strict_complete_distance.rank_top_formula, A.mass]; simp
  have hl : Real.log |((x ^ (((0 : ℕ) : ℤ) - R) : ℚ) : ℝ)| = -R * Real.log |(x : ℝ)| := by
    rw [Rat.cast_zpow, abs_zpow, Real.log_zpow]; push_cast; ring
  rw [h0, hl, step_function_sum_equals_R_plus_norm hz]
  linarith [real_inequality_bound_log_real_inequality_bounds R]
theorem sub_module_map_is_top {z : A.M.F} {R : ℕ} (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) (hx : x ≠ 0) :
    ((step_submodule_from_function z R).map (power_matrix_unit_fin x R) : A.M.Sub Unit) = ⊤ := by
  classical
  unfold matroid_structure_entropy_decomposition_determinant_3.step_submodule_from_function
  refine le_antisymm (fun _ _ => mem_top_submodule_lattice_operations_2 _) fun w _ => ?_
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨fun i => if i = 0 then (x ^ (R : ℤ)) • w () else 0,
    pi_mem_iff_forall.2 fun j => ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      have e : (((0 : Fin (2 * R + 1)) : ℕ) : ℝ) - R = -R := by simp
      rw [e, hz.2.1]
      exact mem_top_submodule_lattice_operations_2 _
    · simp only [hj, ↓reduceIte]
      exact Submodule.zero_mem _
  · funext u
    cases u
    simp [mulVec_apply_x, power_matrix_unit_fin, smul_smul, inv_mul_cancel₀ (pow_ne_zero R hx)]
end entropy_matrix_height_bounds
end entropy_decomposition_determinant
