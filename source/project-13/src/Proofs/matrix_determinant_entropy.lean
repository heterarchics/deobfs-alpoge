module

public import Proofs.block_matrix_distance_bounds
public import Proofs.shift_measure_integrability

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace entropy_matrix_height_bounds
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
open normed_smul_metric_space (inner_product_form dist_symm_normed_cone_structure)
variable {A : adelic_structure} (d : entropy_structure A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem height_bound_with_column_operation {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.sub_module_closure_inductive S) (hV : A.sub_module_closure_inductive V) (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : matrix_bounded_by_entropy_decomposition_determinant g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S V) (fromCols t (x • (t * g))) ≤ d.entropy_adjusted_by_matrix S t + finite_strict_complete_distance.log_cubed_bound V * Real.log |(x : ℝ)| +
      4 * entropy_bound_m (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have le : V.map (t * g) ≤ S.map t := (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map t g V).ge.trans (sub_map_mono t h)
  have add := dist_bound_with_log_scale d hS (vanishing_product hS hV) (t := t) (t' := fromCols t (t * g)) (g := fromCols 1 g) one_pos
    (by rintro k (i | i); exacts [identity_matrix_height_bound_entropy_matrix_height_bounds k i, hg k i])
    (by rw [sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]; exact sup_le le_rfl h)
    (by rw [mul_fromCols, Matrix.mul_one, sub_self, sub_comap_zero]; exact le_top)
    (by rw [sub_map_fromCols, sup_eq_left.2 le])
  have raise := divided_power_coeff_int d hS hV le hx
  have := scaled_c0_times_lambda_sq_is_monotone (show Fintype.card ι + Fintype.card ι' ≤ 2 * Fintype.card ι + Fintype.card ι' by omega)
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, ← add_assoc, ← two_mul] at add
  linarith

theorem determinant_submatrix_equiv (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι' ℚ) :
    d.entropy_adjusted_by_matrix (bounded_equiv e S) t = d.entropy_adjusted_by_matrix S (t.submatrix id e) := by
  rw [← d.d_invariant_under_equiv e (Equiv.refl κ) hS]
  congr 1
  ext k i
  simp

def fin_succ_equiv_sum_entropy_matrix_height_bounds (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev dense_subring_structure_construction (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := matrix_step_filtration_foundations.singletons_iInf fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem determinant_base_case (hU : A.sub_module_closure_inductive (U 0)) (hr : r 0 ≠ 0) :
    d.entropy_adjusted_by_matrix (dense_subring_structure_construction U 0) (row r 0) = finite_strict_complete_distance.log_cubed_bound (U 0) * Real.log |(r 0 : ℝ)| := by
  have e₁ : dense_subring_structure_construction U 0 = bounded_equiv (Equiv.ofUnique Unit (Fin 1)) (U 0) := sub_ext_iff_mem fun y => by
    rw [pi_sub_mem_iff, mem_equiv_iff, Fin.forall_fin_one]; rfl
  have e₂ : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by
    ext k i; simp [row]
  rw [e₁, determinant_submatrix_equiv d _ hU, e₂, d.degree_rational_scaling hU _ hr, d.d_of_identity_eq_zero hU, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, zero_add]

theorem determinant_inductive_step (hU : ∀ i, A.sub_module_closure_inductive (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.entropy_adjusted_by_matrix (dense_subring_structure_construction U (n + 1)) (row r (n + 1)) ≤ d.entropy_adjusted_by_matrix (dense_subring_structure_construction U n) (row r n) +
      finite_strict_complete_distance.log_cubed_bound (U (n + 1)) * Real.log |(x : ℝ)| + 4 * entropy_bound_m (2 * (n + 1) + 1) := by
  let g : Matrix (Fin (n + 1)) Unit ℚ := Matrix.of fun i _ => if i = Fin.last n then 1 else 0
  have hT : A.sub_module_closure_inductive (dense_subring_structure_construction U n) := vanishing_pi_subunit fun _ => hU _
  have e₁ : dense_subring_structure_construction U (n + 1) = bounded_equiv (fin_succ_equiv_sum_entropy_matrix_height_bounds (n + 1)) (sub_equiv_congr (dense_subring_structure_construction U n) (U (n + 1))) := sub_ext_iff_mem fun y => by
    rw [pi_sub_mem_iff, mem_equiv_iff, mem_sub_sup, pi_sub_mem_iff, Fin.forall_fin_succ']; rfl
  have e₂ : (row r (n + 1)).submatrix id (fin_succ_equiv_sum_entropy_matrix_height_bounds (n + 1)) = fromCols (row r n) (x • (row r n * g)) := by
    ext k (i | i) <;> simp [row, fin_succ_equiv_sum_entropy_matrix_height_bounds, g, mul_apply, hr]
  have hg : matrix_bounded_by_entropy_decomposition_determinant g 1 := fun k i => by simp only [g, of_apply]; split_ifs <;> simp
  have le : (U (n + 1)).map g ≤ dense_subring_structure_construction U n := by
    rintro _ ⟨u, hu, rfl⟩
    refine pi_sub_mem_iff.2 fun j => ?_
    by_cases h : j = Fin.last n
    · have : (fun _ : Unit => base_tag_true A.M.W g u j) = u := by ext; simp [mulVec_apply_x, g, h]
      rw [this, h]
      exact anti n.le_succ hu
    · have : (fun _ : Unit => base_tag_true A.M.W g u j) = 0 := by ext; simp [mulVec_apply_x, g, h]
      rw [this]
      exact (U j).1.zero_mem
  have := height_bound_with_column_operation d hT (hU (n + 1)) (row r n) hg le hx
  rwa [Fintype.card_fin, Fintype.card_unit, ← e₂, ← determinant_submatrix_equiv d _ (vanishing_product hT (hU _)), ← e₁] at this

theorem determinant_cumulative_bound (hU : ∀ i, A.sub_module_closure_inductive (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.entropy_adjusted_by_matrix (dense_subring_structure_construction U n) (row r n) ≤ finite_strict_complete_distance.log_cubed_bound (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, finite_strict_complete_distance.log_cubed_bound (U (i + 1))) * Real.log |(x : ℝ)| + n * (4 * entropy_bound_m (2 * n + 1)) := by
  induction n with
  | zero => simp [determinant_base_case d (hU 0) hr₀]
  | succ n ih =>
    have step := determinant_inductive_step d hU anti hr hx n
    have mono := mul_le_mul_of_nonneg_left (scaled_c0_times_lambda_sq_is_monotone (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)) n.cast_nonneg
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

theorem step_sum_identity {z : A.M.F} {R : ℕ} (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) :
    ∑ i ∈ Finset.range (2 * R), finite_strict_complete_distance.log_cubed_bound (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.step_mean := by
  have high : ∀ a > (R : ℝ), z.step a = ⊥ := fun a ha => by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [hz.1 a, ← le_bot_iff, ← hz.2.2]
    exact z.anti (by exact_mod_cast this)
  have approximating_set := step_function_structure_entropy_decomposition_determinant.integration_by_parts_step R.cast_nonneg hz.2.1 high (step_function_structure_entropy_decomposition_determinant.const 1)
  have finsupp_from_box := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * R)
    (a := fun k => (k : ℝ) - R) (f := fun a => inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (z.step a)) (step_function_structure_entropy_decomposition_determinant.const 1))
    fun k _ => step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 _ _ _ _
  have meet_step_sub : ∀ k : ℕ, ∫ a in ((k : ℝ) - R)..((k + 1 : ℕ) - R), inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (z.step a)) (step_function_structure_entropy_decomposition_determinant.const 1) =
      finite_strict_complete_distance.log_cubed_bound (z.step (((k + 1 : ℕ) : ℝ) - R)) := fun k => by
    rw [intervalIntegral.integral_of_le (by push_cast; linarith),
      setIntegral_congr_fun (g := fun _ => finite_strict_complete_distance.log_cubed_bound (z.step (((k + 1 : ℕ) : ℝ) - R))) measurableSet_Ioc]
    · simp
    · intro a ha
      have : ⌈a⌉ = (k + 1 : ℕ) - R := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      simp only [dist_symm_normed_cone_structure _ (step_function_structure_entropy_decomposition_determinant.const 1), step_function_structure_entropy_decomposition_determinant.pairing_const_left, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, one_mul]
      rw [hz.1 a, this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, finite_strict_complete_distance.val_unfold]
  have mass : top_val (A.M.Sub Unit) = 1 := A.mass
  simp only [meet_step_sub] at finsupp_from_box
  rw [dist_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.pairing_const_left, step_function_structure_entropy_decomposition_determinant.mass_const, mass] at approximating_set
  rw [finsupp_from_box, Nat.cast_zero, zero_sub, Nat.cast_mul, Nat.cast_two, two_mul, add_sub_cancel_right]
  linarith

theorem log_inequality_bound_padic_matrix_height_bounds_2 (R : ℕ) : (2 * R : ℕ) * (4 * entropy_bound_m (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h₃ : entropy_bound_m (2 * (2 * R) + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    have : ((2 * (2 * R) + 1 : ℕ) : ℝ) = 4 * R + 1 := by push_cast; ring
    rw [entropy_bound_m, this]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

theorem determinant_main_bound {z : A.M.F} {R : ℕ} (hfin : A.finite_step_range_condition z) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) (hx : 1 ≤ |x|) :
    d.entropy_adjusted_by_matrix (step_submodule_from_function z R) (power_matrix_unit_fin x R) ≤ z.step_mean * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have := determinant_cumulative_bound d (U := fun i => z.step ((i : ℝ) - R)) (r := fun i => x ^ ((i : ℤ) - R))
    (fun _ => hfin.2 _) (fun i j h => z.anti (sub_le_sub_right (Nat.cast_le.2 h) _)) (zpow_ne_zero _ hx₀)
    (fun i => by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx₀, mul_comm]) hx (2 * R)
  have mass : finite_strict_complete_distance.log_cubed_bound (⊤ : A.M.Sub Unit) = 1 := A.mass
  have error_term_def := log_inequality_bound_padic_matrix_height_bounds_2 R
  simp only [Nat.cast_zero, zero_sub, hz.2.1, mass, step_sum_identity hz, Rat.cast_zpow, abs_zpow, Real.log_zpow,
    Int.cast_neg, Int.cast_natCast] at this
  change d.entropy_adjusted_by_matrix (step_submodule_from_function z R) (power_matrix_unit_fin x R) ≤ _ at this
  linarith

theorem map_is_top {z : A.M.F} {R : ℕ} (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) (hx : x ≠ 0) :
    ((step_submodule_from_function z R).map (power_matrix_unit_fin x R) : A.M.Sub Unit) = ⊤ := by
  refine top_le_iff.1 fun y _ => ⟨Pi.single 0 (x ^ (R : ℤ) • y ()), pi_sub_mem_iff.2 fun j => ?_, ?_⟩
  · by_cases h : j = 0
    · simp only [h, Fin.val_zero, Nat.cast_zero, zero_sub, hz.2.1]
      exact top_sub_contains_all _
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · ext k
    rw [mulVec_apply_x, Finset.sum_eq_single 0 (fun j _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)]
    simp [power_matrix_unit_fin, smul_smul, hx]

end entropy_matrix_height_bounds
end entropy_decomposition_determinant
