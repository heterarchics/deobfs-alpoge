module

public import Proofs.coloring_extension_bound
public import Proofs.bounded_moment_products
import Proofs.weighted_order_shift_bound
import Proofs.truncated_pattern_sum_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {is_integer_matrix_integer_matrix_properties Wo h_destructured v_family : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_destructured v)] [∀ v, Fintype (v_family v)]

theorem has_bounded_moments.product_split_function {S : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {T : (∀ v, h_destructured v × v_family v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : has_bounded_moments S ord h) (hT : has_bounded_moments T ord h') : has_bounded_moments (product_split_function S T) ord (h + h') :=
  truncated_pattern_sum_bounds.bounded_moments_product hS hT

theorem has_bounded_moments.n_fold_product_function {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : has_bounded_moments T ord h) (n : ℕ) :
    has_bounded_moments (n_fold_product_function n T) ord (n * h) :=
  truncated_pattern_sum_bounds.bounded_moments_n_fold hT n

theorem single_valuation {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {ord : V → ℕ} (add_order_eq_n : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (is_integer_matrix_integer_matrix_properties t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : has_bounded_moments T ord h :=
  truncated_pattern_sum_bounds.single_valuation add_order_eq_n t ht hW hh

variable {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R) → ℚ}

theorem integral_preserved_under_construction_indexed_norm_entropy_fiber_2 (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((product_decomposition_multilinear_map T m R).power_2 ν).weighted_sum_eval_weighted_sum_operations u θ) := fun x => by
  rw [truncated_pattern_sum_bounds.unfold_truncated_pattern_sum_bounds]
  simpa using truncated_pattern_sum_bounds.divisibility_truncated_pattern_sum_bounds (N := 1) (e := fun _ => 0) (fun q a v i => ((a i).1 v, u q a i v)) hθ
    (fun _ w => by simpa using hT.power_2 ν w) x

theorem absolute_value_bound_indexed_norm_entropy_fiber {ord : V → ℕ} {h : ℝ} (hT : has_bounded_moments T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) : |((((product_decomposition_multilinear_map T m R).power_2 ν).weighted_sum_eval_weighted_sum_operations u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [truncated_pattern_sum_bounds.eval_truncated_pattern_sum_bounds]
  refine (truncated_pattern_sum_bounds.multilinear_exp_bound_truncated_pattern_sum_bounds_2 (hT.n_fold_product_function ν) (by positivity) _ hθ (fun _ => truncated_pattern_sum_bounds.product_sum_factorization_truncated_pattern_sum_bounds_2) _).trans ?_
  have nodes : ((R : ℝ) ^ ν) ^ m ^ Fintype.card V ≤ (R ^ ν) ^ (m + 1) ^ Fintype.card V :=
    pow_le_pow_right₀ (one_le_pow₀ hR') (Nat.pow_le_pow_left m.le_succ _)
  refine (mul_le_mul_of_nonneg_left nodes (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.exp_nat_mul, ← mul_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le hR'), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_exp]
  push_cast
  rfl

set_option linter.unusedVariables false in
theorem flat_approximation_bound_indexed_norm_entropy_fiber_2 (F : Flat) (y : V → euclidean_plane) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (mk_valuation_data_entropy_decomposition_determinant Y y) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : independent_pair_structure V m, Fin ν → is_integer_matrix_integer_matrix_properties s.1.2 × Wo s.1.2) → ℚ, Integral a ∧ (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((product_decomposition_multilinear_map T m R).power_2 ν).weighted_sum_eval_weighted_sum_operations u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (mk_valuation_data_entropy_decomposition_determinant a fun s => weighted_sum_with_vertex y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (mk_valuation_data_entropy_decomposition_determinant T y) + Flat.eval_subst_valuation y * Real.log 4 - κ * η) +
            (Flat.eval_subst_valuation fun s : independent_pair_structure V m => weighted_sum_with_vertex y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  set E := T - Y with hE
  have h_21 : T = Y + E := (add_sub_cancel Y T).symm
  have integral_instance : Integral E := fun x => let ⟨n, hn⟩ := hN x; ⟨N * n, by simpa [hE] using hn⟩
  let M : ℝ := ∑ x, (|(Y x : ℝ)| + |(E x : ℝ)|)
  have hM (x) : |(Y x : ℝ)| + |(E x : ℝ)| ≤ M :=
    single_le_sum (f := fun x => |(Y x : ℝ)| + |(E x : ℝ)|) (fun _ _ => by positivity) (mem_univ x)
  let C : ℝ := Fintype.card ((∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R)
  let D : ℝ := C ^ m ^ Fintype.card V * (2 * M) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨truncated_pattern_sum_bounds.truncated_pattern_sum Y E (fun q a v i => ((a i).1 v, u q a i v)) θ
    (κ * (ν * (m + 1) ^ Fintype.card V)), truncated_pattern_sum_bounds.truncated_pattern_sum_is_integral _ hθ hY integral_instance _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (truncated_pattern_sum_bounds.truncated_pattern_sum_absolute_bound _ hθ hM (by positivity) _ x).trans ?_
    rw [mul_comm _ (ν : ℝ), Real.exp_nat_mul, Real.exp_log (by positivity), Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ← pow_mul, mul_comm ν, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) ν
  · rw [truncated_pattern_sum_bounds.unfold_truncated_pattern_sum_bounds, show power_2 ν T = power_2 ν (Y + E) from congrArg _ h_21]
    refine truncated_pattern_sum_bounds.difference_divisible_by_N_power_e _ hθ hY hN ?_ x
    have := Nat.floor_le (a := (1 - κ) * (ν * (m + 1) ^ Fintype.card V))
      (mul_nonneg (sub_nonneg.2 hκ.2) (by positivity))
    linarith
  · have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.g_nonneg_cone_color_count y) (Real.log_nonneg one_le_two)
    refine (truncated_pattern_sum_bounds.flat_val_bound_on_truncated_pattern_sum _ F y (β := F.val (mk_valuation_data_entropy_decomposition_determinant T y) + F.g y * Real.log 2) hη (fun h => by linarith [hF h])
      (truncated_pattern_sum_bounds.integral_difference_height_bound F.tovaluation_class_entropy_decomposition_determinant_2 y fun h => by linarith [hF h]) ha).trans_eq ?_
    rw [truncated_pattern_sum_bounds.flat_g_equals_flat, truncated_pattern_sum_bounds.flat_g_equals_flat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
