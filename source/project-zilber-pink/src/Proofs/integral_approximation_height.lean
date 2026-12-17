module

public import Proofs.coloring_cardinality_bound
public import Proofs.bounded_moment_products
import Proofs.weighted_order_sum_bounds
import Proofs.pattern_divisibility_height
import Proofs.convex_approximation_information_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {is_integer_matrix_integer_matrix_properties Wo h_destructured v_family : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_destructured v)] [∀ v, Fintype (v_family v)]

theorem has_bounded_moments.product_split_function {S : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {T : (∀ v, h_destructured v × v_family v) → ℚ} {ord : V → ℕ}
    {h h' : ℝ} (hS : has_bounded_moments S ord h) (hT : has_bounded_moments T ord h') : has_bounded_moments (product_split_function S T) ord (h + h') :=
  truncated_pattern_sum_bounds.additivity_of_measure_property hS hT

theorem has_bounded_moments.n_fold_product_function {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : has_bounded_moments T ord h)
    (n : ℕ) : has_bounded_moments (n_fold_product_function n T) ord (n * h) :=
  truncated_pattern_sum_bounds.scalar_multiple_height hT n

theorem predicate_from_pointwise_bound {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {ord : V → ℕ} (add_order_eq_n_2 : Function.Injective ord)
    (t : V) (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (is_integer_matrix_integer_matrix_properties t)] (hW : ∀ v ≠ t, Subsingleton (Wo v))
    {h : ℝ} (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) :
    has_bounded_moments T ord h :=
  truncated_pattern_sum_bounds.predicate_from_pointwise_bound add_order_eq_n_2 t ht hW hh

variable {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R) → ℚ}

theorem integral_preserved_under_construction_indexed_norm_entropy_fiber_3 (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((product_lift_construction T m R).nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ) := fun x => by
  rw [truncated_pattern_sum_bounds.rewrites_as]
  simpa using truncated_pattern_sum_bounds.sum_factorization_with_power_n _ hθ (G := fun _ => nat_poly_bound_growth_bound_predicates ν T) (N := 1) (e := fun _ => 0)
    (fun _ w => (hT.nat_poly_bound_growth_bound_predicates ν w).imp fun n h => by simp [h]) x

theorem bound_on_construction {ord : V → ℕ} {h : ℝ} (hT : has_bounded_moments T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) :
    |((((product_lift_construction T m R).nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  rw [truncated_pattern_sum_bounds.eval_rewrites_as]
  refine (le_of_eq (by congr!)).trans ((truncated_pattern_sum_bounds.multilinear_exp_bound_truncated_pattern_sum_bounds_3 (c := (R : ℝ) ^ ν)
    (truncated_pattern_sum_bounds.scalar_multiple_height hT ν) (by positivity)
    (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) hθ (fun _ => truncated_pattern_sum_bounds.product_sum_factorization_truncated_pattern_sum_bounds_3)
    fun s => (fun i => (x s i).1, fun i => (x s i).2)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hR))
    (Nat.pow_le_pow_left m.le_succ _)) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← Real.exp_log (pow_pos (Nat.cast_pos.2 hR) ν), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_pow]
  push_cast
  ring_nf

set_option linter.unusedVariables false in
theorem main_approximation_theorem_indexed_norm_entropy_fiber (F : Flat) (y : V → grid_pair) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n)
    {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (approx_of_leq_R Y y) ≤ F.val (approx_of_leq_R T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : independent_pair_structure V m, Fin ν → is_integer_matrix_integer_matrix_properties s.1.2 × Wo s.1.2) → ℚ, Integral a ∧
        (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((product_lift_construction T m R).nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (approx_of_leq_R a fun s => weighted_sum_with_offset y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (approx_of_leq_R T y) + Flat.eval_subst_valuation y * Real.log 4 - κ * η) +
            (Flat.eval_subst_valuation fun s : independent_pair_structure V m => weighted_sum_with_offset y s.1) *
              ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  classical
  have hE : Integral (T - Y) := fun x => (hN x).imp' (N * ·) fun n h => by simp [h]
  have hg0 := mul_nonneg (F.g_is_nonneg y) (Real.log_nonneg one_le_two)
  set f := fun x => |(Y x : ℝ)| + |((T - Y) x : ℝ)|
  set D : ℝ := (Fintype.card ((∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R) : ℝ) ^ m ^ Fintype.card V *
    (2 * ∑ x, f x) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨truncated_pattern_sum_bounds.truncated_pattern_sum Y (T - Y)
    (fun q a v i => ((a i).1 v, u q a i v)) θ (κ * (ν * (m + 1) ^ Fintype.card V)),
    truncated_pattern_sum_bounds.integral_of_integral_is_integral _ hθ hY hE _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (truncated_pattern_sum_bounds.absolute_value_bound_on _ hθ (fun x => single_le_sum (f := f)
      (fun _ _ => by positivity) (mem_univ x)) (sum_nonneg fun _ _ => by positivity) _ x).trans ?_
    rw [← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < D + 1), Real.rpow_natCast]
    calc _ = D ^ ν := by simp only [Fintype.card_fun, Fintype.card_fin, D]; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) ν
  · refine (truncated_pattern_sum_bounds.difference_divisible_by_power_of_N _ hθ hY (E := T - Y) hN ?_ x).imp fun n hn => by
      rw [truncated_pattern_sum_bounds.rewrites_as, ← hn, add_sub_cancel]
    linarith [Nat.floor_le (mul_nonneg (sub_nonneg.2 hκ.2)
      (by positivity : (0 : ℝ) ≤ ν * (m + 1) ^ Fintype.card V))]
  · refine (truncated_pattern_sum_bounds.height_bound_on _ F y hη (fun h => (hF h).trans (by linarith))
      (truncated_pattern_sum_bounds.valuation_bound_of_difference _ y fun h => (hF h).trans (by linarith)) ha).trans_eq ?_
    simp only [convex_approximation_information_bounds.flat_measure_range, ← eq_range, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
