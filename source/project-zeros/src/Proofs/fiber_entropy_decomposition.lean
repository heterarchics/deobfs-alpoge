module

public import Proofs.entropy_height_complexity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V A : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [Fintype A]
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace slice_fiber_entropy_decomposition

theorem asymptotic_linear_inequality_slice_fiber_entropy_decomposition {a b C : ℝ}
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (n + 1)) : a ≤ b := by
  by_contra hab
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul C
  obtain ⟨n, hn, quadratic_form_real_part_nonnegativity⟩ := ((ht.eventually (gt_mem_nhds (by linarith : C * 0 < a - b))).and
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp, pow_one, one_mul, add_neg_cancel_right] at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast quadratic_form_real_part_nonnegativity)] at hn
  nlinarith [h n]

theorem fiber_sum_reindex_slice_fiber_entropy_decomposition {ι : Type} [Fintype ι] [DecidableEq A] (w : A → ℝ) (a : ι → A) :
    ∑ i, w (a i) = ∑ l, w l * (#{i | a i = l} : ℕ) := by
  rw [← sum_fiberwise univ a fun i => w (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g := fun _ => w l) (by simp +contextual), sum_const, nsmul_eq_mul, mul_comm]

def exact_fiber_type {n : ℕ} (a : Fin n → A) (τ : A → ℕ) : Prop :=
  open Classical in ∀ l, #{i | a i = l} = τ l

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem weighted_count_conditional (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ)
    (z : ∀ v, Fin n → X v) :
    color_indicator (fun _ a => a) T n τ z =
      open Classical in if ∀ v, exact_fiber_type (z v) (τ v) then power_2 n T z else 0 := by
  unfold color_indicator exact_fiber_type; congr

theorem exact_fiber_type.sum_over_enumeration {n : ℕ} {a : Fin n → A} {τ : A → ℕ} (h : exact_fiber_type a τ)
    (w : A → ℝ) : ∑ i, w (a i) = ∑ l, w l * τ l := by
  classical
  exact (fiber_sum_reindex_slice_fiber_entropy_decomposition w a).trans (sum_congr rfl fun l _ => by rw [← h l])

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem nonzero_count_implies_fibers_and_nonzero_terms {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : color_indicator (fun _ a => a) T n τ z ≠ 0) :
    (∀ v, exact_fiber_type (z v) (τ v)) ∧ ∀ i, T (fun v => z v i) ≠ 0 := by
  classical
  rw [weighted_count_conditional] at h
  split_ifs at h with hc
  · exact ⟨hc, fun i => prod_ne_zero_iff.1 h i (mem_univ i)⟩
  · exact (h rfl).elim

omit [DecidableEq V] in
theorem double_sum_equals_weighted_fiber_sum {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : color_indicator (fun _ a => a) T n τ z ≠ 0) (wt : ∀ v, X v → ℝ) :
    ∑ v, ∑ i, wt v (z v i) = weighted_sum_indexed_norm_entropy_fiber wt τ :=
  sum_congr rfl fun v _ => ((nonzero_count_implies_fibers_and_nonzero_terms h).1 v).sum_over_enumeration (wt v)

def step_indicator_diff_orthogonal_pair_lattice_steps (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ) (c : V → ℝ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, wt v (z v i) = c v then power_2 n T z else 0

open Classical in
private theorem support_preserving_map_factorization {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {p : ∀ v, X v → Prop}
    {g : ∀ v, X v → Y v} (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (x : ∀ v, X v) :
    S x = factor_sum_product (fun v a b => if b = g v a then if p v a then 1 else 0 else 0) T x := by
  rw [indicator_matrix_entropy_decomposition_determinant_4, Fintype.prod_boole]
  split_ifs with hp
  · rw [one_mul, h1 x hp]
  · rw [zero_mul]; exact by_contra fun hS => hp (h0 x hS)

theorem multilinear_map_equivalence {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (p : ∀ v, X v → Prop)
    (g : ∀ v, X v → Y v) (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) : approximation_data_structure_inner_product_convergence S T :=
  ⟨_, support_preserving_map_factorization h1 h0⟩

end slice_fiber_entropy_decomposition
open slice_fiber_entropy_decomposition

namespace height_function_structure_indexed_norm_entropy_fiber
variable (φ : height_function_structure_indexed_norm_entropy_fiber V)

theorem phi_upper_bound_from_pointwise {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    {b : ℝ} (h : ∀ n τ, color_indicator (fun _ a => a) T n τ ≠ 0 →
      φ.val (color_indicator (fun _ a => a) T n τ) + weighted_sum_indexed_norm_entropy_fiber wt τ ≤ n * b) :
    φ.sup_valuation_ratio T wt ≤ b := by
  refine asymptotic_linear_inequality_slice_fiber_entropy_decomposition (C := φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun n => ?_
  obtain ⟨τ, hτ, hle⟩ := φ.exists_common_top_time (fun _ a => a) wt h0 n
  linarith [h n τ hτ, mul_assoc φ.G (∑ v, (Fintype.card (X v) : ℝ)) (Real.log (n + 1))]

theorem phi_monotone_under_factorization {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (p : ∀ v, X v → Prop) (g : ∀ v, X v → Y v)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (wt : ∀ v, Y v → ℝ) :
    φ.sup_valuation_ratio S (fun v a => wt v (g v a)) ≤ φ.sup_valuation_ratio T wt := by
  classical
  refine φ.entropy_le_of_integer_matrix_domination (fun v a b => if b = g v a then if p v a then 1 else 0 else 0)
    (fun x => ?_) hS
    fun x z _ hA => le_of_eq (sum_congr rfl fun v _ => ?_)
  · push_cast; convert support_preserving_map_factorization h1 h0 x
  · have := hA v
    split_ifs at this with hb <;> first | rw [hb] | exact (this rfl).elim

theorem multi_arg_phi_bound {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {R : (∀ v, Z v) → ℚ} (hR : R ≠ 0) (p : ∀ v, Z v → Prop)
    (g : ∀ v, Z v → Fin n → X v)
    (h1 : ∀ z, (∀ v, p v (z v)) → R z = power_2 n T fun v => g v (z v))
    (h0 : ∀ z, R z ≠ 0 → ∀ v, p v (z v)) {w : ℝ}
    (hw : ∀ z, R z ≠ 0 → w ≤ ∑ v, ∑ i, wt v (g v (z v) i)) :
    φ.val R + w ≤ n * φ.sup_valuation_ratio T wt := by
  have h2 := φ.phi_monotone_under_factorization hR p g h1 h0 fun v a => ∑ i, wt v (a i)
  have h3 := φ.complexity_weight_comparison hR (wt := 0) (conditional_weight_sq := fun v a => ∑ i, wt v (g v a i)) (c := -w)
    fun z hz => by simpa using hw z hz
  rw [φ.entropy_nfold_product hT, ← φ.complexity_zero_weight_eq_val hR] at *
  linarith

theorem coefficient_phi_bound {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {c : V → ℝ} (h : step_indicator_diff_orthogonal_pair_lattice_steps T wt n c ≠ 0) : φ.val (step_indicator_diff_orthogonal_pair_lattice_steps T wt n c) + ∑ v, c v ≤ n * φ.sup_valuation_ratio T wt := by
  classical
  refine φ.multi_arg_phi_bound hT wt h (fun v a => ∑ i, wt v (a i) = c v) (fun _ a => a)
    (fun z hz => by simp [step_indicator_diff_orthogonal_pair_lattice_steps, hz]) (fun z hz => by_contra fun hc => hz (by simp [step_indicator_diff_orthogonal_pair_lattice_steps, hc]))
    fun z hz => ?_
  unfold step_indicator_diff_orthogonal_pair_lattice_steps at hz
  split_ifs at hz with hc
  · simp [hc]
  · exact (hz rfl).elim

end height_function_structure_indexed_norm_entropy_fiber
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
