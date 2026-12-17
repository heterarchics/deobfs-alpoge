module
public import Proofs.brunn_minkowski_inequality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.brunn_minkowski_lattice
open Finset

section Order
variable {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K}

theorem valuation_mul_brunn_minkowski_lattice (hx : x ≠ 0) (hy : y ≠ 0) : valuation_log_val v (x * y) = valuation_log_val v x + valuation_log_val v y := by
  rw [valuation_log_val, valuation_log_val, valuation_log_val, map_mul, WithZero.log_mul (v.ne_zero_iff.2 hx) (v.ne_zero_iff.2 hy), neg_add]

theorem valuation_inv_brunn_minkowski_lattice (x : K) : valuation_log_val v x⁻¹ = -valuation_log_val v x := by rw [valuation_log_val, valuation_log_val, map_inv₀, WithZero.log_inv]

theorem valuation_div_brunn_minkowski_lattice (hx : x ≠ 0) (hy : y ≠ 0) : valuation_log_val v (x / y) = valuation_log_val v x - valuation_log_val v y := by
  rw [div_eq_mul_inv, valuation_mul_brunn_minkowski_lattice v hx (inv_ne_zero hy), valuation_inv_brunn_minkowski_lattice, sub_eq_add_neg]

theorem valuation_neg_brunn_minkowski_lattice (x : K) : valuation_log_val v (-x) = valuation_log_val v x := by rw [valuation_log_val, valuation_log_val, v.map_neg]

theorem valuation_le_iff_brunn_minkowski_lattice (hx : x ≠ 0) (m : ℤ) : m ≤ valuation_log_val v x ↔ v x ≤ WithZero.exp (-m) := by
  rw [valuation_log_val, le_neg, WithZero.log_le_iff_le_exp (v.ne_zero_iff.2 hx)]

theorem valuation_eq_zero_iff_unit (hx : x ≠ 0) : valuation_log_val v x = 0 ↔ v x = 1 := by
  rw [valuation_log_val, neg_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h, WithZero.log_one]⟩
  rw [← WithZero.exp_log (v.ne_zero_iff.2 hx), h, WithZero.exp_zero]

theorem valuation_sum_lower_bound_brunn_minkowski_lattice {ι : Type} {s : Finset ι} {z : ι → K} {m : ℤ} (h : ∀ i ∈ s, z i ≠ 0 → m ≤ valuation_log_val v (z i))
    (hs : ∑ i ∈ s, z i ≠ 0) : m ≤ valuation_log_val v (∑ i ∈ s, z i) := by
  refine (valuation_le_iff_brunn_minkowski_lattice v hs m).2 (v.map_sum_le fun i hi => ?_)
  by_cases hz : z i = 0
  · simp [hz]
  · exact (valuation_le_iff_brunn_minkowski_lattice v hz m).1 (h i hi hz)

theorem valuation_add_strict_lt (hx : x ≠ 0) (hy : y ≠ 0) (h : valuation_log_val v x < valuation_log_val v y) : x + y ≠ 0 ∧ valuation_log_val v (x + y) = valuation_log_val v x := by
  have boolean_component_weight : v y < v x := by
    rw [valuation_log_val, valuation_log_val, neg_lt_neg_iff] at h
    exact (WithZero.log_lt_log (v.ne_zero_iff.2 hy) (v.ne_zero_iff.2 hx)).1 h
  have := v.map_add_eq_of_lt_left boolean_component_weight
  exact ⟨v.ne_zero_iff.1 (this ▸ v.ne_zero_iff.2 hx), by rw [valuation_log_val, valuation_log_val, this]⟩

theorem valuation_difference_nonneg_brunn_minkowski_lattice (t t' : K) : 0 ≤ local_contribution v t t' := le_max_left _ _

end Order

namespace height_one_spectrum_data
variable {K : Type} [Field K] (X : height_one_spectrum_data K) {u u' u'' : K}

theorem ne_zero_of_equiv (h : u ∈ X.Γ) : u ≠ 0 := left_ne_zero_of_mul_eq_one (X.uniform_avg_unit u h)

theorem gamma_inverse_property (h : u ∈ X.Γ) : X.map_stab u = u⁻¹ := eq_inv_of_mul_eq_one_right (X.uniform_avg_unit u h)

theorem size_nonneg_weighted_size_valuation (u : K) : 0 ≤ X.size u :=
  sum_nonneg fun p _ => mul_nonneg (Int.cast_nonneg (abs_nonneg _)) (X.w_nonneg p)

theorem size_quotient_formula (h : u ≠ 0) (h' : u' ≠ 0) :
    X.size (u / u') = ∑ p, (|valuation_log_val (X.val p) u - valuation_log_val (X.val p) u'| : ℤ) * X.w p := by
  simp only [size, valuation_div_brunn_minkowski_lattice _ h h']

theorem size_quotient_symmetric (h : u ≠ 0) (h' : u' ≠ 0) : X.size (u / u') = X.size (u' / u) := by
  simp only [X.size_quotient_formula h h', X.size_quotient_formula h' h, abs_sub_comm]

theorem size_triangle_inequality_weighted_size_valuation (h : u ≠ 0) (h' : u' ≠ 0) (h'' : u'' ≠ 0) :
    X.size (u / u'') ≤ X.size (u / u') + X.size (u' / u'') := by
  rw [X.size_quotient_formula h h'', X.size_quotient_formula h h', X.size_quotient_formula h' h'', ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul, ← Int.cast_add]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (abs_sub_le _ _ _)) (X.w_nonneg p)

theorem size_component_le_max {ι : Type} [Fintype ι] (z : ι → K) (i : ι) : X.size (z i) ≤ X.computable_list_length_computable_function_closure_5 z :=
  single_le_sum (f := fun i => X.size (z i)) (fun _ _ => X.size_nonneg_weighted_size_valuation _) (mem_univ i)

end height_one_spectrum_data

section Weights
variable {K ι : Type} [Fintype ι] {b : ι → K → ℝ}

theorem E_nonneg (b : ι → K → ℝ) (Y : Finset K) : 0 ≤ total_sum_of_squares b Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem bilinear_form_expansion_brunn_minkowski_lattice (b : ι → K → ℝ) (Y : Finset K) : total_sum_of_squares b Y = ∑ u ∈ Y, ∑ i, b i u ^ 2 := sum_comm

theorem greedy_marginal_property.final_cost_bound {A : Finset K} (h : greedy_marginal_property A b) : total_sum_of_squares b A ≤ Fintype.card ι := by
  simpa [total_sum_of_squares] using sum_le_card_nsmul univ (fun i => top_val (b i) A) 1 fun i _ => (h i).2

theorem subadditivity_over_cover {κ : Type} (hb : ∀ i u, 0 ≤ b i u) {Z : Finset (ι → K)} (s : Finset κ)
    (W : κ → Finset (ι → K)) (h : ∀ z ∈ Z, ∃ k ∈ s, z ∈ W k) : action_2 b Z ≤ ∑ k ∈ s, action_2 b (W k) := by
  classical
  have hp : ∀ z : ι → K, 0 ≤ ∏ i, b i (z i) := fun z => prod_nonneg fun i _ => hb i _
  calc action_2 b Z ≤ ∑ z ∈ Z, ∑ k ∈ s, if z ∈ W k then ∏ i, b i (z i) else 0 := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨k, hk, hz⟩ := h z hz
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if z ∈ W k then ∏ i, b i (z i) else 0)
          (fun k _ => by split_ifs; exacts [hp z, le_rfl]) hk)
        simp only [hz, ite_true]
    _ ≤ ∑ k ∈ s, action_2 b (W k) := by
        rw [sum_comm]
        refine sum_le_sum fun k _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => hp z

end Weights

end valuation_height_bounds_3.brunn_minkowski_lattice
