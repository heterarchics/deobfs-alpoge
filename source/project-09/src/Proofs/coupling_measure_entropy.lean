module

public import Proofs.artin_hasse_coeff_properties
import Proofs.convex_stieltjes_moments

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant
namespace shift_admissible_point
open valued_lattice shifted_valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

structure coupling_measure_structure (F G : shift_admissible_point L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.atom_2 - G.atom_2
  dist_eq_drop : ∀ r, cross_rel F G r = ∫ a, max (a - r) 0 ∂μ

theorem exists_coupling_measure_coupling_measure_entropy (F G : shift_admissible_point L) : ∃ μ, coupling_measure_structure F G μ := by
  obtain ⟨μ, mass, int, mean, eq⟩ :=
    call_option_measure_moments.caratheodory_extension_from_valuation (distance_convex F G) (distance_tendsto_zero_at_infinity F G) (distance_plus_linear_tendsto_at_neg_infinity F G)
  exact ⟨μ, mass, int, mean, fun r => (eq r).symm⟩

namespace coupling_measure_structure
variable {F G : shift_admissible_point L} {μ : Measure ℝ} (h : coupling_measure_structure F G μ)
include h

theorem coupling_measure_is_finite : IsFiniteMeasure μ := ⟨h.mass ▸ ENNReal.ofReal_lt_top⟩

theorem measure_univ_equals_volume : μ.real univ = rank L := by rw [Measure.real, h.mass, ENNReal.toReal_ofReal tau_r_product_nonneg]

theorem reverse_call_valuation_formula (r : ℝ) : cross_rel G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.coupling_measure_is_finite
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := funext fun a => by
    rw [← max_sub_sub_right, max_comm]
    congr 1 <;> ring
  have lin : Integrable (fun a => a + r) μ := h.integrable.add (integrable_const r)
  rw [e, integral_sub (call_option_measure_moments.integrable_prod_x h.integrable _) lin, ← h.dist_eq_drop,
    integral_add h.integrable (integrable_const r), integral_const, h.mean, h.measure_univ_equals_volume, negation_formula, smul_eq_mul]
  ring

theorem shifted_quadratic_integrability (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ symmetric_distance_coupling_measure_entropy (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.coupling_measure_is_finite
  have e₁ : ∀ r, cross_rel (F.shift s) G r = ∫ a, max (a + s - r) 0 ∂μ := fun r => by
    have : cross_rel (F.shift s) G r = cross_rel F G (r - s) := by
      rw [cross_rel, cross_rel, ← rel_shift_invariant_shift_action_properties s F.pt, ← shift_add, add_sub_cancel, shift_pt_simp]
    simp only [this, h.dist_eq_drop, sub_sub_eq_add_sub]
  have e₂ : ∀ r, cross_rel G (F.shift s) r = ∫ a, max (-(a + s) - r) 0 ∂μ := fun r => by
    have : cross_rel G (F.shift s) r = cross_rel G F (s + r) := by rw [cross_rel, cross_rel, shift_pt_simp, ← shift_add, add_comm]
    simp only [this, h.reverse_call_valuation_formula, neg_add', sub_sub]
  have key := call_option_measure_moments.X_squared_integral_equals_v (X := fun a => a + s) (by fun_prop) (h.integrable.add (integrable_const s))
  simp only [← e₁, ← e₂] at key
  rw [norm_sq_eq_integral_sq]
  exact (key ((distance_integrable_on_positive_ray _ _).add (distance_integrable_on_positive_ray _ _))).imp_right .symm

theorem integrable_sq_2 : Integrable (fun a => a ^ 2) μ := by simpa only [add_zero] using (h.shifted_quadratic_integrability 0).1

theorem norm_sq_eq_integral_sq : symmetric_distance_coupling_measure_entropy F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have zero : F.shift 0 = F := shift_admissible_point.ext (shift_zero_is_id _)
  simpa only [add_zero, zero] using (h.shifted_quadratic_integrability 0).2

end coupling_measure_structure

theorem norm_sq_shift_formula (s : ℝ) (F G : shift_admissible_point L) :
    symmetric_distance_coupling_measure_entropy (F.shift s) G ^ 2 = symmetric_distance_coupling_measure_entropy F G ^ 2 + 2 * s * (F.atom_2 - G.atom_2) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := exists_coupling_measure_coupling_measure_entropy F G
  have := h.coupling_measure_is_finite
  have e : (fun a : ℝ => (a + s) ^ 2) = fun a => a ^ 2 + 2 * s * a + s ^ 2 := funext fun a => by ring
  have lin := h.integrable.const_mul (2 * s)
  have product_upper_set : Integrable (fun a => a ^ 2 + 2 * s * a) μ := h.integrable_sq_2.add lin
  rw [(h.shifted_quadratic_integrability s).2, e, integral_add product_upper_set (integrable_const _), integral_add h.integrable_sq_2 lin,
    integral_const_mul, integral_const, h.mean, h.measure_univ_equals_volume, h.norm_sq_eq_integral_sq, smul_eq_mul, mul_comm (rank L)]

theorem distance_bound_by_norm (F G : shift_admissible_point L) : join_meet_val_diff F.pt G.pt ≤ √(rank L) * symmetric_distance_coupling_measure_entropy F G := by
  obtain ⟨μ, h⟩ := exists_coupling_measure_coupling_measure_entropy F G
  have := h.coupling_measure_is_finite
  have e : join_meet_val_diff F.pt G.pt = ∫ a, |a| ∂μ := by
    have : join_meet_val_diff F.pt G.pt = cross_rel F G 0 + cross_rel G F 0 := by simp only [cross_rel, shift_zero_is_id, symmetric_rel_decomposition]
    rw [this, h.dist_eq_drop, h.reverse_call_valuation_formula, ← integral_add (call_option_measure_moments.integrable_prod_x h.integrable 0)
      (call_option_measure_moments.integrable_prod_x (X := fun a => -a) h.integrable.neg 0)]
    simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  have cs := call_option_measure_moments.cauchy_schwarz_L1_bound h.integrable h.integrable_sq_2
  rwa [← e, h.measure_univ_equals_volume, ← h.norm_sq_eq_integral_sq, Real.sqrt_sq (distance_nonneg_coupling_measure_entropy F G)] at cs

theorem norm_bound_from_approx {F G : shift_admissible_point L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : cross_rel F G δ = 0) (h₂ : cross_rel G F δ = 0) :
    symmetric_distance_coupling_measure_entropy F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := exists_coupling_measure_coupling_measure_entropy F G
  have := h.coupling_measure_is_finite
  replace h₁ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (call_option_measure_moments.integrable_prod_x h.integrable δ)).1 ((h.dist_eq_drop δ).symm.trans h₁)
  replace h₂ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (call_option_measure_moments.integrable_prod_x (X := fun a => -a) h.integrable.neg δ)).1 ((h.reverse_call_valuation_formula δ).symm.trans h₂)
  have bound : ∫ a, a ^ 2 ∂μ ≤ ∫ _, δ ^ 2 ∂μ := by
    refine integral_mono_ae h.integrable_sq_2 (integrable_const _) ?_
    filter_upwards [h₁, h₂] with a up down
    have up : a - δ ≤ 0 := max_eq_right_iff.1 up
    have down : -a - δ ≤ 0 := max_eq_right_iff.1 down
    exact sq_le_sq' (by linarith) (by linarith)
  rw [integral_const, h.measure_univ_equals_volume, ← h.norm_sq_eq_integral_sq, smul_eq_mul] at bound
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt tau_r_product_nonneg, mul_comm]

end shift_admissible_point
end entropy_decomposition_determinant
