module

public import Proofs.coupling_measure_distance
import Proofs.convex_integral_squeeze

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_data_field_galois_approximation
open valued_lattice shifted_valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

structure coupling_measure_structure (F G : filtration_data_field_galois_approximation L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.lub_value - G.lub_value
  eq_drop : ∀ r, cross_rel F G r = ∫ a, max (a - r) 0 ∂μ

theorem exists_finite_measure_for_lattice_pair (F G : filtration_data_field_galois_approximation L) : ∃ μ, coupling_measure_structure F G μ := by
  obtain ⟨μ, hm, hi, he, hl⟩ := call_option_measure_moments.caratheodory_extension (convex_on F G) (distance_tendsto_zero_at_infinity F G)
    (distance_asymptotic_limit F G)
  exact ⟨μ, hm, hi, he, fun r => (hl r).symm⟩

namespace coupling_measure_structure
variable {F G : filtration_data_field_galois_approximation L} {μ : Measure ℝ} (h : coupling_measure_structure F G μ)
include h

theorem measure_is_finite_coupling_measure_integrability : IsFiniteMeasure μ :=
  ⟨by rw [h.mass]; exact ENNReal.ofReal_lt_top⟩

theorem total_measure_eq : μ.real univ = rank L := by
  rw [Measure.real, h.mass, ENNReal.toReal_ofReal shifted_valued_lattice.tau_r_product_nonneg]

theorem one_sided_distance_as_integral (r : ℝ) : cross_rel G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.measure_is_finite_coupling_measure_integrability
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := by
    funext a; rw [max_def, max_def]; split_ifs <;> linarith
  rw [e, integral_sub (g := fun a => a + r) (call_option_measure_moments.integrable_sign_function h.integrable (-r))
    (h.integrable.add (integrable_const r)), integral_add h.integrable (integrable_const r), h.mean,
    integral_const, smul_eq_mul, h.total_measure_eq, ← h.eq_drop, negation_distance_formula F G r]
  ring

theorem shifted_squared_distance_as_integral (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ symmetric_distance_coupling_measure_entropy (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.measure_is_finite_coupling_measure_integrability
  have e (r : ℝ) : cross_rel (F.shift s) G r + cross_rel G (F.shift s) r =
      ∫ a, max ((a + s) - r) 0 ∂μ + ∫ a, max (-(a + s) - r) 0 ∂μ := by
    have e1 : cross_rel (F.shift s) G r = cross_rel F G (r - s) := by
      simp only [cross_rel, shift_pt_simp]
      rw [← shifted_valued_lattice.shift_preserves_relation_shift_action_properties s F.pt, ← shifted_valued_lattice.shift_add, add_sub_cancel]
    have e2 : cross_rel G (F.shift s) r = cross_rel G F (r + s) := by
      simp only [cross_rel, shift_pt_simp, ← shifted_valued_lattice.shift_add]
    rw [e1, e2, h.eq_drop, h.one_sided_distance_as_integral]
    congr! 4 <;> ring
  obtain ⟨hi, hq⟩ := call_option_measure_moments.gaussian_variance_integral (X := fun a => a + s) (by fun_prop)
    (h.integrable.add (integrable_const s)) (((distance_integrable_on_positive_reals _ G).add
      (distance_integrable_on_positive_reals G _)).congr_fun (fun r _ => e r) measurableSet_Ioi)
  exact ⟨hi, by rw [filtration_data_field_galois_approximation.squared_distance_as_integral, hq]; simp only [e]⟩

theorem square_integrable_wrt_measure : Integrable (fun a => a ^ 2) μ := by
  simpa using (h.shifted_squared_distance_as_integral 0).1

theorem squared_distance_as_integral : symmetric_distance_coupling_measure_entropy F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have e : F.shift 0 = F := filtration_data_field_galois_approximation.ext (by simp [shifted_valued_lattice.shift_zero_eq_id_lattice_rank_shift_3])
  simpa [e] using (h.shifted_squared_distance_as_integral 0).2

end coupling_measure_structure

theorem shifted_squared_distance_expansion (s : ℝ) (F G : filtration_data_field_galois_approximation L) :
    symmetric_distance_coupling_measure_entropy (F.shift s) G ^ 2 = symmetric_distance_coupling_measure_entropy F G ^ 2 + 2 * s * (F.lub_value - G.lub_value) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := exists_finite_measure_for_lattice_pair F G
  have := h.measure_is_finite_coupling_measure_integrability
  have j : Integrable (fun a : ℝ => 2 * s * a) μ := h.integrable.const_mul (2 * s)
  have e (a : ℝ) : (a + s) ^ 2 = a ^ 2 + 2 * s * a + s ^ 2 := by ring
  simp_rw [(h.shifted_squared_distance_as_integral s).2, h.squared_distance_as_integral, e]
  rw [integral_add (f := fun a => a ^ 2 + 2 * s * a) (h.square_integrable_wrt_measure.add j) (integrable_const _),
    integral_add h.square_integrable_wrt_measure j,
    integral_const_mul, h.mean, integral_const, smul_eq_mul, h.total_measure_eq]
  ring

theorem point_distance_bounded_by_sqrt_rank_times_distance (F G : filtration_data_field_galois_approximation L) : D1_lt_d F.pt G.pt ≤ √(rank L) * symmetric_distance_coupling_measure_entropy F G := by
  obtain ⟨μ, h⟩ := exists_finite_measure_for_lattice_pair F G
  have := h.measure_is_finite_coupling_measure_integrability
  have hd : D1_lt_d F.pt G.pt = cross_rel F G 0 + cross_rel G F 0 := by
    simp only [cross_rel, shifted_valued_lattice.shift_zero_eq_id_lattice_rank_shift_3, D1_lt_d, valued_lattice.rel]
    rw [inf_comm G.pt]; linarith [valued_lattice.val_add_modular F.pt G.pt]
  rw [hd, h.eq_drop, h.one_sided_distance_as_integral, ← integral_add (call_option_measure_moments.integrable_sign_function h.integrable 0)
    (call_option_measure_moments.integrable_sign_function (X := fun a => -a) h.integrable.neg 0)]
  simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  refine (call_option_measure_moments.cauchy_schwarz_L1_L2_bound (X := fun a => a) h.integrable h.square_integrable_wrt_measure).trans_eq ?_
  rw [h.total_measure_eq, ← h.squared_distance_as_integral, Real.sqrt_sq (distance_nonneg_coupling_measure_entropy F G)]

theorem distance_bound_from_one_sided {F G : filtration_data_field_galois_approximation L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : cross_rel F G δ = 0)
    (h₂ : cross_rel G F δ = 0) :
    symmetric_distance_coupling_measure_entropy F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := exists_finite_measure_for_lattice_pair F G
  have := h.measure_is_finite_coupling_measure_integrability
  have derivation_pair_in_closure := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (call_option_measure_moments.integrable_sign_function h.integrable δ)).1 ((h.eq_drop δ).symm.trans h₁)
  have total_scale := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (call_option_measure_moments.integrable_sign_function (X := fun a => -a) h.integrable.neg δ)).1 ((h.one_sided_distance_as_integral δ).symm.trans h₂)
  have hb : ∀ᵐ a ∂μ, a ^ 2 ≤ δ ^ 2 := by
    filter_upwards [derivation_pair_in_closure, total_scale] with a e1 e2
    simp only [Pi.zero_apply, max_eq_right_iff, sub_nonpos] at e1 e2
    nlinarith
  refine (pow_le_pow_iff_left₀ (distance_nonneg_coupling_measure_entropy F G) (mul_nonneg hδ (Real.sqrt_nonneg _))
    two_ne_zero).1 ?_
  rw [h.squared_distance_as_integral, mul_pow, Real.sq_sqrt shifted_valued_lattice.tau_r_product_nonneg, ← h.total_measure_eq]
  exact (integral_mono_ae h.square_integrable_wrt_measure (integrable_const _) hb).trans_eq (by simp [mul_comm])

end filtration_data_field_galois_approximation
end entropy_decomposition_determinant
