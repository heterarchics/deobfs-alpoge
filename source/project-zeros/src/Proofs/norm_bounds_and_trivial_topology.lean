module
public import Proofs.galois_data_reduction
import Proofs.projection_orth_decomp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.norm_topology_distance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_le_const_of_mem {L : Type} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_threshold_probabilistic_independence_bounds x R) : x ≤ step_function_structure_entropy_decomposition_determinant.const R := by
  intro a
  rw [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem neg_const_le_of_mem {L : Type} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_threshold_probabilistic_independence_bounds x R) : step_function_structure_entropy_decomposition_determinant.const (-R) ≤ x := by
  intro a
  rw [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem max_plus_delta_bound {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (r_nonneg : 0 ≤ R) (expansion_zero_level : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have h_max_le_s : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans r_nonneg (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num

theorem trivial_sub_count_one (w : main_construction_data_additive_combinatorics_sieve L) : entropy_decomposition_determinant.top_val (w.W.M.Sub Unit) = 1 := finite_strict_complete_distance.val_eq_M_val.trans w.W.mass

theorem field_res_sub_unit_eq_one (w : main_construction_data_additive_combinatorics_sieve L) (q : place_type_measure_minkowski_constructions L) : entropy_decomposition_determinant.top_val ((w.A.res q.1.P).M.Sub Unit) = 1 :=
  finite_strict_complete_distance.val_eq_M_val.trans (w.A.res q.1.P).mass

theorem squared_distance_energy_bound (w : main_construction_data_additive_combinatorics_sieve L) (q : place_type_measure_minkowski_constructions L) (y z : w.W.M.F) :
    dist y z ^ 2 = dist (w.field_map q y) (w.field_map q z) ^ 2 +
      2 * (inner_product_form (w.field_map q y).is_rat_of (w.field_map q z).is_rat_of - inner_product_form y.is_rat_of z.is_rat_of) := by
  obtain ⟨m1, n1⟩ := masking_structure.restriction_preserves_invariants (h := w.tomasking_structure) q y
  obtain ⟨double_poly_map, composite_ceil⟩ := masking_structure.restriction_preserves_invariants (h := w.tomasking_structure) q z
  rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub (field_res_sub_unit_eq_one w q), step_function_structure_entropy_decomposition_determinant.proj_mul_sub (trivial_sub_count_one w), m1, double_poly_map]
  unfold inner_product_form
  rw [n1, composite_ceil]
  ring

theorem dist_bound_with_defect (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {y z : w.W.M.F} (hy : w.finite_step_range_condition y) (hz : w.finite_step_range_condition z) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ w.local_cross_term p y z R ∧
      dist (w.field_map p (y ⊞₂ z)) (w.field_map p y ⊞₂ w.field_map p z) ^ 2 ≤ 8 * R * w.local_cross_term p y z R ∧
        dist y z ^ 2 ≤ dist (w.field_map p y) (w.field_map p z) ^ 2 + 8 * R * w.local_cross_term p y z R := by
  have e := masking_structure.parallelogram_law_bound (h := w.tomasking_structure) (p := p) hy hz hR
  have i := masking_structure.monotonicity_under_prime_map (h := w.tomasking_structure) p y z
  have d := squared_distance_energy_bound w p y z
  have s := sq_nonneg (dist (w.field_map p (y ⊞₂ z)) (w.field_map p y ⊞₂ w.field_map p z))
  have z_sub_x_ne_zero : 0 ≤ 8 * R * w.local_cross_term p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 z_sub_x_ne_zero, by linarith, by linarith⟩

def trivial_valuation_valuation_lipschitz_support_properties (w : main_construction_data_additive_combinatorics_sieve L) : w.geometric_data := ⟨∅, fun _ => filtration_data_field_galois_approximation.o, fun q => (w.pair_equiv_fin_mul q).rank_zero_eq_zero⟩

theorem trivial_filter_eval (w : main_construction_data_additive_combinatorics_sieve L) (x : w.W.M.F) : w.corrected_integral_def (trivial_valuation_valuation_lipschitz_support_properties w) x = w.rat_integral_def x := by
  simp [masking_structure.corrected_integral_def, trivial_valuation_valuation_lipschitz_support_properties]

theorem scalar_mul_preserves_property_norm_topology_distance (w : main_construction_data_additive_combinatorics_sieve L) {y : w.W.M.F} (hy : w.finite_step_range_condition y) (c : ℝ) : w.finite_step_range_condition (y.translate_step c) := by
  refine ⟨hy.1.subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a - c, by simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]⟩
  · simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
    exact hy.2 (a - c)

theorem prime_indexed_map_coincides (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (y : w.W.M.F) :
    w.residual_map P y = w.field_map (w.prime_index_pair P hP) y := by
  unfold main_construction_data_additive_combinatorics_sieve.residual_map main_construction_data_additive_combinatorics_sieve.prime_index_pair
  rw [dif_pos hP]

end additive_combinatorics_sieve.Field.field_galois_approximation.norm_topology_distance
