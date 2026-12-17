module
public import Proofs.field_element_sum
public import Proofs.galois_ideal_height_bound

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L}

open Classical in
def mk_finite_support_element (Ps : Finset (place_type_measure_minkowski_constructions L)) (x : place_type_measure_minkowski_constructions L → h.W.M.F) : h.geometric_data where
  supp := Ps
  n := fun p => (h.pair_equiv_fin_mul p).base_point (if p ∈ Ps then x p else 0)
  lub_value := fun p => ((h.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound _ 0).2.1

theorem support_of_finite_product_eq (Ps : Finset (place_type_measure_minkowski_constructions L)) (x : place_type_measure_minkowski_constructions L → h.W.M.F) : (mk_finite_support_element Ps x).supp = Ps := rfl

theorem mk_finite_support_n_at_prime {Ps : Finset (place_type_measure_minkowski_constructions L)} (x : place_type_measure_minkowski_constructions L → h.W.M.F) {p : place_type_measure_minkowski_constructions L} (hp : p ∈ Ps) :
    (mk_finite_support_element Ps x).n p = (h.pair_equiv_fin_mul p).base_point (x p) := by
  simp [mk_finite_support_element, hp]

theorem weight_bound_sum_log_M {Ps : Finset (place_type_measure_minkowski_constructions L)} (x : place_type_measure_minkowski_constructions L → h.W.M.F) (M : place_type_measure_minkowski_constructions L → ℝ)
    (hM : ∀ p ∈ Ps, norm_from_origin (x p).is_rat_of ≤ M p) : h.weighted_log_distance (mk_finite_support_element Ps x) ≤ ∑ p ∈ Ps, h.normalized_log_norm_field_ext_galois_submodule p * M p := by
  unfold masking_structure.weighted_log_distance
  rw [support_of_finite_product_eq]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [mk_finite_support_n_at_prime x hp, (h.pair_equiv_fin_mul p).dist_projection_to_origin_eq_norm]
  refine mul_le_mul_of_nonneg_left (hM p hp) (div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _))
  exact_mod_cast (p.1.P).2.one_lt.le

end additive_combinatorics_sieve.Field.field_galois_approximation
