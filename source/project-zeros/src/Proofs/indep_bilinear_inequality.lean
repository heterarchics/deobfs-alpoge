module
public import Proofs.bracket_convexity_bound
public import Proofs.field_isometry_condition
public import Proofs.kernel_equivariance_local
public import Proofs.bilinear_form_nonpositive

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {Γ Δ : Type}

theorem independent_pl_annihilation (hI : isometry_on_units h) (p : place_type_measure_minkowski_constructions L) {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z Z')
    {a : path_x pair_index_type_entropy_decomposition_determinant} (ha : a.is_admissible_path_admissible_path_inner_product) (hu : stabilizer_of_coloring Z (h.W.F a)) {x : h.W.M.F} (hx : stabilizer_of_coloring Z' x) (hx0 : x.step_mean = 0) :
    negative_inner_sum (h.pair_equiv_fin_mul p) (h.W.F a) x = 0 := by
  have hu0 : (h.W.F a).step_mean = 0 := (h.W.F_d_vanishes ha).1
  haveI := h.is_dense_field_ext
  have hip : inner_product_form (h.W.F a) x = 0 := inner_indep_families_zero one_point_weighted_sum_probabilistic_independence_bounds (implies_probabilistic_independence_bounds_5 ha) hu hx
  have hnn := difference_nonneg (h.pair_equiv_fin_mul p) hu0 hx0
  have hb := bilinear_form_nonpositive_independent hI p one_point_weighted_sum_probabilistic_independence_bounds ha hu hx hx0
  unfold negative_inner_sum at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem indep_bilinear_inequality (hI : isometry_on_units h) (p : place_type_measure_minkowski_constructions L) {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z Z')
    {a : path_x pair_index_type_entropy_decomposition_determinant} (ha : a.is_admissible_path_admissible_path_inner_product) (hu : stabilizer_of_coloring Z (h.W.F a)) {x : h.W.M.F} (hx : stabilizer_of_coloring Z' x) (hx0 : x.step_mean = 0)
    {y : h.W.M.F} (hy : y.step_mean = 0) :
    (h.pair_equiv_fin_mul p).b y ((h.pair_equiv_fin_mul p).base_point x) + inner_product_form y (h.W.F a) ≤ (h.pair_equiv_fin_mul p).b y ((h.pair_equiv_fin_mul p).base_point (x ⊞₂ h.W.F a)) := by
  have hd := independent_pl_annihilation hI p one_point_weighted_sum_probabilistic_independence_bounds ha hu hx hx0
  have h' := bump_function_inequality (h.pair_equiv_fin_mul p) hy hx0 (h.W.F_d_vanishes ha).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h'
  exact h'

end additive_combinatorics_sieve.Field.field_galois_approximation
