module
public import Proofs.bracket_convexity_bound
public import Proofs.field_isometry_surjection
public import Proofs.kernel_equivariance_local
public import Proofs.bilinear_form_nonpositive

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {Γ Δ : Type}

theorem independent_pl_annihilation (hI : isometry_on_units h) (p : transcendental_witness L) {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z Z')
    {a : path_x pair_index_type_entropy_decomposition_determinant} (ha : a.exact_normal_structure) (hu : stabilizer_of_coloring Z (h.W.F a)) {x : h.W.M.F} (hx : stabilizer_of_coloring Z' x) (hx0 : x.step_mean = 0) :
    codimension_irreducible_component_dimension_3 (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) (h.W.F a) x = 0 := by
  have hu0 : (h.W.F a).step_mean = 0 := (h.W.F_d_vanishes ha).1
  haveI := h.is_dense_field_ext
  have hip : fin_sum_inclusion (h.W.F a) x = 0 := inner_indep_families_zero one_point_weighted_sum_probabilistic_independence_bounds (implies_probabilistic_independence_bounds_5 ha) hu hx
  have hnn := difference_nonneg (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) hu0 hx0
  have hb := bilinear_form_nonpositive_independent hI p one_point_weighted_sum_probabilistic_independence_bounds ha hu hx hx0
  unfold codimension_irreducible_component_dimension_3 at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem indep_bilinear_inequality (hI : isometry_on_units h) (p : transcendental_witness L) {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z Z')
    {a : path_x pair_index_type_entropy_decomposition_determinant} (ha : a.exact_normal_structure) (hu : stabilizer_of_coloring Z (h.W.F a)) {x : h.W.M.F} (hx : stabilizer_of_coloring Z' x) (hx0 : x.step_mean = 0)
    {y : h.W.M.F} (hy : y.step_mean = 0) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one x) + fin_sum_inclusion y (h.W.F a) ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (x ⊞₂ h.W.F a)) := by
  have hd := independent_pl_annihilation hI p one_point_weighted_sum_probabilistic_independence_bounds ha hu hx hx0
  have h' := bump_function_inequality (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) hy hx0 (h.W.F_d_vanishes ha).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h'
  exact h'

end additive_combinatorics_sieve.Field.field_galois_approximation
