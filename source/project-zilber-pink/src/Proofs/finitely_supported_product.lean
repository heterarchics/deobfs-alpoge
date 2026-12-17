module
public import Proofs.field_element_sum_def
public import Proofs.galois_ideal_short_vector

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L}

open Classical in
def mk_finite_support_element (Ps : Finset (transcendental_witness L)) (x : transcendental_witness L → h.W.M.F) : h.geometric_data where
  supp := Ps
  n := fun p => (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (if p ∈ Ps then x p else 0)
  atom_2 := fun p => ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).g_lipschitz_and_bilinear_bound _ 0).2.1

theorem support_of_finite_product_eq (Ps : Finset (transcendental_witness L)) (x : transcendental_witness L → h.W.M.F) : (mk_finite_support_element Ps x).supp = Ps := rfl

theorem mk_finite_support_n_at_prime {Ps : Finset (transcendental_witness L)} (x : transcendental_witness L → h.W.M.F) {p : transcendental_witness L} (hp : p ∈ Ps) :
    (mk_finite_support_element Ps x).n p = (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (x p) := by
  simp [mk_finite_support_element, hp]

theorem weight_bound_sum_log_M {Ps : Finset (transcendental_witness L)} (x : transcendental_witness L → h.W.M.F) (M : transcendental_witness L → ℝ)
    (hM : ∀ p ∈ Ps, p_adic_norm_formula (x p).is_rat_of ≤ M p) : h.weighted_log_distance (mk_finite_support_element Ps x) ≤ ∑ p ∈ Ps, h.normalized_log_norm_field_ext_galois_submodule p * M p := by
  unfold masking_structure.weighted_log_distance
  rw [support_of_finite_product_eq]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [mk_finite_support_n_at_prime x hp, (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).dist_projection_to_origin_eq_norm]
  refine mul_le_mul_of_nonneg_left (hM p hp) (div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _))
  exact_mod_cast (p.1.P).2.one_lt.le

end additive_combinatorics_sieve.Field.field_galois_approximation
