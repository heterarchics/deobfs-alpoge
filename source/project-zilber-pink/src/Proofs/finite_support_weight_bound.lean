module
public import Proofs.weighted_entropy_sections

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3}

def mk_finite_support_element (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : matroid_structure_entropy_decomposition_determinant_3.geometric_data A where
  supp := Ps
  n := fun P => (A.pl P).nonunit_iff_valuation_lt_one (if P ∈ Ps then x P else 0)
  atom_2 := fun P => ((A.pl P).g_lipschitz_and_bilinear_bound _ 0).2.1

theorem support_of_finite_product_eq (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : (mk_finite_support_element Ps x).supp = Ps := rfl

theorem mk_finite_support_n_at_prime {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) {P : Nat.Primes} (hP : P ∈ Ps) :
    (mk_finite_support_element Ps x).n P = (A.pl P).nonunit_iff_valuation_lt_one (x P) := by
  simp [mk_finite_support_element, hP]

theorem weight_bound_sum_log_M {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) (M : Nat.Primes → ℝ)
    (hM : ∀ P ∈ Ps, p_adic_norm_formula (x P).is_rat_of ≤ M P) : weighted_log_distance (mk_finite_support_element Ps x) ≤ ∑ P ∈ Ps, Real.log P * M P := by
  unfold weighted_log_distance
  rw [support_of_finite_product_eq]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [mk_finite_support_n_at_prime x hP, (A.pl P).dist_projection_to_origin_eq_norm]
  exact mul_le_mul_of_nonneg_left (hM P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))

end additive_combinatorics_sieve
