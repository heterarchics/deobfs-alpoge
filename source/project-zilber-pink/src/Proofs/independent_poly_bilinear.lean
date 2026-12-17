module

public import Proofs.bracket_convexity_bound
public import Proofs.isometry_on_units
public import Proofs.kernel_equivariance_local
public import Proofs.bilinear_filtration_disjoint

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {Γ Δ : Type}

theorem independent_pl_annihilation (hI : isometry_on_units A) (ℓ : Nat.Primes) {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z Z')
    {p : path_x pair_index_type_entropy_decomposition_determinant} (hp : p.exact_normal_structure) (hu : stabilizer_of_coloring Z (A.F p)) {x : A.M.F} (hx : stabilizer_of_coloring Z' x) (hx0 : x.step_mean = 0) :
    codimension_irreducible_component_dimension_3 (A.pl ℓ) (A.F p) x = 0 := by
  have hu0 : (A.F p).step_mean = 0 := (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hp).1
  have hip : fin_sum_inclusion (A.F p) x = 0 := inner_indep_families_zero one_point_weighted_sum_probabilistic_independence_bounds (implies_probabilistic_independence_bounds_5 hp) hu hx
  have hnn := difference_nonneg (A.pl ℓ) hu0 hx0
  have hb := bilinear_form_nonpositive_independent hI ℓ one_point_weighted_sum_probabilistic_independence_bounds hp hu hx hx0
  unfold codimension_irreducible_component_dimension_3 at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem indep_bilinear_inequality (hI : isometry_on_units A) (ℓ : Nat.Primes) {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z Z')
    {p : path_x pair_index_type_entropy_decomposition_determinant} (hp : p.exact_normal_structure) (hu : stabilizer_of_coloring Z (A.F p)) {x : A.M.F} (hx : stabilizer_of_coloring Z' x) (hx0 : x.step_mean = 0)
    {y : A.M.F} (hy : y.step_mean = 0) :
    (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one x) + fin_sum_inclusion y (A.F p) ≤ (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one (x ⊞₂ A.F p)) := by
  have hd := independent_pl_annihilation hI ℓ one_point_weighted_sum_probabilistic_independence_bounds hp hu hx hx0
  have h := bump_function_inequality (A.pl ℓ) hy hx0 (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hp).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end additive_combinatorics_sieve
