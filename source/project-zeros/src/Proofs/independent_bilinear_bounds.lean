module

public import Proofs.bracket_convexity_bound
public import Proofs.surjective_isometry_units
public import Proofs.kernel_equivariance_local
public import Proofs.bilinear_form_filtrations

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {Γ Δ : Type}

theorem independent_pl_annihilation (hI : isometry_on_units A) (ℓ : Nat.Primes) {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z Z')
    {p : path_x pair_index_type_entropy_decomposition_determinant} (hp : p.is_admissible_path_admissible_path_inner_product) (hu : stabilizer_of_coloring Z (A.F p)) {x : A.M.F} (hx : stabilizer_of_coloring Z' x) (hx0 : x.step_mean = 0) :
    negative_inner_sum (A.pl ℓ) (A.F p) x = 0 := by
  have hu0 : (A.F p).step_mean = 0 := (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hp).1
  have hip : inner_product_form (A.F p) x = 0 := inner_indep_families_zero one_point_weighted_sum_probabilistic_independence_bounds (implies_probabilistic_independence_bounds_5 hp) hu hx
  have hnn := difference_nonneg (A.pl ℓ) hu0 hx0
  have hb := bilinear_form_nonpositive_independent hI ℓ one_point_weighted_sum_probabilistic_independence_bounds hp hu hx hx0
  unfold negative_inner_sum at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem indep_bilinear_inequality (hI : isometry_on_units A) (ℓ : Nat.Primes) {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z Z')
    {p : path_x pair_index_type_entropy_decomposition_determinant} (hp : p.is_admissible_path_admissible_path_inner_product) (hu : stabilizer_of_coloring Z (A.F p)) {x : A.M.F} (hx : stabilizer_of_coloring Z' x) (hx0 : x.step_mean = 0)
    {y : A.M.F} (hy : y.step_mean = 0) :
    (A.pl ℓ).b y ((A.pl ℓ).base_point x) + inner_product_form y (A.F p) ≤ (A.pl ℓ).b y ((A.pl ℓ).base_point (x ⊞₂ A.F p)) := by
  have hd := independent_pl_annihilation hI ℓ one_point_weighted_sum_probabilistic_independence_bounds hp hu hx hx0
  have h := bump_function_inequality (A.pl ℓ) hy hx0 (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hp).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end additive_combinatorics_sieve
