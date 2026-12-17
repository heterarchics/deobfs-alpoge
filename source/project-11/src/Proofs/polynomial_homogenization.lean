import Proofs.transcendental_derivation_data

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

variable {F : Type} [Field F]

def homogenize_degree_d (D : ℕ) (p : F[X]) : analytic_growth_bounds F :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (D - k) + Finsupp.single 1 k) (p.coeff k)

private def homogenization_exponent_pair (D k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (D - k) + Finsupp.single 1 k

private lemma homogenization_exponent_second_component (D k : ℕ) : homogenization_exponent_pair D k 1 = k := by
  simp [homogenization_exponent_pair]

private lemma to_finsupp_injective (D : ℕ) : Function.Injective (homogenization_exponent_pair D) := fun j k h => by
  simpa [homogenization_exponent_second_component] using congrArg (· 1) h

private lemma homogenization_coeff_preserved (D : ℕ) (p : F[X]) (k : ℕ) :
    (homogenize_degree_d D p).coeff (homogenization_exponent_pair D k) = p.coeff k := by
  classical
  rw [homogenize_degree_d, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change ∑ j ∈ p.support, (if homogenization_exponent_pair D j = homogenization_exponent_pair D k then p.coeff j else 0) = p.coeff k
  simp_rw [(to_finsupp_injective D).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

private lemma homogenization_vanishing_coeff (D : ℕ) (p : F[X]) {m : Fin 2 →₀ ℕ}
    (hm : ∀ k, homogenization_exponent_pair D k ≠ m) : (homogenize_degree_d D p).coeff m = 0 := by
  classical
  rw [homogenize_degree_d, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd h (hm k)

private lemma support_of_homogenization (D : ℕ) (p : F[X]) :
    (homogenize_degree_d D p).support = p.support.map ⟨homogenization_exponent_pair D, to_finsupp_injective D⟩ := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, MvPolynomial.mem_support_iff,
    Polynomial.mem_support_iff]
  constructor
  · intro h
    by_contra kernel_nonzero
    simp only [not_exists, not_and] at kernel_nonzero
    refine h (homogenization_vanishing_coeff D p fun k hk => ?_)
    subst hk
    exact kernel_nonzero k (by rwa [homogenization_coeff_preserved] at h) rfl
  · rintro ⟨k, hk, rfl⟩
    rwa [homogenization_coeff_preserved]

theorem homogenization_is_homogeneous_height_bound_transcendence {D : ℕ} {p : F[X]} (hp : p.natDegree ≤ D) :
    (homogenize_degree_d D p).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.isHomogeneous_monomial _ ?_
  have hk : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

theorem eval_homogenization_equals_eval {S : Type} [CommRing S] (φ : F →+* S) (t : S) (D : ℕ) (p : F[X]) :
    MvPolynomial.eval₂Hom φ ![1, t] (homogenize_degree_d D p) = p.eval₂ φ t := by
  rw [homogenize_degree_d, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp

theorem height_of_homogenization [NumberField F] (D : ℕ) (p : F[X]) :
    height_of_mv_polynomial (homogenize_degree_d D p) = ∑ k ∈ p.support, diophantine_approximation_height_bounds.ht (p.coeff k) := by
  rw [height_of_mv_polynomial, support_of_homogenization, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, homogenization_coeff_preserved]

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
