import Proofs.transcendence_valuation_bounds

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero D

variable {F : Type} [Field F]

def homogenize_mvpoly (D : ℕ) (p : F[X]) : analytic_growth_bounds F :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (D - k) + Finsupp.single 1 k) (p.coeff k)

private def poly_implies_tower_bound (D k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (D - k) + Finsupp.single 1 k

private lemma homogenization_exponent_second_component (D k : ℕ) : poly_implies_tower_bound D k 1 = k := by
  simp [poly_implies_tower_bound]

private lemma to_finsupp_injective (D : ℕ) : Function.Injective (poly_implies_tower_bound D) := fun j k h => by
  simpa [homogenization_exponent_second_component] using congrArg (· 1) h

private lemma homogenization_coeff_preserved (D : ℕ) (p : F[X]) (k : ℕ) :
    (homogenize_mvpoly D p).coeff (poly_implies_tower_bound D k) = p.coeff k := by
  classical
  rw [homogenize_mvpoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change ∑ j ∈ p.support, (if poly_implies_tower_bound D j = poly_implies_tower_bound D k then p.coeff j else 0) = p.coeff k
  simp_rw [(to_finsupp_injective D).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

private lemma homogenization_vanishing_coeff (D : ℕ) (p : F[X]) {m : Fin 2 →₀ ℕ}
    (hm : ∀ k, poly_implies_tower_bound D k ≠ m) : (homogenize_mvpoly D p).coeff m = 0 := by
  classical
  rw [homogenize_mvpoly, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd h (hm k)

private lemma support_of_homogenization (D : ℕ) (p : F[X]) :
    (homogenize_mvpoly D p).support = p.support.map ⟨poly_implies_tower_bound D, to_finsupp_injective D⟩ := by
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

theorem homogenize_is_homogeneous_polynomial_homogenization_lift {D : ℕ} {p : F[X]} (hp : p.natDegree ≤ D) :
    (homogenize_mvpoly D p).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.isHomogeneous_monomial _ ?_
  have hk : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

theorem eval_homogenization_equals_eval {S : Type} [CommRing S] (φ : F →+* S) (t : S) (D : ℕ) (p : F[X]) :
    MvPolynomial.eval₂Hom φ ![1, t] (homogenize_mvpoly D p) = p.eval₂ φ t := by
  rw [homogenize_mvpoly, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp

theorem height_of_homogenization [NumberField F] (D : ℕ) (p : F[X]) :
    height_of_mv_polynomial (homogenize_mvpoly D p) = ∑ k ∈ p.support, diophantine_approximation_height_bounds.ht (p.coeff k) := by
  rw [height_of_mv_polynomial, support_of_homogenization, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, homogenization_coeff_preserved]

end bounded_height_framework.height_bound_transcendence
