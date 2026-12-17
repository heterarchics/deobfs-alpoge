module
public import Proofs.poly_variable_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.polynomial_homogenization_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private def homogenize_mvpoly {κ ι : Type} (φ : κ → ι) (a : ι) (N : ℕ) (P : MvPolynomial κ ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ P.support, X a ^ (N - m.degree) * rename φ (monomial m (P.coeff m))

private lemma homogenize_is_homogeneous_polynomial_homogenization_lift {κ ι : Type} (φ : κ → ι) (a : ι) (P : MvPolynomial κ ℤ) :
    (homogenize_mvpoly φ a P.totalDegree P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hd : m.degree ≤ P.totalDegree := le_totalDegree hm
  have h := ((isHomogeneous_X ℤ a).pow (P.totalDegree - m.degree)).mul
    (IsHomogeneous.rename_isHomogeneous (f := φ) (isHomogeneous_monomial (d := m) (P.coeff m) rfl))
  convert h using 1
  omega

private lemma homogenize_coeff_bound {κ ι : Type} (φ : κ → ι) (a : ι) (e : ℕ) (m : κ →₀ ℕ) (c : ℤ)
    (m' : ι →₀ ℕ) : ((X a ^ e * rename φ (monomial m c)).coeff m').natAbs ≤ c.natAbs := by
  classical
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul, one_mul, coeff_monomial]
  split_ifs <;> simp

private lemma homogenize_vars_subset {κ ι : Type} [DecidableEq ι] (φ : κ → ι) (a : ι) (N : ℕ)
    (P : MvPolynomial κ ℤ) : ∀ j ∈ (homogenize_mvpoly φ a N P).vars, j = a ∨ j ∈ Set.range φ := by
  intro j hj
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hj)
  rcases Finset.mem_union.mp (vars_mul _ _ hm) with h | h
  · left
    have := vars_pow (X a : MvPolynomial ι ℤ) _ h
    rwa [vars_X, Finset.mem_singleton] at this
  · right
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
    exact ⟨k, rfl⟩

private lemma aeval_homogenization_equals_aeval {κ ι : Type} (φ : κ → ι) (a : ι) (N : ℕ) (P : MvPolynomial κ ℤ)
    {A : Type} [CommRing A] (z : ι → A) (hz : z a = 1) :
    aeval z (homogenize_mvpoly φ a N P) = aeval (z ∘ φ) P := by
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  simp only [homogenize_mvpoly, map_sum, map_mul, map_pow, aeval_X, hz, one_pow, one_mul, aeval_rename]

private lemma homogenize_pderiv_eq {κ ι : Type} (φ : κ → ι) (hφ : Function.Injective φ) (a : ι)
    (ha : ∀ k, φ k ≠ a) (N : ℕ) (P : MvPolynomial κ ℤ) {A : Type} [CommRing A] (z : ι → A) (hz : z a = 1)
    (k : κ) : aeval z (pderiv (φ k) (homogenize_mvpoly φ a N P)) = aeval (z ∘ φ) (pderiv k P) := by
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  have h0 : pderiv (φ k) (X a : MvPolynomial ι ℤ) = 0 := pderiv_X_of_ne (ha k).symm
  have hp : ∀ n : ℕ, pderiv (φ k) (X a ^ n : MvPolynomial ι ℤ) = 0 := fun n => by
    rw [Derivation.leibniz_pow, h0, smul_zero, smul_zero]
  simp only [homogenize_mvpoly, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Derivation.leibniz, hp, smul_zero, add_zero, pderiv_rename hφ, smul_eq_mul, map_mul, map_pow, aeval_X, hz,
    one_pow, one_mul, aeval_rename]

public theorem variable_substitution_lift_main : variable_substitution_lift := by
  intro κ ι _ φ a hφ ha g P hP
  refine ⟨homogenize_mvpoly φ a P.totalDegree P, ⟨_, homogenize_is_homogeneous_polynomial_homogenization_lift φ a P⟩,
    (homogenize_is_homogeneous_polynomial_homogenization_lift φ a P).totalDegree_le.trans hP.1, fun m' => ?_, homogenize_vars_subset φ a _ P,
    fun A _ z hz => ⟨aeval_homogenization_equals_aeval φ a _ P z hz, homogenize_pderiv_eq φ hφ a ha _ P z hz⟩⟩
  calc ((homogenize_mvpoly φ a P.totalDegree P).coeff m').natAbs
      ≤ ∑ m ∈ P.support, ((X a ^ (P.totalDegree - m.degree) * rename φ
          (monomial m (P.coeff m))).coeff m').natAbs := by
        rw [homogenize_mvpoly, coeff_sum]; exact Int.natAbs_sum_le _ _
    _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs :=
        Finset.sum_le_sum (f := fun m => ((X a ^ (P.totalDegree - m.degree) * rename φ
          (monomial m (P.coeff m))).coeff m').natAbs) fun m _ => homogenize_coeff_bound φ a _ m _ m'
    _ ≤ 2 ^ g := hP.2

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.polynomial_homogenization_lift
