module
public import Proofs.generic_injectivity_locus

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {ι : Type} {d : ℕ}

public theorem prime_to_monic_implication_gaussian_theta_transformations_2 : prime_to_monic_implication_gaussian_theta_transformations_3 := by
  intro hN hF ι _ P h d 𝒢 hP hpres g p hg
  obtain ⟨N, valuation_bound_submodule_2, h_descent_approx⟩ := hN ι P h d 𝒢 hP hpres g hg
  choose E he_exists h_poly_comb_prop using hpres.2.2.2.2.1
  filter_upwards [hF ι d 𝒢.coord E N he_exists valuation_bound_submodule_2 p] with a ha
  intro x hx hgx
  exact ha x ⟨fun i => h_poly_comb_prop i x hx.1, h_descent_approx x hx.1 hgx⟩ hx.2

private lemma continuous_composition_eval {Z : Type} [TopologicalSpace Z]
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) {s : Z → Fin d → ℂ} {y : Z → ℂ}
    (hs : Continuous s) (hy : Continuous y) : Continuous fun z => eval_poly_at_point_gaussian_theta_transformations F (s z) (y z) := by
  have : (fun z => eval_poly_at_point_gaussian_theta_transformations F (s z) (y z)) = fun z =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval (s z) (F.coeff k) * y z ^ k := by
    funext z
    rw [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact continuous_finsetSum _ fun k _ =>
    ((MvPolynomial.continuous_eval _).comp hs).mul (hy.pow k)

private lemma is_closed_implicit_set (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) :
    IsClosed (common_zero_set_gaussian_theta_transformations coord E N) := by
  have hs : Continuous fun x : ι → ℂ => fun j => eval x (coord j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have : common_zero_set_gaussian_theta_transformations coord E N =
      (⋂ i, {x | eval_poly_at_point_gaussian_theta_transformations (E i) (fun j => eval x (coord j)) (x i) = 0}) ∩
        {x | eval (fun j => eval x (coord j)) N = 0} := by
    ext x
    simp [common_zero_set_gaussian_theta_transformations]
  rw [this]
  exact (isClosed_iInter fun i =>
    isClosed_eq (continuous_composition_eval (E i) hs (continuous_apply i)) continuous_const).inter
    (isClosed_eq ((MvPolynomial.continuous_eval N).comp hs) continuous_const)

public theorem closed_to_monic_implication_gaussian_theta_transformations_2 :
    closed_to_monic_implication_gaussian_theta_transformations_3 := by
  intro hA hB ι _ d coord E N hE hN p
  exact hA ι d _ p (is_closed_implicit_set coord E N)
    fun i₀ b => hB ι d coord E N hE hN p i₀ b

end bounded_height_framework.gaussian_theta_transformations
