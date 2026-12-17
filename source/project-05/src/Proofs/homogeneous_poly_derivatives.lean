module
public import Proofs.iterate_homogeneous_eval

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open MvPolynomial

namespace height_bound_framework

section subalgebra_extension_existence

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {n : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous n) (c : S) (x : Fin 2 → S) : aeval (c • x) G = c ^ n * aeval x G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hG.degree_eq_sum_deg_support hm]
  ring

theorem euler_homogeneous_identity_homogeneous_polynomial_identities {n : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous n)
    (x : Fin 2 → S) :
    x 0 * aeval x (pderiv 0 G) + x 1 * aeval x (pderiv 1 G) = n * aeval x G := by
  have := congrArg (aeval x) hG.sum_X_mul_pderiv
  simpa [Fin.sum_univ_two] using this

theorem chain_rule_pderiv (Ψ : Fin 2 → MvPolynomial (Fin 2) R) (G : MvPolynomial (Fin 2) R)
    (i : Fin 2) : pderiv i (bind₁ Ψ G) = ∑ j, bind₁ Ψ (pderiv j G) * pderiv i (Ψ j) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    fin_cases j <;> simp [Fin.sum_univ_two, hp, pderiv_X, Pi.single_apply] <;> ring

theorem jacobian_relation_composed_homogeneous {Ψ : Fin 2 → MvPolynomial (Fin 2) R} {n : ℕ}
    {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous n) {x y : Fin 2 → S}
    (hy : ∀ j, aeval x (Ψ j) = y j) (h_min_spec : aeval y G = 0) :
    y 1 * aeval x (pderiv 0 (bind₁ Ψ G)) = aeval y (pderiv 0 G) *
        (y 1 * aeval x (pderiv 0 (Ψ 0)) - y 0 * aeval x (pderiv 0 (Ψ 1))) ∧
      y 0 * aeval x (pderiv 0 (bind₁ Ψ G)) = -(aeval y (pderiv 1 G) *
        (y 1 * aeval x (pderiv 0 (Ψ 0)) - y 0 * aeval x (pderiv 0 (Ψ 1)))) := by
  have hxy : (fun j => aeval x (Ψ j)) = y := funext hy
  have e := euler_homogeneous_identity_homogeneous_polynomial_identities hG y
  rw [h_min_spec, mul_zero] at e
  simp only [chain_rule_pderiv, Fin.sum_univ_two, map_add, map_mul, aeval_bind₁, hxy]
  constructor
  · linear_combination aeval x (pderiv 0 (Ψ 1)) * e
  · linear_combination aeval x (pderiv 0 (Ψ 0)) * e

end subalgebra_extension_existence

section filtration_data_structure_submodule_filtration_floor_decomposition

variable {F : Type} [Field F] {K : Type*} [Field K] [Algebra F K]

theorem dehomogenize_aeval (G : MvPolynomial (Fin 2) F) (a : K) :
    Polynomial.aeval a (rigid_pair.specialized_aeval G) = aeval ![a, 1] G := by
  have : (Polynomial.aeval a).comp (aeval ![Polynomial.X, 1] : MvPolynomial (Fin 2) F →ₐ[F] _) =
      aeval ![a, 1] := by
    ext e; fin_cases e <;> simp
  exact DFunLike.congr_fun this G

theorem dehomogenize_derivative (G : MvPolynomial (Fin 2) F) :
    Polynomial.derivative (rigid_pair.specialized_aeval G) = rigid_pair.specialized_aeval (pderiv 0 G) := by
  simp only [rigid_pair.specialized_aeval]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    fin_cases j
    · simp [hp, pderiv_X]; ring
    · simp [hp, pderiv_X]

theorem dehomogenize_expansion (G : MvPolynomial (Fin 2) F) :
    rigid_pair.specialized_aeval G =
      ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0) := by
  conv_lhs => rw [G.as_sum]
  simp only [rigid_pair.specialized_aeval, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [Polynomial.C_eq_algebraMap]

theorem natDegree_le_degree_of_homogeneous_homogeneous_polynomial_identities {n : ℕ} {G : MvPolynomial (Fin 2) F} (hG : G.IsHomogeneous n) :
    (rigid_pair.specialized_aeval G).natDegree ≤ n := by
  rw [dehomogenize_expansion]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have := hG (mem_support_iff.mp hm)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem coeff_n_eq_eval_homogeneous {n : ℕ} {G : MvPolynomial (Fin 2) F}
    (hG : G.IsHomogeneous n) : (rigid_pair.specialized_aeval G).coeff n = eval ![1, 0] G := by
  rw [dehomogenize_expansion, Polynomial.finsetSum_coeff, eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  have := hG (mem_support_iff.mp hm)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this
  rw [Polynomial.coeff_C_mul_X_pow, Fin.prod_univ_two]
  by_cases h : m 1 = 0
  · have h0 : n = m 0 := by omega
    simp [h, h0]
  · have h0 : n ≠ m 0 := by omega
    simp [h, h0]

end filtration_data_structure_submodule_filtration_floor_decomposition

end height_bound_framework

open height_bound_framework

namespace rigid_pair

variable {F : Type} [Field F] {d : ℕ} (f : rigid_pair F d)

theorem iterate_one_eq_form : f.iterated_polynomial_substitution_resultant_iteration 1 = f.form := by
  funext e; simp [iterated_polynomial_substitution_resultant_iteration]

theorem iterate_add_composition (a b : ℕ) (e : Fin 2) :
    f.iterated_polynomial_substitution_resultant_iteration (a + b) e = bind₁ (f.iterated_polynomial_substitution_resultant_iteration b) (f.iterated_polynomial_substitution_resultant_iteration a e) := by
  induction a generalizing e with
  | zero => simp [iterated_polynomial_substitution_resultant_iteration]
  | succ a ih =>
    rw [Nat.succ_add]
    change bind₁ (f.iterated_polynomial_substitution_resultant_iteration (a + b)) (f.form e) =
      bind₁ (f.iterated_polynomial_substitution_resultant_iteration b) (bind₁ (f.iterated_polynomial_substitution_resultant_iteration a) (f.form e))
    rw [bind₁_bind₁, show f.iterated_polynomial_substitution_resultant_iteration (a + b) = _ from funext ih]

theorem iterate_scaled_add_decomposition (β : F) (a b : ℕ) :
    f.difference_polynomial_resultant_iteration β (a + b) = bind₁ (f.iterated_polynomial_substitution_resultant_iteration b) (f.difference_polynomial_resultant_iteration β a) := by
  simp [difference_polynomial_resultant_iteration, iterate_add_composition]

theorem iterate_scaled_is_homogeneous (β : F) (i : ℕ) :
    (f.difference_polynomial_resultant_iteration β i).IsHomogeneous (d ^ i) :=
  (iterate_homogeneous_degree_valuation_height_bounds_5 f i 0).sub ((iterate_homogeneous_degree_valuation_height_bounds_5 f i 1).C_mul β)

end rigid_pair

end valuation_height_bounds_4
