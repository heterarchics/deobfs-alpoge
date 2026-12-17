import Proofs.scaled_factorization_equivariance
import Proofs.bounded_function_subalgebra
import Proofs.homogeneous_bilinear_decomposition

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.pair_factorization_definitions.conjugation_graded_scaling
open almost_complex_lattice_automorphic MvPolynomial
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)

theorem scaled_matrix {σ : Type} [Fintype σ] (b : σ → ℂ) {P Q : MvPolynomial σ ℂ} (h : ∀ x, eval x Q = eval (fun i => b i * x i) P) (ν : σ →₀ ℕ) :
    Q.coeff ν = (∏ i, b i ^ ν i) * P.coeff ν := by
  classical
  have e : Q = ∑ d ∈ P.support, monomial d ((∏ i, b i ^ d i) * P.coeff d) := MvPolynomial.funext fun x => by
    rw [h, eval_eq', map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with m
  · rfl
  · rw [notMem_support_iff.1 m, mul_zero]

section
variable {μ R : Type} [Fintype μ] [CommRing R] {N : ℕ}
def pp (v : Fin N → μ → R) : MvPolynomial (Option μ) R := ∏ q, (X none - ∑ a, C (v q a) * X (some a))
theorem product_polynomial_eval (v : Fin N → μ → R) (g : R →+* ℂ) (x : Option μ → ℂ) :
    eval₂ g x (pp v) = ∏ q, (x none - ∑ a, g (v q a) * x (some a)) := by
  simp only [pp, ← coe_eval₂Hom, map_prod, map_sub, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C]
theorem product_polynomial_degree_bound_automorphic_function_span_and_polynomial_products (v : Fin N → μ → R) {ν : Option μ →₀ ℕ} (h : ν ∈ (pp v).support) : ∑ o, ν o ≤ N := by
  have e : (pp v).IsHomogeneous (∑ _q : Fin N, 1) := IsHomogeneous.prod _ _ _ fun q _ =>
    (isHomogeneous_X R none).sub (IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_C_mul_X _ _)
  have := (le_totalDegree h).trans e.totalDegree_le
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  simpa using this
theorem sign_form (s : ℂ) (ν : Option μ →₀ ℕ) : ∏ o : Option μ, (o.elim 1 fun _ => s) ^ ν o = s ^ ∑ a, ν (some a) := by
  rw [Fintype.prod_option, ← Finset.prod_pow_eq_pow_sum]
  simp
end

theorem sym : monic_polynomial_separation := fun D M k κ μ _ θ j N u wt sh => by
  let U : Fin N → μ → symplectic_family_condition D := fun q a => ⟨fun y => u y q a, sh.1 q a⟩
  let g : vec_2 D.n ℝ → symplectic_family_condition D →+* ℂ := fun y => (Pi.evalRingHom _ y).comp (symplectic_family_condition D).val.toRingHom
  have theta_specialization : ∀ ν : Option μ →₀ ℕ, D.symplectic_change_of_basis M (k * (j * ∑ a, ν (some a))) ((pp U).coeff ν).1 := fun ν => ⟨((pp U).coeff ν).2, fun γ hγ y hy => by
    obtain ⟨e, he⟩ := sh.2 γ hγ
    have := scaled_matrix (fun o : Option μ => o.elim 1 fun _ => D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ (k * j)) (P := map (g y) (pp U)) (Q := map (g (multiplicative_action_instance γ y)) (pp U))
      (fun x => by
        rw [eval_map, eval_map, product_polynomial_eval, product_polynomial_eval]
        refine Eq.trans ?_ (Equiv.prod_comp e _)
        refine Finset.prod_congr rfl fun q _ => congrArg₂ (· - ·) (one_mul _).symm (Finset.sum_congr rfl fun a _ => ?_)
        have := congrFun (he q y hy) a
        change u (multiplicative_action_instance γ y) q a * x (some a) = u y (e q) a * (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ (k * j) * x (some a))
        rw [this, Pi.smul_apply, smul_eq_mul]
        ring) ν
    rw [coeff_map, coeff_map, sign_form, ← pow_mul, mul_assoc k] at this
    exact this⟩
  choose P p1 p2 using fun ν => (wt.2 _ _).1 (theta_specialization ν)
  refine ⟨∑ ν ∈ (pp U).support, rename Sum.inl (P ν) * ∏ o, X (Sum.inr o) ^ ν o, totalDegree_finsetSum_le fun ν hν => ?_,
    fun y hy s _ t₀ t => ?_⟩
  · have l := product_polynomial_degree_bound_automorphic_function_span_and_polynomial_products U hν
    refine (((p1 ν).rename_isHomogeneous (f := Sum.inl)).mul
      (IsHomogeneous.prod Finset.univ _ (fun o => ν o) fun o _ => isHomogeneous_X_pow (Sum.inr o) (ν o))).totalDegree_le.trans ?_
    have l' : ∑ a, ν (some a) ≤ N := by rw [Fintype.sum_option] at l; omega
    rw [mul_add, mul_one, mul_comm N]
    exact add_le_add (Nat.mul_le_mul_left j l') l
  · have e := product_polynomial_eval U (g y) fun o => (o.elim 1 fun _ => s ^ j) * o.elim t₀ t
    rw [eval₂_eq'] at e
    refine Eq.trans ?_ (e.trans (Finset.prod_congr rfl fun q _ => congrArg₂ (· - ·) (one_mul _) (Finset.sum_congr rfl fun a _ => ?_)))
    · rw [ev, map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_mul, eval_rename, Sum.elim_comp_inl, solution_constraints.hom_preserves_smul (p1 ν), ← p2 ν y hy, map_prod]
      simp only [map_pow, eval_X, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib, sign_form, pow_mul]
      change _ = ((pp U).coeff ν).1 y * _
      ring
    · change u y q a * (s ^ j * t a) = t a * (s ^ j * u y q a)
      ring

end fast_growing_bounds_algebraic.pair_factorization_definitions.conjugation_graded_scaling
