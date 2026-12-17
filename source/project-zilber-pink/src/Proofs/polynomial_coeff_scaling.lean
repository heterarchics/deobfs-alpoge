import Proofs.derivation_flatness
import Proofs.scalar_mul_congruence

set_option autoImplicit false
set_option linter.all false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.Q
open Polynomial almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open almost_complex_lattice_automorphic.L (field_property_instance)

theorem polynomial_coeff_scaling {ι : Type} (S : Finset ι) (a : ι → ℂ) (J : ℂ) (e : ℕ) :
    (∏ f ∈ S, (X - C (J * a f))).coeff e = J ^ (S.card - e) * (∏ f ∈ S, (X - C (a f))).coeff e := by
  classical
  have : ∏ f ∈ S, (X - C (J * a f)) = (∏ f ∈ S, (X - C (a f))).scaleRoots J := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i s h ih =>
      rw [Finset.prod_insert h, Finset.prod_insert h, mul_scaleRoots_of_noZeroDivisors, ← ih, sub_eq_add_neg X (C (a i)), ← C_neg,
        X_add_C_scaleRoots, neg_mul, C_neg, mul_comm J, sub_eq_add_neg]
  rw [this, coeff_scaleRoots, natDegree_finset_prod_X_sub_C_eq_card, mul_comm]

theorem condition_implies_monic_polynomial_separation (cn : image_density_property) : monic_polynomial_separation := by
  intro D M k j κ θ S w h
  classical
  choose! F f1 f2 l_fixes_vector_c using h
  have v : ∀ f ∈ S, ∀ x : D.X, F f x = f x := fun f m x => (congrFun (f2 f m) x).symm
  have product_height : ∀ e, (fun y => (∏ f ∈ S, (X - C (F f y))).coeff e) ∈ D.tempered_analytic_functions := fun e => by
    refine membership_preserved_on_X ((∏ f : S, (X - C (⟨F f, f1 f f.2⟩ : symplectic_family_condition D))).coeff e).2 fun y _ => ?_
    refine Eq.trans ?_ (coeff_map ((Pi.evalRingHom (fun _ => ℂ) y).comp (symplectic_family_condition D).val.toRingHom) e)
    rw [Polynomial.map_prod, ← Finset.prod_coe_sort S]
    exact congrArg (Polynomial.coeff · e) (Finset.prod_congr rfl fun f _ => by rw [Polynomial.map_sub, map_X, map_C]; rfl)
  choose P p1 p2 using fun e => (w.2 (j * (S.card - e)) _).1 ⟨product_height e, fun γ g y m => by
    have property_N := (((field_property_instance D M).1 γ).1 g).1
    have inj : Set.InjOn (fun f => D.X.restrict (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j) (F f))) S := fun f a f' a' e => funext fun x => by
      obtain ⟨z, integer_matrix_one, total_scale⟩ := property_N.2.ge x.2
      rw [← v f a, ← v f' a', ← total_scale]
      exact (div_left_inj' (pow_ne_zero _ (vector_x cn property_N integer_matrix_one).1)).1 (congrFun e ⟨z, integer_matrix_one⟩)
    beta_reduce
    rw [← mul_assoc, pow_mul, ← polynomial_coeff_scaling]
    refine congrArg (Polynomial.coeff · e) (Finset.prod_nbij _ (fun f a => l_fixes_vector_c f a γ g) inj
      (Finset.surjOn_of_injOn_of_card_le _ (fun f a => l_fixes_vector_c f a γ g) inj le_rfl) fun f a => ?_)
    rw [v _ (l_fixes_vector_c f a γ g) ⟨y, m⟩]
    exact congrArg (fun s => X - C s) (mul_div_cancel₀ _ (pow_ne_zero _ (vector_x cn property_N m).1)).symm⟩
  obtain ⟨p, c1⟩ : ∃ p : Polynomial (MvPolynomial κ ℂ), ∀ e,
      p.coeff e = if e < S.card then P e else if e = S.card then 1 else 0 :=
    ⟨X ^ S.card + ∑ e ∈ Finset.range S.card, monomial e (P e), fun e => by
      simp only [coeff_add, coeff_X_pow, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs <;> first | omega | simp⟩
  have c2 : p.coeff S.card = 1 := by rw [c1, if_neg (lt_irrefl _), if_pos rfl]
  have d : p.natDegree = S.card := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun e l => by
    rw [c1, if_neg l.not_gt, if_neg l.ne']) (c2.trans_ne one_ne_zero)
  refine ⟨p, monic_of_natDegree_le_of_coeff_eq_one _ d.le c2, d, fun e => ?_, fun x Y => ?_⟩
  · rw [c1, d]
    split_ifs with a b
    exacts [p1 e, by rw [b, Nat.sub_self]; exact MvPolynomial.isHomogeneous_one _ _, MvPolynomial.isHomogeneous_zero _ _ _]
  · have dg := natDegree_finset_prod_X_sub_C_eq_card S fun f => F f x
    rw [← eval_map, show p.map (MvPolynomial.eval (θ x)) = ∏ f ∈ S, (X - C (F f x)) from Polynomial.ext fun e => by
      rw [coeff_map, c1]
      split_ifs with a b
      · exact (p2 e x x.2).symm
      · rw [b, ← dg, map_one]; exact (monic_prod_X_sub_C _ _).symm
      · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)], eval_prod]
    exact Finset.prod_congr rfl fun f a => by rw [eval_sub, eval_X, eval_C, v f a]

end almost_complex_lattice_automorphic.transcendence_flatness_framework.Q
