import Proofs.diophantine_axiom_framework
import Proofs.determinant_polynomial_coefficients

set_option autoImplicit false
open MvPolynomial
namespace ideal_saturation_main_theorems
open galois_sum_bound_prop in
theorem alternating_map_axioms_holds : alternating_map_axioms := by
  intro s N d A _ G h
  have t : ∀ β, logHeight_sum_bound d (matrix_determinant_polynomial_ideal_saturation_main_theorems G) β = _ := fun β => prod_type_decidable G β.1
  refine ⟨fun γ m => ?_, alternant_sum G, fun β => ?_, fun γ r => ?_, fun α => ⟨unit_is_type_fn α, (card_ge_three_bound G _).trans (congrArg Matrix.det (Matrix.ext fun j l => ?_))⟩, linear_map_preserves_reduction G, fun _ _ => map_subst_x G, ac G,
    fun _ _ _ D => commutator_N_d G D⟩
  · have e := degree_2 G h (((card_ge_three_bound G γ).symm.trans_ne (mem_support_iff.1 m)))
    refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩, e⟩
    rw [Fintype.sum_prod_type]
    simp [e]
  · rw [t]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [show (matrix_determinant_polynomial_ideal_saturation_main_theorems G).coeff γ = _ from card_ge_three_bound G γ]
    by_cases z : (lift_mv_poly G γ).det = 0
    · rw [z, zero_smul]
      exact zero_mem _
    · rw [adjoin_element_reduction_mod_p]
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨unit_is_type_fn fun i => γ.curry (l.succAbove i),
        Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩⟩, t _⟩)
      have e : ∀ i, ∑ x, (unit_is_type_fn fun i => γ.curry (l.succAbove i)) (i, x) = d := fun i =>
        (Finset.sum_congr rfl fun x _ => DFunLike.congr_fun (pair_finsupp_curry_left (fun i => γ.curry (l.succAbove i)) i) x).trans (degree_2 G h z _)
      rw [Fintype.sum_prod_type]
      simp [e]
  · rw [lift_mv_poly, Matrix.of_apply, pair_finsupp_curry_left, Matrix.of_apply]
end ideal_saturation_main_theorems
