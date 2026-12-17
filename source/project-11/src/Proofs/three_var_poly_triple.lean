import Proofs.empty_module_10
import Proofs.witt_vector_valuation_rename
import Proofs.witt_filtration_frobenius
import Proofs.witt_vector_evaluation_3

open MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
open bounded_height_framework

private def multivariate_polynomial_triple (r : ℕ) (v : Fin 3) (e : Fin r) : Fin 3 → MvPolynomial (variable_type_a r) ℤ :=
  ![X (.inl (if v = 1 then 0 else 1)), X (.inr (.inr (v, e))),
    X (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)]

private theorem total_degree_bound_r2_plus_1 (r : ℕ) (v : Fin 3) (e : Fin r) (l : Fin 3) :
    (multivariate_polynomial_triple r v e l).totalDegree ≤ r ^ 2 + 1 := by
  have hX : ∀ x : variable_type_a r, (X x : MvPolynomial (variable_type_a r) ℤ).totalDegree ≤ r ^ 2 + 1
      := fun x => by
    rw [totalDegree_X]; omega
  have h2 : ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ r ^ 2 := by
    calc ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ ∑ f_inverse : Fin r, r := Finset.sum_le_sum fun e' _ => e'.2
      _ = r ^ 2 := by simp [sq]
  fin_cases l
  · exact hX _
  · exact hX _
  · show (X _ * ∏ e' ∈ Finset.univ.erase e, _).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h1 : (∏ e' ∈ Finset.univ.erase e,
        (X (.inr (.inr (v, e'))) : MvPolynomial (variable_type_a r) ℤ) ^ ((e' : ℕ) + 1)).totalDegree ≤
          ∑ e' : Fin r, ((e' : ℕ) + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => (totalDegree_X_pow _ _).le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega

theorem three_variable_algebra_map_exists : three_variable_algebra_map_existence := by
  intro p _ K _ r m v e
  set U := teichm_ller_lift p (fun _ : variable_type_a r => m + 1) K
  set z : witt_vector_family p (Fin 3) (computable_with_exp_bound K fun _ : variable_type_a r => m + 1) := fun l => aeval U
      (multivariate_polynomial_triple r v e l) with hz
  refine ⟨ev K _ z, ?_, ?_, ?_⟩
  · rw [ev_witt_X_is_coeff]
    simp [hz, multivariate_polynomial_triple, U, teichm_ller_lift, canonical_index_one_zero]
  · intro γ Q _ hQ
    have hzI : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : variable_type_a r => m + 1) K (m + 1) Finset.univ)
        ((r ^ 2 + 1 : ℕ) : ℤ) m (z l) := by
      intro l
      have hu : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : variable_type_a r => m + 1) K
          (m + 1) Finset.univ) 1 m (U i) :=
        fun i => (graded_ideal_coefficient_property Finset.univ i m).approx_eq_gamma (by simp)
      have h := frobenius_twist_weight_rename.filtration_aeval_bound witt_filtration_valuation_bound.elementary_sym_monotone zero_le_one hu
          (total_degree_bound_r2_plus_1 r v e l)
      simpa using h
    have := witt_filtration_valuation_bound.eval_maps_valuation_set (fun _ => le_rfl) hzI hQ
    push_cast at this
    exact this
  · intro P
    refine DFunLike.congr_fun (ev_witt_truncation_invariant fun i => ?_) P
    have is_unit_preserved_under_ring_map : ∀ l : Fin 3, WittVector.truncate (m + 1)
        (WittVector.map (ev K (const_fin_fun 3 (m + 1)) z : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* _)
            (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K l)) =
          WittVector.truncate (m + 1) (z l) := fun l => truncate_map_ev_teichmuller (K := K)
              (dep := const_fin_fun 3 (m + 1)) z l
    have hR : aeval U ((X (.inr (.inl v)) : MvPolynomial (variable_type_a r) ℤ) *
        ∏ e' : Fin r, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) =
        z 1 ^ ((e : ℕ) + 1) * z 2 := by
      rw [show z 1 = aeval U (X (.inr (.inr (v, e)))) from rfl,
        show z 2 = aeval U ((X (.inr (.inl v)) : MvPolynomial (variable_type_a r) ℤ) *
          ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) from rfl,
        ← map_pow, ← map_mul, ← Finset.mul_prod_erase Finset.univ
          (fun e' : Fin r => (X (.inr (.inr (v, e'))) : MvPolynomial (variable_type_a r) ℤ) ^
              ((e' : ℕ) + 1))
          (Finset.mem_univ e)]
      congr 1
      ring
    have hrel : WittVector.truncate (m + 1) (eval_map_fin7_relations p K r m v) =
        WittVector.truncate (m + 1) (aeval U (submodule_x r v)) -
          WittVector.truncate (m + 1) (z 1) ^ ((e : ℕ) + 1) * WittVector.truncate
              (m + 1) (z 2) := by
      rw [← map_pow, ← map_mul, ← map_sub, ← hR, ← map_sub]
      rfl
    have h0 : z 0 = U (.inl (if v = 1 then 0 else 1)) := by
      simp [hz, multivariate_polynomial_triple]
    show WittVector.truncate (m + 1) (U (.inl i)) = WittVector.truncate (m + 1) _
    simp only [Pi.add_apply, witt_vector_family.map, sig_pair_from_fin3]
    fin_cases v <;> fin_cases i <;> simp [entropy_decomposition_determinant.module_map_teichmuller.sig] <;> simp only
        [is_unit_preserved_under_ring_map, h0] <;> simp_all [submodule_x]

end multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
