import Proofs.lifted_polynomial_construction
import Proofs.tale_point_data

noncomputable section
namespace bounded_height_framework_2.field_jacobian_criterion_main
open MvPolynomial NumberField bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.One bounded_height_framework_2.One.tower_exponential_bounds bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)

private theorem subst_total_degree_le {γ ι F : Type} [Field F] (c : γ → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  rcases i with i | i <;> simp

theorem theorem_chain_four_conclusion : tower_exponential_bounds := by
  intro lift_scale_factor f_is_additive gate F _ _ K k L Q s r 𝓛 c x V A J hk algebra_map_mem_2 hs hr hK hs' size h_extra_37 left_kernel_of_one_minus_eps hsum cl_plus_aj_bound
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  have le : step_three (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ threshold_parameter K k L :=
    (lift_iterate_monotone f_is_additive l _ _ (le_trans (by omega) (sup_weight_upper_bound L K l))).trans
      (f_h_monotone (le_trans (Nat.le_add_right _ 2) (hl ▸ g_prime_lower_bound K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40) (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (subst_total_degree_le _ _).trans (size.2.2 i).1) (hl ▸ linear_bound_double_exp K k L algebra_map_mem_2) hl.ge le_rfl
    size h_extra_37
  generalize step_three (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ threshold_parameter K k L = κ at le left_kernel_of_one_minus_eps ⊢
  have mvpoly_eq_sum_monomials_from_support : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, hermite_reduction_conditions x A (Fin.elim0 : Matrix (Fin 0) _ F) q := fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => h_extra_37.rational_independence_exponentiation i j, Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := mvpoly_eq_sum_monomials_from_support i
      simp [Matrix.vecMul, dotProduct, h_extra_37.rational_independence_exponentiation]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [number_field_data.log_house, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ conductor_sum c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      have h₁ := (lift_scale_factor F).2 E
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Q.cast_nonneg (α := ℝ)]) le) (by linarith [h₁.2.2 κ le])
        (by linarith [h₁.1]) (by positivity)) left_kernel_of_one_minus_eps) hsum cl_plus_aj_bound
  refine ⟨rename 𝓛.e H, fun h => H0 (rename_injective _ 𝓛.e.injective (by rwa [map_zero])),
    (totalDegree_rename_le _ _).trans (deg.trans le), fun α => ?_, by rwa [eval_rename]⟩
  obtain ⟨α, rfl⟩ := Finsupp.mapDomain_surjective mvpoly_eq_sum_monomials_from_support α
  rw [coeff_rename_mapDomain _ 𝓛.e.injective]
  exact coeffs α

end bounded_height_framework_2.field_jacobian_criterion_main
