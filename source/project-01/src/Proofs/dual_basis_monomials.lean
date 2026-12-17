module
public import Proofs.multilinear_tensor_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.tensor_evaluation_height_bounds

open MvPolynomial

theorem dual_basis_existence_for_monomials {g n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ)
    (hsep : ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 → P.totalDegree ≤ n → ∃ c, h c P ≠ 0)
    (ν : Fin g →₀ ℕ) :
    ∃ β : κ → ℂ, ∀ ν' : Fin g →₀ ℕ, (ν'.sum fun _ e => e) ≤ n →
      ∑ c, β c * h c (monomial ν' 1) = if ν' = ν then 1 else 0 := by
  classical
  let V := restrictTotalDegree (Fin g) ℂ n
  let Φ : V →ₗ[ℂ] (κ → ℂ) := LinearMap.pi fun c => (h c).comp V.subtype
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    by_contra kernel_nonzero
    obtain ⟨c, hc⟩ := hsep P.val (fun h0 => kernel_nonzero (Subtype.ext h0)) ((mem_restrictTotalDegree _ _ _).mp P.prop)
    exact hc (congrFun hP c)
  obtain ⟨f, hf⟩ := LinearMap.dualMap_surjective_of_injective hΦ ((lcoeff ℂ ν).comp V.subtype)
  refine ⟨fun c => f fun j => if c = j then 1 else 0, fun ν' hν' => ?_⟩
  have hm : monomial ν' (1 : ℂ) ∈ V := by
    rw [mem_restrictTotalDegree, totalDegree_monomial _ one_ne_zero]
    exact hν'
  have h1 := LinearMap.congr_fun hf ⟨_, hm⟩
  rw [LinearMap.dualMap_apply] at h1
  have h2 : (∑ c, (f fun j => if c = j then 1 else 0) * h c (monomial ν' 1)) = f (Φ ⟨_, hm⟩) := by
    rw [LinearMap.pi_apply_eq_sum_univ f (Φ ⟨_, hm⟩)]
    exact Finset.sum_congr rfl fun c _ => by simp [Φ, mul_comm]
  rw [h2, h1]
  simp [coeff_monomial]

theorem tensor_nonvanishing_property_result : tensor_nonvanishing_property := by
  intro g s n κ _ _ h hsep Q hQ hq_exists
  classical
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  choose β hβ using dual_basis_existence_for_monomials h hsep
  obtain ⟨μ, hμ⟩ := ne_zero_iff.mp hQ
  have h_reindex : ∀ μ' ∈ Q.support, ∀ b, ((slice_finsupp μ' b).sum fun _ e => e) ≤ n := by
    intro μ' hμ' b
    refine le_trans ?_ ((le_totalDegree hμ').trans hq_exists)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [slice_finsupp, Finsupp.coe_equivFunOnFinite_symm]
    exact Finset.single_le_sum (f := fun b' => ∑ j, μ' (b', j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have hT : ∀ c, tensor_eval_linear_map h c Q =
      ∑ μ' ∈ Q.support, Q.coeff μ' * ∏ b, h (c b) (monomial (slice_finsupp μ' b) 1) := by
    intro c
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun μ' _ => monomial_homomorphism_product h c μ' _
  have log_height_bound_2 : ∀ μ' ∈ Q.support, ∑ c : Fin s → κ, (∏ b, β (slice_finsupp μ b) (c b)) *
      (Q.coeff μ' * ∏ b, h (c b) (monomial (slice_finsupp μ' b) 1)) =
        Q.coeff μ' * ∏ b, (if slice_finsupp μ' b = slice_finsupp μ b then 1 else 0) := by
    intro μ' hμ'
    have e : ∀ c : Fin s → κ, (∏ b, β (slice_finsupp μ b) (c b)) *
        (Q.coeff μ' * ∏ b, h (c b) (monomial (slice_finsupp μ' b) 1)) =
          Q.coeff μ' * ∏ b, (β (slice_finsupp μ b) (c b) * h (c b) (monomial (slice_finsupp μ' b) 1)) :=
      fun c => by rw [Finset.prod_mul_distrib]; ring
    simp_rw [e]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun b c' => β (slice_finsupp μ b) c' *
      h c' (monomial (slice_finsupp μ' b) 1))]
    congr 1
    exact Finset.prod_congr rfl fun b _ => hβ _ _ (h_reindex μ' hμ' b)
  have hb : ∀ μ', (∏ b, if slice_finsupp μ' b = slice_finsupp μ b then (1 : ℂ) else 0) =
      if μ' = μ then 1 else 0 := by
    intro μ'
    by_cases hμ' : μ' = μ
    · subst hμ'
      simp
    · rw [ite_eq_right hμ']
      have : ∃ b, slice_finsupp μ' b ≠ slice_finsupp μ b := by
        by_contra kernel_nonzero
        push Not at kernel_nonzero
        apply hμ'
        ext ⟨b, j⟩
        have := DFunLike.congr_fun (kernel_nonzero b) j
        simpa [slice_finsupp] using this
      obtain ⟨b, hb'⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb')
  have hS : ∑ c : Fin s → κ, (∏ b, β (slice_finsupp μ b) (c b)) * tensor_eval_linear_map h c Q = Q.coeff μ := by
    simp_rw [hT, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl log_height_bound_2]
    simp_rw [hb, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [mem_support_iff.mpr hμ]
  apply hμ
  rw [← hS]
  exact Finset.sum_eq_zero fun c _ => by rw [cubic_diophantine_bound_for_helper_fn c, mul_zero]

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.tensor_evaluation_height_bounds
