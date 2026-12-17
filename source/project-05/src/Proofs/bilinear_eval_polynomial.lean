module
public import Proofs.quadratic_height_bound

@[expose] public section

namespace valuation_height_bounds_4.valuation_log_height_conjectures

open Module Polynomial

private noncomputable def bilinear_evaluation_map {K : Type} [Field K] {M : ℕ} (n : ℕ)
    (weighted_finsupp_set : Fin M → K × K) :
    (degreeLT K (n + 1) × degreeLT K (n + 1)) →ₗ[K] Fin M → K :=
  LinearMap.pi fun i ↦
    (weighted_finsupp_set i).1 • (leval (weighted_finsupp_set i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.fst K _ _) +
      leval (weighted_finsupp_set i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.snd K _ _

private lemma bilinear_evaluation_map_apply {K : Type} [Field K] {M : ℕ} (n : ℕ) (weighted_finsupp_set : Fin M → K × K)
    (AB : degreeLT K (n + 1) × degreeLT K (n + 1)) (i : Fin M) :
    bilinear_evaluation_map n weighted_finsupp_set AB i = bilinear_eval_form AB.1 AB.2 (weighted_finsupp_set i).1 (weighted_finsupp_set i).2 := by
  simp [bilinear_evaluation_map, bilinear_eval_form, leval]

private lemma degreeLT_natDegree_le_valuation_log_height_conjectures {K : Type} [Field K] {n : ℕ} {A : K[X]}
    (hA : A ∈ degreeLT K (n + 1)) : A.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at hA
  exact natDegree_le_of_degree_le hA

theorem existence_of_nontrivial_polynomial_solution_valuation_log_height_conjectures_2 : existence_of_nontrivial_polynomial_solution_valuation_log_height_conjectures_3 := by
  intro K _ M n weighted_finsupp_set hM
  have hdim : finrank K (Fin M → K) <
      finrank K (degreeLT K (n + 1) × degreeLT K (n + 1)) := by
    rw [finrank_fin_fun, finrank_eq_card_basis (degreeLT.basisProd K (n + 1) (n + 1)),
      Fintype.card_fin]
    lia
  obtain ⟨⟨A, B⟩, existence_of_differentiable_determinant_function, kernel_nonzero⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((bilinear_evaluation_map n weighted_finsupp_set).ker_ne_bot_of_finrank_lt hdim)
  refine ⟨A, B, ?_, degreeLT_natDegree_le_valuation_log_height_conjectures A.2,
    degreeLT_natDegree_le_valuation_log_height_conjectures B.2, fun i ↦ ?_⟩
  · by_contra! h
    exact kernel_nonzero (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · rw [← bilinear_evaluation_map_apply n weighted_finsupp_set (A, B) i, LinearMap.mem_ker.1 existence_of_differentiable_determinant_function, Pi.zero_apply]

end valuation_height_bounds_4.valuation_log_height_conjectures
