module
public import Proofs.valuation_ratio_adjoin
public import Proofs.unit_valuation_evaluation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem pair_covering_condition {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m k f)
    {t : ℕ} (u : Fin t → P.K) (hcov : ∀ p a l i, ∃ j, u j = 𝒞.u p a l i)
    (eventually_near_zero : ∀ i b, (∃ j, u j = P.x i / P.x b) ∧ ∃ j, u j = 1 + P.x i / P.x b) :
    valuation_subring_divisibility_condition P m k u f := by
  classical
  intro O b hQ hb
  obtain ⟨p, hpb, hps⟩ := exists_unit_valuation_coefficient 𝒞 O b hQ hb
  subst hpb
  set b := 𝒞.adjoin_subalgebra p
  let valuation_eq_one_exists : Prop := ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  let Q : (Fin P.n → Fin t) → Prop := fun I =>
    P.determinant_ratio (u ∘ I) ≠ 0 ∧ (valuation_eq_one_exists → ∀ l, O.valuation (u (I l)) = 1)
  obtain ⟨S, e, nonempty_set, h_span_eq_germ_submodule⟩ := valuation_one_elements_exist P O b hb
  choose j₁ hj₁ using fun i => (eventually_near_zero i b).1
  choose j₂ hj₂ using fun i => (eventually_near_zero i b).2
  set I₀ : Fin P.n → Fin t := fun l => if e l then j₂ (S l) else j₁ (S l)
  have hI₀ : u ∘ I₀ = fun l => if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b := by
    funext l
    simp only [Function.comp_apply, I₀]
    split_ifs
    · exact hj₂ _
    · exact hj₁ _
  have prod_monic : Q I₀ := by
    refine ⟨hI₀ ▸ nonempty_set, fun _ l => ?_⟩
    have := congrFun hI₀ l
    simp only [Function.comp_apply] at this
    rw [this]
    exact h_span_eq_germ_submodule l
  obtain ⟨I, hIQ, h_max_valuation⟩ := Finset.exists_max_image (Finset.univ.filter Q)
    (fun I => O.valuation (P.determinant_ratio (u ∘ I))) ⟨I₀, by simp [prod_monic]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIQ h_max_valuation
  set J := P.determinant_ratio (u ∘ I)
  have j_squared_eq_neg_one : J ≠ 0 := hIQ.1
  have hs0 : height_bound_specialization.eval_ratio_polynomial P b (𝒞.s p) ≠ 0 := by
    intro h
    rw [h, map_zero] at hps
    exact zero_ne_one hps
  refine ⟨I, j_squared_eq_neg_one, fun i => ?_, hIQ.2⟩
  have h_ratio_in_oval : ∀ a l, P.determinant_ratio (𝒞.u p a l) / J ∈ O := by
    intro a l
    by_cases hL : P.determinant_ratio (𝒞.u p a l) = 0
    · rw [hL, zero_div]
      exact O.zero_mem
    choose I' hI' using hcov p a l
    have hcomp : u ∘ I' = 𝒞.u p a l := funext hI'
    have hQ' : Q I' := by
      refine ⟨hcomp ▸ hL, fun ⟨j, hj⟩ l' => ?_⟩
      rw [hI']
      exact valuation_of_u_eq_one 𝒞 O p hb hps j hj a l l'
    have hle := h_max_valuation I' hQ'
    rw [hcomp] at hle
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hle zero_le
  have exp_nilpotent_intertiner := 𝒞.expand p i
  have hf : f i / P.x b ^ k =
      (height_bound_specialization.eval_ratio_polynomial P b (𝒞.s p))⁻¹ *
        ∑ a, height_bound_specialization.eval_ratio_polynomial P b (𝒞.c p i a) * ∏ l, P.determinant_ratio (𝒞.u p a l) := by
    rw [← exp_nilpotent_intertiner, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have v_le_bound_expr : f i / (P.x b ^ k * J ^ m) = (height_bound_specialization.eval_ratio_polynomial P b (𝒞.s p))⁻¹ *
      ∑ a, height_bound_specialization.eval_ratio_polynomial P b (𝒞.c p i a) * ∏ l, (P.determinant_ratio (𝒞.u p a l) / J) := by
    rw [← div_div, hf, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_div_assoc]
  rw [v_le_bound_expr]
  refine mul_mem ?_
    (sum_mem fun a _ => mul_mem (eval_in_valuation_ring P O b hb _) (prod_mem fun l _ => h_ratio_in_oval a l))
  rw [← O.valuation_le_one_iff, map_inv₀, hps, inv_one]

end bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
