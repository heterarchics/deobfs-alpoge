import Proofs.divisor_valuation_additivity

namespace bounded_height_framework.algebraic_independence_bounding
open reduced_basis_valuation IntermediateField transcendence_and_valuation

theorem main_result_transcendence_degree_bound : theorem_with_aux_conclusion_2 := by
  intro L hP k K _ _ _ _ z G n htop hG total_coeff_degree h0
  have hPl := hP k K
  have hz : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
  have hr : Set.range z = {z 0, z 1} := by
    ext a; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  have h_adjoin_eq_top_3 : adjoin k ({z 0, z 1} : Set K) = ⊤ := hr ▸ htop
  have h_adjoin_top_4 : adjoin k ({z 1, z 0} : Set K) = ⊤ := by rw [Set.pair_comm]; exact h_adjoin_eq_top_3
  have height_zero_one_bound : MvPolynomial.aeval ![z 0, z 1] G = 0 := by rw [← hz]; exact h0
  let G' := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G
  have eval_sum_result_2 : MvPolynomial.aeval ![z 1, z 0] G' = 0 := by
    rw [MvPolynomial.aeval_rename]
    have e : (![z 1, z 0] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = z := by
      funext i; fin_cases i <;> simp
    rw [e]; exact h0
  have hG' : G' ≠ 0 := fun h => hG (MvPolynomial.rename_injective _ (Equiv.injective _)
    (by rw [show MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G = G' from rfl, h, map_zero]))
  have h_deriv_degree_le : G'.totalDegree ≤ n := (MvPolynomial.totalDegree_rename_le _ _).trans total_coeff_degree
  have pb : ∀ x y : K, adjoin k ({x, y} : Set K) = ⊤ → ∀ H : MvPolynomial (Fin 2) k, H ≠ 0 →
      H.totalDegree ≤ n → MvPolynomial.aeval ![x, y] H = 0 → element_degree_as_nat k x ≤ n := by
    intro x y hxy H hH hd h
    by_cases hc : ∀ c : k, x ≠ algebraMap k K c
    · rw [(hPl.rank x hc).1]; exact rank_quotient_eq_zero L hc hxy H hH n hd h
    · push_neg at hc
      obtain ⟨c, rfl⟩ := hc
      rw [hPl.const]; exact Nat.zero_le _
  have hex : ∃ j, ∀ c : k, z j ≠ algebraMap k K c := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨x0, hx0, _⟩ := (inferInstance : alg_closed_char_zero_with_transcendental_ext k K).finite_type_integral_finitely_generated
    have hle : adjoin k (Set.range z) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := hcon j
      rw [hc]; exact IntermediateField.algebraMap_mem _ c
    rw [htop] at hle
    have : x0 ∈ (⊥ : IntermediateField k K) :=
      hle (show x0 ∈ (⊤ : IntermediateField k K) from IntermediateField.mem_top)
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp this
    exact hx0 (hc ▸ isAlgebraic_algebraMap c)
  refine ⟨fun j => ?_, ?_, hex⟩
  · fin_cases j
    · exact pb _ _ h_adjoin_eq_top_3 G hG total_coeff_degree height_zero_one_bound
    · exact pb _ _ h_adjoin_top_4 G' hG' h_deriv_degree_le eval_sum_result_2
  · obtain ⟨j, hj⟩ := hex
    fin_cases j
    · exact transcendence_degree_le L hP hj h_adjoin_eq_top_3 n (rank_quotient_eq_zero L hj h_adjoin_eq_top_3 G hG n total_coeff_degree height_zero_one_bound)
        (pb _ _ h_adjoin_top_4 G' hG' h_deriv_degree_le eval_sum_result_2)
    · exact transcendence_degree_le L hP hj h_adjoin_top_4 n (rank_quotient_eq_zero L hj h_adjoin_top_4 G' hG' n h_deriv_degree_le eval_sum_result_2)
        (pb _ _ h_adjoin_eq_top_3 G hG total_coeff_degree height_zero_one_bound)

end bounded_height_framework.algebraic_independence_bounding
