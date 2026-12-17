module
public import Proofs.algebraic_height_squares

public section

namespace valuation_height_bounds_4.diophantine_square_bounded_propositions

open NumberField IsDedekindDomain Module Polynomial

private lemma finsum_subset_le_of_nonneg {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {S T : Set α} (hT : T.Finite) (hST : S ⊆ T) :
    ∑ᶠ a ∈ S, f a ≤ ∑ᶠ a ∈ T, f a := by
  rw [finsum_mem_eq_finite_toFinset_sum f (hT.subset hST), finsum_mem_eq_finite_toFinset_sum f hT]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.2 hST)
    fun a _ _ => hf a

private lemma finsum_union_finset_union_le {α ι : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {A : Set α} {B : ι → Set α} (s : Finset ι) (hA : A.Finite)
    (hB : ∀ i ∈ s, (B i).Finite) :
    ∑ᶠ a ∈ A ∪ ⋃ i ∈ s, B i, f a ≤
      ∑ᶠ a ∈ A, f a + ∑ i ∈ s, ∑ᶠ a ∈ B i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs : (A ∪ ⋃ i ∈ s, B i).Finite :=
      hA.union (s.finite_toSet.biUnion fun i hi => hB i (Finset.mem_insert_of_mem hi))
    have h_diag_eq_pow := hB j (Finset.mem_insert_self j s)
    have hU : A ∪ ⋃ i ∈ insert j s, B i = (A ∪ ⋃ i ∈ s, B i) ∪ B j := by
      rw [Finset.set_biUnion_insert, Set.union_left_comm, Set.union_comm (B j)]
    have hsum := finsum_mem_union_inter (f := f) hs h_diag_eq_pow
    have h_encard_union_bound : 0 ≤ ∑ᶠ a ∈ (A ∪ ⋃ i ∈ s, B i) ∩ B j, f a :=
      finsum_nonneg fun a => finsum_nonneg fun _ => hf a
    have := ih fun i hi => hB i (Finset.mem_insert_of_mem hi)
    rw [hU, Finset.sum_insert hj]
    linarith

variable {F : Type} [Field F] [NumberField F]

private lemma finite_small_valuations {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite := by
  refine (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹).subset fun v boolean_component_weight => ?_
  rw [HeightOneSpectrum.Support, Set.mem_ofPred_eq, Valuation.one_lt_val_iff _ (inv_ne_zero hy),
    inv_inv]
  exact boolean_component_weight

private lemma valuation_le_exp_neg2_finite {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≤ WithZero.exp (-2)}.Finite :=
  (finite_small_valuations hy).subset fun v boolean_component_weight =>
    lt_of_le_of_lt (b := WithZero.exp (-2)) boolean_component_weight (by simp)

private lemma valuation_bounded_by_one_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    v.valuation F (n : F) ≤ 1 := by
  simpa using HeightOneSpectrum.valuation_le_one (K := F) v (n : 𝓞 F)

private lemma root_not_equal_integer_if_eval_nonzero {g : ℤ[X]} {x : F} (hx : aeval x g = 0) {i : ℤ}
    (hi : g.eval i ≠ 0) : x - (i : F) ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  apply hi
  rw [← eq_intCast (algebraMap ℤ F), aeval_algebraMap_apply, coe_aeval_eq_eval,
    eq_intCast] at hx
  exact_mod_cast hx

private lemma root_valuation_le_one_monic_leading {g : ℤ[X]} {x : F} (hx : aeval x g = 0)
    (v : HeightOneSpectrum (𝓞 F)) (hlc : v.valuation F (g.leadingCoeff : F) = 1) :
    v.valuation F x ≤ 1 := by
  by_contra! h
  have hlt : v.valuation F (∑ k ∈ Finset.range g.natDegree, (g.coeff k : F) * x ^ k) <
      v.valuation F ((g.leadingCoeff : F) * x ^ g.natDegree) := by
    rw [map_mul, hlc, one_mul, map_pow]
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (zero_lt_one.trans h).ne') fun k hk => ?_
    rw [map_mul, map_pow]
    calc v.valuation F (g.coeff k : F) * v.valuation F x ^ k ≤ v.valuation F x ^ k :=
          mul_le_of_le_one_left' (valuation_bounded_by_one_valuation_height_bounds_5 v _)
      _ < _ := pow_lt_pow_right₀ h (Finset.mem_range.1 hk)
  rw [aeval_eq_sum_range, Finset.sum_range_succ] at hx
  simp only [zsmul_eq_mul, coeff_natDegree] at hx
  have h0 := Valuation.map_add_eq_of_lt_right _ hlt
  rw [hx, map_zero, map_mul, hlc, one_mul, map_pow] at h0
  exact pow_ne_zero _ (zero_lt_one.trans h).ne' h0.symm

private lemma large_valuation_root_covered {g : ℤ[X]} {x : F} {J : ℕ} {D : ℤ}
    (hD : g.leadingCoeff * g.discr ∣ D) (hx : aeval x g = 0)
    (h_defect_zero : ∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ squarefree_divisibility_condition D (g.eval (i : ℤ)))
    (h_local_analytic_frac : valuation_separation_bound_diophantine_square_bounded_propositions_3) :
    {v : HeightOneSpectrum (𝓞 F) |
        1 < v.valuation F x ∨ v.valuation F (aeval x (falling_factorial_polynomial J)) < 1} ⊆
      {v | v.valuation F (D : F) < 1} ∪
        ⋃ i ∈ Finset.range J, {v | v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)} := by
  intro v boolean_component_weight
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  by_cases h_etale_chart_2 : v.valuation F (D : F) = 1
  swap
  · exact Or.inl ((valuation_bounded_by_one_valuation_height_bounds_5 v D).lt_of_ne h_etale_chart_2)
  have hlc : v.valuation F (g.leadingCoeff : F) = 1 := by
    obtain ⟨m, rfl⟩ := (dvd_mul_right _ _).trans hD
    refine le_antisymm (valuation_bounded_by_one_valuation_height_bounds_5 v _) ?_
    rw [← h_etale_chart_2, Int.cast_mul, map_mul]
    exact mul_le_of_le_one_right' (valuation_bounded_by_one_valuation_height_bounds_5 v _)
  have hxv := root_valuation_le_one_monic_leading hx v hlc
  have hle (i : ℕ) : v.valuation F (x - (i : F)) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le hxv (by exact_mod_cast valuation_bounded_by_one_valuation_height_bounds_5 v i))
  rcases boolean_component_weight with boolean_component_weight | boolean_component_weight
  · exact absurd hxv boolean_component_weight.not_ge
  simp only [falling_factorial_polynomial, map_prod, map_sub, aeval_X, map_natCast] at boolean_component_weight
  obtain ⟨i, hi, tendsto_v⟩ : ∃ i ∈ Finset.range J, v.valuation F (x - (i : F)) ≠ 1 := by
    by_contra! h
    exact boolean_component_weight.ne (Finset.prod_eq_one h)
  obtain ⟨kernel_nonzero, house_pow_le_pow_house⟩ := h_defect_zero i (Finset.mem_range.1 hi)
  refine Or.inr ⟨i, hi, ?_⟩
  exact_mod_cast h_local_analytic_frac F g x i D v hx hD kernel_nonzero house_pow_le_pow_house (by exact_mod_cast (hle i).lt_of_ne tendsto_v) h_etale_chart_2

theorem main_inequality_implication_result : main_inequality_implication_diophantine_square_bounded_propositions := by
  intro h_level2_nonvanishing hInt h_local_analytic_frac F _ _ g x J D hD0 hD hx h_defect_zero
  have kernel_nonzero (i : ℕ) (hi : i ∈ Finset.range J) : x - (i : F) ≠ 0 := by
    simpa using root_not_equal_integer_if_eval_nonzero hx (h_defect_zero i (Finset.mem_range.1 hi)).1
  have nonvanishing_log_representation (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hsub := large_valuation_root_covered hD hx h_defect_zero h_local_analytic_frac
  have hA := finite_small_valuations (F := F) (Int.cast_ne_zero.2 hD0)
  have hB (i : ℕ) (hi : i ∈ Finset.range J) := valuation_le_exp_neg2_finite (kernel_nonzero i hi)
  calc defect_sum (falling_factorial_polynomial J) x
      ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (D : F) < 1),
            Real.log (Ideal.absNorm v.asIdeal) +
          ∑ i ∈ Finset.range J, ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
            (_ : v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)),
              Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        unfold defect_sum
        gcongr
        exact (finsum_subset_le_of_nonneg nonvanishing_log_representation (hA.union ((Finset.range J).finite_toSet.biUnion hB))
          hsub).trans (finsum_union_finset_union_le nonvanishing_log_representation _ hA hB)
    _ = aux_h_list_length_sum (D : F) + ∑ i ∈ Finset.range J, small_valuation_log_sum (x - (i : F)) := by
        rw [add_div, Finset.sum_div]
        rfl
    _ ≤ _ := add_le_add (hInt F _ hD0) (Finset.sum_le_sum fun i hi => h_level2_nonvanishing F _ (kernel_nonzero i hi))

end valuation_height_bounds_4.diophantine_square_bounded_propositions
