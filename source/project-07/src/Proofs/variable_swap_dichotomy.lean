module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

open MvPolynomial

namespace variable_swap_dichotomy

noncomputable def variable_swap_equiv_variable_swap_dichotomy : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

theorem variable_swap_is_prod_swap : half_module variable_swap_equiv_variable_swap_dichotomy = Prod.swap := by
  funext z
  simp [half_module, variable_swap_equiv_variable_swap_dichotomy, ev]
  rfl

theorem totalDegree_invariant_under_swap (f : lie_adjoint_and_bilinear_forms) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h : rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) f) = f := by
    rw [rename_rename]
    convert rename_id_apply f using 3
    funext i
    simp
  calc f.totalDegree = _ := by rw [h]
    _ ≤ _ := totalDegree_rename_le _ _

theorem degree_of_zero_after_swap (f : lie_adjoint_and_bilinear_forms) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  rwa [Equiv.swap_apply_right] at h

theorem property_antitone_subset {f : lie_adjoint_and_bilinear_forms} {S T : Set (ℚ × ℚ)} (h : S ⊆ T) : equiv_structure f T → equiv_structure f S := by
  rintro ⟨M, b, hM, hb⟩
  exact ⟨M, b, hM, fun z hz => hb z (h hz)⟩

theorem no_property_on_large_set (hEven : even_exponent_condition) {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} {a : ℝ}
    {S : Set (ℚ × ℚ)} (hf : good_configuration_coupling_entropy_bounds f lam μ) (is_homogeneous_2 : 0 < lam) (ha : 0 < a) (hk : summand_weight f lam μ a = 1)
    (hS : support_function_maximizer_membership (approximate_power_region lam a) (· ⊆ S)) : ¬ equiv_structure f S := by
  obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
  intro hB
  have h := hEven f lam μ a κ c hf is_homogeneous_2 ha hκ hc (property_antitone_subset hsub hB)
  rw [hk] at h
  exact Nat.not_even_one h

theorem property_swap_transfer_variable_swap_dichotomy_2 (hT : algebraic_equivariance_properties) {f : lie_adjoint_and_bilinear_forms} {S : Set (ℚ × ℚ)}
    (h : schneider_transcendence_height (rename (Equiv.swap (0 : Fin 2) 1) f) (Prod.swap ⁻¹' S)) : schneider_transcendence_height f S := by
  have hp := variable_swap_is_prod_swap
  have h' := (hT variable_swap_equiv_variable_swap_dichotomy f S (by rw [hp]; rfl)).2.2.2.2.2.1
  rw [hp] at h'
  exact h' h

theorem property_swap_transfer_variable_swap_dichotomy_3 (hT : algebraic_equivariance_properties) {f : lie_adjoint_and_bilinear_forms} {T : Set (ℚ × ℚ)}
    (h : bounded_value_set_cardinality (rename (Equiv.swap (0 : Fin 2) 1) f) T) : bounded_value_set_cardinality f (Prod.swap ⁻¹' T) := by
  have hp := variable_swap_is_prod_swap
  have h' := (hT variable_swap_equiv_variable_swap_dichotomy f T (by rw [hp]; rfl)).2.2.2.2.2.2
  rw [hp, Set.image_swap_eq_preimage_swap] at h'
  exact h' (fun z => ⟨z.swap, rfl⟩) h

theorem dichotomy_natural_exponent (h_intro_var_5 : integer_degree_inductive_step) {f : lie_adjoint_and_bilinear_forms} {n : ℕ} {μ r : ℚ} {S : Set (ℚ × ℚ)}
    (hf : good_configuration_coupling_entropy_bounds f n μ) (hn : (0 : ℚ) < n) (hS : support_function_maximizer_membership (approximate_power_region n (r : ℝ)) (· ⊆ S))
    (h3 : 3 ≤ f.totalDegree) (is_homogeneous_2 : (n : ℚ) ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (IH : ∀ g : lie_adjoint_and_bilinear_forms, good_configuration_coupling_entropy_bounds g n μ → (of_option g n μ).natTrailingDegree = summand_weight f n μ r → base_case_inductive_step g n) :
    support_function_maximizer_membership (approximate_power_region n (r : ℝ)) (bounded_value_set_cardinality f) ∨ schneider_transcendence_height f S := by
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn
  refine h_intro_var_5 f n μ r S hf hn1 hS h3 ?_ IH
  rcases is_homogeneous_2 with h | h
  · exact Or.inl (le_antisymm (by exact_mod_cast h) hn1)
  · exact Or.inr h

theorem dichotomy_rational_exponent (intro_hypothesis_2 : filter_properties_axiom) (hT : algebraic_equivariance_properties) (h_intro_var_5 : integer_degree_inductive_step) (hSM : variable_swap_valuation_identity)
    (hST : parameter_inversion_subset) (hRS : degree_bound_for_rational_exponent) {f : lie_adjoint_and_bilinear_forms} {q : ℕ} {μ r : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)}
    (hq : 2 ≤ q) (hr : a ^ q = r) (hf : good_configuration_coupling_entropy_bounds f (1 / q) μ) (ha : 0 < a)
    (hk : 1 ≤ summand_weight f (1 / q) μ a) (hS : support_function_maximizer_membership (approximate_power_region (1 / q) a) (· ⊆ S)) (h3 : 3 ≤ f.totalDegree)
    (h2 : 2 ≤ f.degreeOf 1)
    (IH : ∀ (g : lie_adjoint_and_bilinear_forms) (n : ℕ) (ν : ℚ), good_configuration_coupling_entropy_bounds g n ν → 1 ≤ n →
      (of_option g n ν).natTrailingDegree = summand_weight f (1 / q) μ a →
      ((n : ℚ) = 1 / q ∨ summand_weight f (1 / q) μ a < (of_option f (1 / q) μ).natDegree) → base_case_inductive_step g n) :
    support_function_maximizer_membership (approximate_power_region (1 / q) a) (bounded_value_set_cardinality f) ∨ schneider_transcendence_height f S := by
  have zero_character_bounded_denominator : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have is_homogeneous_2 : (0 : ℚ) < 1 / q := by positivity
  have hinv : (1 : ℚ) / (1 / q) = q := one_div_one_div _
  have exp_nilpotent_intertiner : (1 / (((1 : ℚ) / q : ℚ) : ℝ)) = q := by push_cast; exact one_div_one_div _
  have bounded_integral_power_and_root : a ^ (-(q : ℝ)) = ((r⁻¹ : ℚ) : ℝ) := by
    rw [Real.rpow_neg ha.le, Real.rpow_natCast, hr, Rat.cast_inv]
  have finrank_pos_4 : (0 : ℝ) < ((r⁻¹ : ℚ) : ℝ) := by rw [← bounded_integral_power_and_root]; positivity
  have h_rk_apply : ((r⁻¹ : ℚ) : ℝ) ^ (-(1 / ((q : ℚ) : ℝ))) = a := by
    rw [← bounded_integral_power_and_root, ← Real.rpow_mul ha.le, Rat.cast_natCast]
    have hq' : (q : ℝ) ≠ 0 := by positivity
    rw [show -(q : ℝ) * -(1 / (q : ℝ)) = 1 by field_simp, Real.rpow_one]
  obtain ⟨h_in_ideal_prod, h_mult_eq⟩ := hSM f (1 / q) μ a hf is_homogeneous_2 ha
  rw [hinv] at h_in_ideal_prod h_mult_eq
  rw [exp_nilpotent_intertiner, bounded_integral_power_and_root] at h_mult_eq
  have hlt : summand_weight f (1 / q) μ a < (of_option f (1 / q) μ).natDegree := by
    have h := hRS f q μ a hf (by omega) ha
    calc summand_weight f (1 / q) μ a < 2 * summand_weight f (1 / q) μ a := by omega
      _ ≤ q * summand_weight f (1 / q) μ a := Nat.mul_le_mul_right _ hq
      _ ≤ _ := h
  have hS' : support_function_maximizer_membership (approximate_power_region q ((r⁻¹ : ℚ) : ℝ)) (· ⊆ Prod.swap ⁻¹' S) := by
    obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
    obtain ⟨κ', c', hκ', hc', h_support_subset⟩ := hST q _ κ c zero_character_bounded_denominator finrank_pos_4 hκ
    rw [h_rk_apply] at h_support_subset
    exact ⟨κ', c', hκ', hc', h_support_subset.trans (Set.preimage_mono hsub)⟩
  have h_g3_fixed : 3 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree := by
    rw [totalDegree_invariant_under_swap]; exact h3
  have h2' : 2 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 := by
    rw [degree_of_zero_after_swap]; exact h2
  rcases h_intro_var_5 _ q _ r⁻¹ (Prod.swap ⁻¹' S) h_in_ideal_prod (by omega) hS' h_g3_fixed (Or.inr h2')
      (fun g hg ht => IH g q _ hg (by omega) (ht.trans h_mult_eq) (Or.inr hlt)) with h | h
  · left
    obtain ⟨κ, c, hκ, hc, homogeneous_submodule_as_span⟩ := h
    obtain ⟨κ', c', hκ', hc', hsub⟩ := hST (1 / q) a κ c is_homogeneous_2 ha hκ
    rw [hinv, exp_nilpotent_intertiner, bounded_integral_power_and_root] at hsub
    exact ⟨κ', c', hκ', hc', (intro_hypothesis_2 f).1 _ _ hsub (property_swap_transfer_variable_swap_dichotomy_3 hT homogeneous_submodule_as_span)⟩
  · exact Or.inr (property_swap_transfer_variable_swap_dichotomy_2 hT h)

end variable_swap_dichotomy

open variable_swap_dichotomy in
theorem main_result : rational_degree_step_implication := by
  intro intro_hypothesis_2 hT hEven h_bound_4 h_intro_var_5 hSM hST hRS f lam μ a S hf is_homogeneous_2 ha hk hS h3 h2 sigmoid_lt_one_x IH
  by_cases hA : lam.den = 1 ∧ ∃ r : ℚ, a = r
  · obtain ⟨hden, r, rfl⟩ := hA
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, lam = n := by
      refine ⟨lam.num.toNat, ?_⟩
      have h1 := (Rat.den_eq_one_iff lam).mp hden
      have h2 : (lam.num.toNat : ℤ) = lam.num := Int.toNat_of_nonneg (Rat.num_pos.mpr is_homogeneous_2).le
      rw [← Int.cast_natCast, h2, h1]
    exact dichotomy_natural_exponent h_intro_var_5 hf is_homogeneous_2 hS h3 sigmoid_lt_one_x
      (fun g hg ht => IH g n μ hg (Nat.cast_pos.mp is_homogeneous_2) ht (Or.inl rfl))
  by_cases hB : lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r
  · obtain ⟨hnum, r, hr⟩ := hB
    have norm_inv_two_rat_le_one : 2 ≤ lam.den := by
      by_contra hlt
      have h1 : lam.den = 1 := by have := lam.den_pos; omega
      exact hA ⟨h1, r, by rw [h1, pow_one] at hr; exact hr⟩
    have hlq : lam = 1 / (lam.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den lam]
      rw [hnum, Int.cast_one]
    generalize lam.den = q at norm_inv_two_rat_le_one hr hlq
    subst hlq
    exact dichotomy_rational_exponent intro_hypothesis_2 hT h_intro_var_5 hSM hST hRS norm_inv_two_rat_le_one hr hf ha hk hS h3 h2 IH
  rcases h_bound_4 f lam μ a hf is_homogeneous_2 ha hk hA hB with h | h | ⟨hq, h1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨hq, no_property_on_large_set hEven hf is_homogeneous_2 ha h1 hS⟩))

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
