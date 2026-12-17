module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

open MvPolynomial

namespace swap_symmetry_nondegeneracy

theorem rename_swap_eq_snd (z : ℚ × ℚ) : half_module (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) z = z.swap := by
  simp [half_module, ev, renameEquiv_apply, Prod.swap]

theorem small (main_result_ref : exceptional_cases_lambda_mu) (hG : good_hypothesis) (hCS : lambda_two_thirds_tail_bound) (comap_witness : lambda_one_tail_bound) (h_finite_dim_field : quadratic_irrational_factorization_case)
    (hSE : irrational_exponent_conclusion) (hQF : trailing_degree_zero_case) {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} {a : ℝ} (htop : good_configuration_coupling_entropy_bounds f lam μ)
    (is_homogeneous_2 : 0 < lam) (sigmoid_lt_one_x : lam ≤ 1) (ha : 0 < a) (hk : 1 ≤ summand_weight f lam μ a)
    (hirr : lam = 1 → Irrational a) (hnum : ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r)) :
    support_function_maximizer_membership (approximate_power_region lam a) (bounded_value_set_cardinality f) ∨ degenerate_or_pell_form f ∨ (quadratic_in_one_variable_form f ∧ summand_weight f lam μ a = 1) := by
  rcases main_result_ref f lam μ a htop is_homogeneous_2 sigmoid_lt_one_x ha hk hnum with
    h | ⟨rfl, rfl, h2⟩ | ⟨rfl, hμ, total_coeff_degree⟩ | ⟨rfl, hμ, transfer_prop_a, total_coeff_degree⟩ | ⟨rfl, h1, ht⟩
  · exact Or.inl (hG f lam μ a htop is_homogeneous_2 sigmoid_lt_one_x ha hk h)
  · exact Or.inl (hCS f a htop ha h2)
  · have hi := hirr rfl
    generalize hm : summand_weight f 1 μ a = k at *
    subst hμ
    exact Or.inl (comap_witness f k a htop ha hi total_coeff_degree hk hm)
  · have hi := hirr rfl
    generalize hm : summand_weight f 1 μ a = k at *
    subst hμ
    rcases h_finite_dim_field f k a htop total_coeff_degree transfer_prop_a hm with h | ⟨b, hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hSE f k a b hi total_coeff_degree transfer_prop_a hb)
  · exact Or.inr (Or.inr ⟨hQF f lam htop is_homogeneous_2 ht, h1⟩)

theorem inverse_exponent_nondegeneracy {lam : ℚ} {a : ℝ} (is_homogeneous_2 : 0 < lam) (ha : 0 < a)
    (hden : ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r)) :
    ¬ ((1 / lam).num = 1 ∧ ∃ r : ℚ, (a ^ (-(1 / lam : ℝ))) ^ (1 / lam).den = r) := by
  rintro ⟨h1, r, hr⟩
  have hpos : 0 < lam.num := Rat.num_pos.2 is_homogeneous_2
  have hd : lam.den = 1 := by
    rw [one_div, Rat.num_inv, Int.sign_eq_one_of_pos hpos, one_mul] at h1
    exact_mod_cast h1
  have hcast : ((1 / lam).den : ℝ) = lam := by
    simp only [one_div, Rat.den_inv, hpos.ne', ↓reduceIte]
    rw [Rat.cast_def, hd, Nat.cast_one, div_one, Nat.cast_natAbs, Int.cast_abs,
      abs_of_pos (by exact_mod_cast hpos)]
  have h_lam_eq : (lam : ℝ) ≠ 0 := by exact_mod_cast is_homogeneous_2.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, hcast,
    show -(1 / (lam : ℝ)) * lam = -1 by field_simp, Real.rpow_neg_one] at hr
  exact hden ⟨hd, r⁻¹, by rw [Rat.cast_inv, ← hr, inv_inv]⟩

theorem swap_symmetry_step (sl_condition : filter_properties_axiom) (hT : algebraic_equivariance_properties) (hST : parameter_inversion_subset) {f : lie_adjoint_and_bilinear_forms} {lam : ℚ} {a : ℝ}
    {P : Prop} (is_homogeneous_2 : 0 < lam) (ha : 0 < a)
    (h : support_function_maximizer_membership (approximate_power_region (1 / lam) (a ^ (-(1 / lam : ℝ)))) (bounded_value_set_cardinality (rename (Equiv.swap 0 1) f)) ∨
      degenerate_or_pell_form (rename (Equiv.swap 0 1) f) ∨ (quadratic_in_one_variable_form (rename (Equiv.swap 0 1) f) ∧ P)) :
    support_function_maximizer_membership (approximate_power_region lam a) (bounded_value_set_cardinality f) ∨ degenerate_or_pell_form f ∨ (quadratic_in_one_variable_form f ∧ P) := by
  have h_threshold_2 : renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) f = rename (Equiv.swap 0 1) f :=
    renameEquiv_apply _ _ _
  have h0 : half_module (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) 0 = 0 := by
    rw [rename_swap_eq_snd]; rfl
  rcases h with ⟨κ, c, hκ, hc, hS⟩ | h | ⟨h, hP⟩
  · obtain ⟨infinite_place_coefficient_data, c₀, h_second_component_4, hc₀, hsub⟩ := hST lam a κ c is_homogeneous_2 ha hκ
    refine Or.inl ⟨infinite_place_coefficient_data, c₀, h_second_component_4, hc₀, ?_⟩
    have hsurj : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, half_module (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1))
        ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) :=
      fun z => ⟨z.swap, by rw [rename_swap_eq_snd]; rfl⟩
    have homogeneous_submodule_as_span := (hT _ f (approximate_power_region (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c) h0).2.2.2.2.2.2 hsurj
      (by rwa [h_threshold_2])
    refine (sl_condition f).1 (approximate_power_region lam a infinite_place_coefficient_data c₀) _ ?_ homogeneous_submodule_as_span
    intro z hz
    exact ⟨z.swap, hsub hz, by rw [rename_swap_eq_snd, Prod.swap_swap]⟩
  · exact Or.inr (Or.inl ((hT _ f Set.univ h0).2.2.2.1 (by rwa [h_threshold_2])))
  · exact Or.inr (Or.inr ⟨(hT _ f Set.univ h0).2.2.2.2.1 (by rwa [h_threshold_2]), hP⟩)

end swap_symmetry_nondegeneracy

theorem master_implication_holds : master_implication_chain := by
  intro sl_condition hT hSM hST main_result_ref hG hCS comap_witness h_finite_dim_field hSE hQF f lam μ a htop is_homogeneous_2 ha hk hden hnum
  rcases le_or_gt lam 1 with hle | hgt
  · refine swap_symmetry_nondegeneracy.small main_result_ref hG hCS comap_witness h_finite_dim_field hSE hQF htop is_homogeneous_2 hle ha hk ?_ hnum
    rintro rfl ⟨r, rfl⟩
    exact hden ⟨Rat.den_one, r, rfl⟩
  · obtain ⟨h_in_ideal_prod, hm⟩ := hSM f lam μ a htop is_homogeneous_2 ha
    have hlt : 1 / lam < 1 := by rw [div_lt_one is_homogeneous_2]; exact hgt
    refine swap_symmetry_nondegeneracy.swap_symmetry_step sl_condition hT hST is_homogeneous_2 ha ?_
    rw [← hm]
    refine swap_symmetry_nondegeneracy.small main_result_ref hG hCS comap_witness h_finite_dim_field hSE hQF h_in_ideal_prod (by positivity) hlt.le
      (Real.rpow_pos_of_pos ha _) (hm ▸ hk) (fun h => absurd h hlt.ne)
      (swap_symmetry_nondegeneracy.inverse_exponent_nondegeneracy is_homogeneous_2 ha hden)

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
