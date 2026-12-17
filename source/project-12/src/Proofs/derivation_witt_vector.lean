import Proofs.valuation_geometric_conditions

noncomputable section

namespace bounded_height_framework.valuation_geometric_conditions

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main
open Equiv

namespace derivation_witt_vector_main
open Polynomial IntermediateField

theorem fin {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {α : K} {x y : F} (h : elliptic_curve_data_valuation_derivation_framework D α x y) : FiniteDimensional K⟮x⟯ F := by
  let L := K⟮x⟯
  have hx : x ∈ L := IntermediateField.mem_adjoin_simple_self K x
  let shifted_weierstrass_p_weierstrass_curve_parametrization : L := ⟨x, hx⟩
  let P : L[X] := X ^ 2 + C (algebraMap K L α * shifted_weierstrass_p_weierstrass_curve_parametrization + 1) * X - C (shifted_weierstrass_p_weierstrass_curve_parametrization ^ 3)
  have hP : P.Monic := by
    simp only [P]
    monicity!
  have hy : IsIntegral L y := by
    refine ⟨P, hP, ?_⟩
    simp only [P, eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
      eval₂_pow]
    have e1 : algebraMap L F shifted_weierstrass_p_weierstrass_curve_parametrization = x := rfl
    have e2 : algebraMap L F (algebraMap K L α) = algebraMap K F α := rfl
    simp only [map_add, map_mul, map_pow, map_one, e1, e2]
    linear_combination h.eq
  have htop : L⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := K),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact h.gen
  have := IntermediateField.adjoin.finiteDimensional hy
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem to_multilinear_map {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} {α : K} {x y : F} (h : elliptic_curve_data_valuation_derivation_framework D α x y) : transcendental_degree_one_with_rational_algebraic K F := by
  refine ⟨⟨x, h.free, fin h⟩, fun z hz => ?_⟩
  have hi : IsIntegral K z := hz.isIntegral
  have h1 : (minpoly K z).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
    exact natDegree_eq_of_degree_eq_some this
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨c, hc⟩

end derivation_witt_vector_main

theorem derivation_witt_vector_main : implication_chain_p_adic_cover := by
  intro h_is_elliptic h_intro_g h_intro h_bounded h_intro_var_26 h_bound_56 p _ k L _ _ _ _ e f t y hp3 hsq total_coeff_degree h_main_step
  obtain ⟨F, residue_field_alg_inst, iA, D, j, κ, E, ⟨α, x, y', hT, hD⟩, hj, hκ, hDE, intertwining_structured_decomposition_partition_3⟩ :=
    h_intro_g p k L e f t y hp3 hsq total_coeff_degree h_main_step
  refine ⟨F, residue_field_alg_inst, iA, D, j, κ, E, fun hp2 => ?_, hj, hκ, hDE, intertwining_structured_decomposition_partition_3⟩
  have h_exp_lower_bound : α ^ 3 ≠ 27 := by
    rcases hT with ⟨_, h2⟩ | h1
    · intro h0
      rw [h0, sub_self, norm_zero] at h2
      exact zero_ne_one h2
    · intro h0
      have hn : ‖α‖ ^ 3 ≤ 1 := by
        rw [← norm_pow, h0]
        exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ h1 (by norm_num)
      linarith
  have h_eval_factor : derivation_kernel_condition D := h_intro p F D α x y' hD h_exp_lower_bound
  have hC : transcendental_degree_one_with_rational_algebraic (PadicAlgCl p) F := derivation_witt_vector_main.to_multilinear_map hD
  obtain ⟨l, hl⟩ := h_is_elliptic p
  obtain ⟨A, hA⟩ : ∃ A : full_covering_structure l D, A.approximation_conditions_one_point_action_gl_transform := by
    rcases hT with ⟨h1, h2⟩ | h1
    · exact h_bounded p F D l α x y' hl hD h1 h2
    · exact h_intro_var_26 p F D l α x y' hl hD h1
  exact ⟨h_eval_factor, hC, h_bound_56 p F D hp2 l A hA h_eval_factor⟩

end bounded_height_framework.valuation_geometric_conditions
