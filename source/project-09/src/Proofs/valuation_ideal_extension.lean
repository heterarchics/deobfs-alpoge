module
public import Proofs.height_bound_algebraic_independence

@[expose] public section

namespace bounded_height_framework.V.height_bound_algebraic_independence
open NumberField Height Module diophantine_approximation_height_bounds MvPolynomial

private theorem ideal_trivial_case {σ : Type} [Fintype σ] :
    bounded_algebraic_independence_condition (γ := Empty) (⊥ : Ideal (MvPolynomial (Empty ⊕ σ) ℤ)) 1 (Fintype.card σ + 1) := by
  intro L _ _ c v _ T hT
  have h := Fintype.card_le_of_injective T hT.injective.of_comp
  rw [Fintype.card_fin] at h
  omega

private theorem ideal_field_assignment {γ σ L : Type} [Field L] (c : γ → L) (v : σ → L) :
    vanishing_with_nonvanishing_polynomial (⊥ : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) 1 c v := by
  refine ⟨fun f hf => ?_, by simp⟩
  rw [Ideal.mem_bot.mp hf, map_zero]

private theorem valuation_one_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.one_mem, ↓reduceDIte]
  exact map_one z.φ

theorem valuation_extension_bounded_ratio : final_bound_implication := by
  classical
  unfold final_bound_implication height_upper_bound_property_diophantine_approximation_framework_2
  intro bounded_degree_polynomial_representation_height_integrality_etal coordinate le 𝒟 all P B _ u hu hj ε hε
  let 𝒰 : pair_nonvanishing_indexed_family P := { B := B, u := u, ne_zero := hu, nonzero_charzero := hj }
  obtain ⟨G, hG⟩ := all P 𝒰 ε hε (Fintype.card 𝒰.witt_eval2_map_commute + 1) Empty ⊥ 1 ideal_trivial_case
  obtain ⟨G₁, C₁, hC₁, hR⟩ := bounded_degree_polynomial_representation_height_integrality_etal P.K (Fin (P.M + 1)) P.x
    (Finset.univ.image fun β => P.determinant_ratio (u β)) (fun f _ => by rw [P.adjoin_eq_top_2]; exact IntermediateField.mem_top)
  refine ⟨G ∪ G₁, fun d hd => ?_⟩
  obtain ⟨ρ, hρ, hex⟩ := hG d hd
  refine ⟨(Fintype.card B : ℝ) * d * C₁ * (1 + (P.M + 1) / ρ), ?_⟩
  intro F _ _ hF z hz _ a b
  subst hF
  show height_sum_diophantine_approximation_framework_2_2 _ _ a b ≤ ε * _ + _ * (1 + Real.log |(discr F : ℝ)|)
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hx0 : z.val (P.x 0) = 1 := by rw [P.x_zero, valuation_one_height_bound_algebraic_independence]
  have hypothesis_name : ∀ i, logHeight₁ (z.val (P.x i)) ≤ logHeight fun i => z.val (P.x i) :=
    coordinate F P.M (fun i => z.val (P.x i)) hx0
  have hH : 0 ≤ logHeight fun i => z.val (P.x i) := by
    have h := hypothesis_name 0
    rwa [hx0, logHeight₁_one] at h
  have hC : 0 ≤ (Fintype.card B : ℝ) * (finrank ℚ F : ℕ) * C₁ * (1 + (P.M + 1) / ρ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC₁) (by positivity)
  have norm_sq_le_bound := hex F rfl z Empty.elim (fun g hg => hz g (Finset.mem_union_left _ hg)) (fun j => j.elim)
    (ideal_field_assignment _ _)
  simp only [pair_nonvanishing_indexed_family.height_bound_condition_height_bound_generator_system, not_and, not_exists, not_lt] at norm_sq_le_bound
  by_cases p_j_eq_two_false : 1 + Real.log |(discr F : ℝ)| ≤ ρ * loc_scale P z
  · have h := norm_sq_le_bound p_j_eq_two_false a b
    nlinarith [mul_nonneg hC (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)]
  · have hlt := not_le.mp p_j_eq_two_false
    have hS : loc_scale P z ≤ (1 + Real.log |(discr F : ℝ)|) / ρ :=
      (le_div_iff₀ hρ).mpr (by rw [mul_comm]; exact hlt.le)
    have hsum : ∑ i, ht (z.val (P.x i)) ≤ (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) := by
      calc ∑ i, ht (z.val (P.x i)) ≤ ∑ _i : Fin (P.M + 1), (1 + Real.log |(discr F : ℝ)|) / ρ := by
            refine Finset.sum_le_sum fun i _ => le_trans ?_ hS
            show logHeight₁ (z.val (P.x i)) / finrank ℚ F ≤ logHeight (fun i => z.val (P.x i)) / finrank ℚ F
            gcongr
            exact hypothesis_name i
        _ = (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) := by simp
    have key : 1 + (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) ≤
        (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) := by
      have e : (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) =
          (1 + Real.log |(discr F : ℝ)|) + (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) := by ring
      rw [e]
      linarith
    have log_height_bound : ∀ β, logHeight₁ (z.val (P.determinant_ratio (u β))) ≤
        (finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) := by
      intro β
      have h1 := hR F z (fun g hg => hz g (Finset.mem_union_right _ hg)) (P.determinant_ratio (u β))
        (Finset.mem_image_of_mem _ (Finset.mem_univ β))
      have h2 : logHeight₁ (z.val (P.determinant_ratio (u β))) =
          (finrank ℚ F : ℝ) * ht (z.val (P.determinant_ratio (u β))) := by
        rw [diophantine_approximation_height_bounds.ht]
        field_simp
      calc logHeight₁ (z.val (P.determinant_ratio (u β)))
          = (finrank ℚ F : ℝ) * ht (z.val (P.determinant_ratio (u β))) := h2
        _ ≤ (finrank ℚ F : ℝ) * (C₁ * (1 + (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₁)) moller_character_formula.le
        _ ≤ (finrank ℚ F : ℝ) * (C₁ * ((1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hC₁) moller_character_formula.le
        _ = (finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) := by ring
    have hle := le F B (Fin P.n) (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b
    have h_sum_mult_log : ∑ β, logHeight₁ (z.val (P.determinant_ratio (u β))) ≤
        ∑ _β : B, (finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) :=
      Finset.sum_le_sum fun β _ => log_height_bound β
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_sum_mult_log
    have log_height_nonneg : 0 ≤ ε * logHeight (fun i => z.val (P.x i)) := mul_nonneg hε.le hH
    have e : (Fintype.card B : ℝ) * (finrank ℚ F : ℕ) * C₁ * (1 + (P.M + 1) / ρ) *
        (1 + Real.log |(discr F : ℝ)|) = (Fintype.card B : ℝ) * ((finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) *
        (1 + Real.log |(discr F : ℝ)|)) := by ring
    rw [e]
    linarith

end bounded_height_framework.V.height_bound_algebraic_independence
