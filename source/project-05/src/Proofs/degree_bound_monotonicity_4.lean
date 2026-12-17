module
public import Proofs.valuation_ring_hom_properties_4

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.lift_preserves_property_5
open diophantine_approximation_height_bounds MvPolynomial NumberField Module Height bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

private def mk_pair_from_selection (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : alg_indep_data_algebraic_independence_bounding where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure e Q) (he : e ≤ e') :
    bounded_height_number_field_structure e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem eval_vanishes_monotone {σ K : Type} [CommRing K] {t : σ → K} {e e' : ℕ} (h : bounded_algebraic_dependence e t)
    (he : e ≤ e') : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb he, hz⟩

private theorem one_is_approximable_at_every_degree {σ : Type} (e : ℕ) : bounded_height_number_field_structure e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem pair_bound_monotone {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : pair_good_condition g P T)
    (hg : g ≤ g') : pair_good_condition g' P T :=
  ⟨h.1.trans hg, h.2.1, fun b => eval_vanishes_monotone (h.2.2.1 b) hg, fun j => poly_degree_monotone_algebraic_independence_bounding (h.2.2.2 j) hg⟩

private theorem pair_selection_bound_lower_bounds {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : pair_good_condition g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b hab => h.2.1.injective (congrArg P.x hab)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := h.1
  have h3 := j.pos
  omega

private theorem valuation_zero_maps_zero {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  simp only [pointed_stalk_hom.val, zero_mem, ↓reduceDIte]
  exact map_zero z.φ
theorem schmidt_subspace_main_bound_valuation_approximation_height_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G)
    (hH : parametrized_height_bounds.auxiliary_polynomial_construction_parametrized_height_bounds_2 G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {σ : Fin (P.n + 1) → P.K}
    (hP : pair_good_condition g P T) (hσ : ∀ l, bounded_dependence_with_constant g (P.x ∘ T) (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0)
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (hz : exponent_bound_membership (G^[8] g) (P.x ∘ T) z) :
    bounded_algebraic_dependence (G^[8] g) (z.val ∘ P.x ∘ T) ∨
      logHeight (z.val ∘ P.x) ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) := by
  classical
  obtain ⟨hn, hM⟩ := pair_selection_bound_lower_bounds hP
  have h_bounded_dep_11 : bounded_dependence_with_constant (G g) (P.x ∘ T) (σ 0)⁻¹ := (hS.1 (mk_pair_from_selection P T hP.2.1) g _ _ (hσ 0) (hσ 0)).2.2.2.1
  have h_ratio_in_oval : ∀ l, bounded_dependence_with_constant (G (G g)) (P.x ∘ T) (σ l / σ 0) := fun l => by
    rw [div_eq_mul_inv]
    exact (hS.1 (mk_pair_from_selection P T hP.2.1) (G g) _ _ (eval_vanishes_monotone (hσ l) (hG.le_iterate_self 1 g)) h_bounded_dep_11).2.1
  have weighted_monomial_function : (mk_pair_from_selection P T hP.2.1).good_tuple_structure_truncated_gauge_approximation (G (G g)) P.x := by
    refine ⟨?_, ?_, fun b => eval_vanishes_monotone (hP.2.2.1 b) (hG.le_iterate_self 2 g)⟩
    · show Fintype.card (Fin P.n) ≤ _
      rw [Fintype.card_fin]
      exact hn.trans (hG.le_iterate_self 2 g)
    · rw [Fintype.card_fin]
      exact hM.trans (hG.le_iterate_self 2 g)
  have hgen : ∀ c : P.K, c ∈ gen P.x := fun c => by
    show c ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.adjoin_eq_top_4]
    exact IntermediateField.mem_top
  have hquot : ∀ l, bounded_rational_expression (G (G (G g))) P.x (σ l / σ 0) := fun l =>
    hS.2.2.2.2.1 (mk_pair_from_selection P T hP.2.1) (G (G g)) (Fin (P.M + 1)) P.x (σ l / σ 0) weighted_monomial_function (h_ratio_in_oval l) (hgen _)
  have h3 : g ≤ G (G (G g)) := hG.le_iterate_self 3 g
  obtain ⟨p, q, hpq, log_bound_2⟩ := hH (G (G (G g))) P T σ (pair_bound_monotone hP h3) hind hquot
  have h4 : G (G (G (G g))) ≤ G^[8] g := hG.up (hG.iterate_bound_apply_g (hG.iterate_bound_apply_g (hG.iterate_bound_apply_g (hG.iterate_bound_apply_g
    (le_refl (G^[0] g)))))) (by norm_num)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hz _ (eval_vanishes_monotone (hP.2.2.1 b) (hG.le_iterate_self 8 g))
  have h_sigma_5 : ∀ l, σ l ∈ z.A := fun l => hz _ (eval_vanishes_monotone (hσ l) (hG.le_iterate_self 8 g))
  rcases log_bound_2 F (z.val ∘ P.x) (holds_for_integral_elements z hxA) with hE | hle
  · exact Or.inl (eval_vanishes_monotone hE h4)
  right
  have h_sigma_cond := logHeight_nonneg (z.val ∘ σ)
  have key : logHeight (fun l => aeval (z.val ∘ P.x) (p l)) ≤ logHeight (z.val ∘ σ) := by
    by_cases hq : q = 0
    · have house_zero_eq_zero_house_function_and_theta_polynomials : (fun l => aeval (z.val ∘ P.x) (p l)) = 0 := by
        funext l
        rw [← valuation_commutes_with_aeval_algebraic_independence_derivations_2 z hxA, ← (hpq l).2, hq, zero_mul, valuation_zero_maps_zero]
        rfl
      rw [house_zero_eq_zero_house_function_and_theta_polynomials, logHeight_zero]
      exact h_sigma_cond
    · have h_cover_witness : q = aeval P.x (p 0) * (σ 0)⁻¹ := by rw [← (hpq 0).2, mul_inv_cancel_right₀ h0]
      have hp0 : bounded_dependence_with_constant (G (G (G (G (G g))))) (P.x ∘     T) (aeval P.x (p 0)) :=
        (hS.2.1 (mk_pair_from_selection P T hP.2.1) (G (G (G (G g))))    (Fin (P.M + 1))).1 P.x _
          (fun b => eval_vanishes_monotone (hP.2.2.1 b) (hG.le_iterate_self      4 g))
          ⟨p 0, 1, (hpq 0).1, one_is_approximable_at_every_degree _, by simp, by      simp only [map_one]; exact one_mul _⟩
      have bounded_dependence_iter : bounded_dependence_with_constant (G (G (G (G (G g))))) (P.x   ∘ T) (σ 0)⁻¹ :=
        eval_vanishes_monotone h_bounded_dep_11 (hG.lift_iterate_monotone (i := 1)              (j := 5) (by norm_num) le_rfl)
      have h_six_q_pow_pos : bounded_dependence_with_constant (G (G (G (G (G (G g)))))) (P.x ∘ T) q := by
        rw [h_cover_witness]
        exact (hS.1 (mk_pair_from_selection P T hP.2.1) _ _ _ hp0 bounded_dependence_iter).2.1
      have coeff_le_scaled : bounded_dependence_with_constant (G (G (G (G (G (G (G g))))))) (P.x ∘ T) q⁻¹ :=
        (hS.1 (mk_pair_from_selection P T hP.2.1) _ _ _ h_six_q_pow_pos h_six_q_pow_pos).2.2.2.1
      have h_coeff_bounded : q ∈ z.A := hz _ (eval_vanishes_monotone h_six_q_pow_pos     (hG.lift_iterate_monotone (i := 6) (j := 8) (by norm_num) le_rfl))
      have h_bound_44 : q⁻¹ ∈ z.A := hz _ (eval_vanishes_monotone coeff_le_scaled   (hG.lift_iterate_monotone (i := 7) (j := 8) (by norm_num) le_rfl))
      have hqz := (val_inverse_on_A z h_coeff_bounded h_bound_44 hq).2
      have aeval_scaling_homogeneous_norm_and_integral_dependence : (fun l => aeval (z.val ∘ P.x) (p l)) = z.val q • (z.val ∘ σ) := by
        funext l
        rw [← valuation_commutes_with_aeval_algebraic_independence_derivations_2 z hxA, ← (hpq l).2, valuation_preserves_multiplication_algebraic_independence_derivations_2 z h_coeff_bounded (h_sigma_5 l)]
        rfl
      rw [aeval_scaling_homogeneous_norm_and_integral_dependence, logHeight_smul_eq_logHeight _ hqz]
  have hC : (G (G (G (G g))) : ℝ) ≤ G^[8] g := by exact_mod_cast h4
  calc logHeight (z.val ∘ P.x) ≤ G (G (G (G g))) * (finrank ℚ F + logHeight fun l => aeval (z.val ∘ P.x) (p l)) := hle
    _ ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) :=
      mul_le_mul hC (add_le_add le_rfl key) (by positivity) (by positivity)

end bounded_height_framework.distance_completeness.lift_preserves_property_5
