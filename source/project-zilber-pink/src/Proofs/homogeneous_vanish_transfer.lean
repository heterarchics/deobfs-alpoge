import Mathlib
import Proofs.irreducible_component_dimension
set_option autoImplicit false

namespace matrix_quadratic_form_bounds.F
open MvPolynomial

section
variable {κ : Type}

private theorem homogeneous_eval_scaling_group_action_height_bounds {F : MvPolynomial κ ℂ} {k : ℕ} (hF : F.IsHomogeneous k)
    (s : ℂ) (y : κ → ℂ) : eval (s • y) F = s ^ k * eval y F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i ∈ d.support, d i = k := by
    rw [← hF (mem_support_iff.mp hd), Finsupp.weight_apply]
    simp_rw [smul_eq_mul, Finsupp.sum, Pi.one_apply, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hk]
  ring

private theorem int_polynomial_coeff_is_integer (q : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (map (Int.castRingHom ℂ) q).coeff m ∈ Set.range ((↑) : ℤ → ℂ) := by
  rw [coeff_map]
  exact ⟨_, rfl⟩

private theorem eval_zero_on_ideal {K : Set ℂ} {x : κ → ℂ} {Q : MvPolynomial κ ℂ}
    (hQ : Q ∈ coefficient_vanishing_ideal K x) : eval x Q = 0 := by
  have hle : coefficient_vanishing_ideal K x ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr fun P hP => RingHom.mem_ker.mpr hP.2
  exact RingHom.mem_ker.mp (hle hQ)

private theorem algebraically_closed_field_extends_base (K : Subfield ℂ) (hK : IsAlgClosed K) :
    algebraic_closure_Q_in_C ≤ K := by
  intro z hz
  have h_eventually_eq_2 : z ∈ algebraicClosure ℚ ℂ := hz
  have z_in_closed_ball : IsIntegral K z := (mem_algebraicClosure_iff'.mp h_eventually_eq_2).tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K z
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible z_in_closed_ball))
  rw [← hy]
  exact y.2

end

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ}

private theorem theta_decomposition_via_scaling {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) : θ τ = θ τ c₀ • proportional_entries_from θ c₀ τ := by
  funext c
  simp [proportional_entries_from, mul_div_cancel₀ _ h]

private theorem homogeneous_vanish_transfer_forward {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ} {k : ℕ}
    (hF : F.IsHomogeneous k) (hτ : eval (θ τ) F = 0) : eval (proportional_entries_from θ c₀ τ) F = 0 := by
  rw [theta_decomposition_via_scaling h, homogeneous_eval_scaling_group_action_height_bounds hF] at hτ
  exact (mul_eq_zero.mp hτ).resolve_left (pow_ne_zero _ h)

private theorem homogeneous_vanish_transfer_backward {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ}
    {k : ℕ} (hF : F.IsHomogeneous k) (hτ : eval (proportional_entries_from θ c₀ τ) F = 0) : eval (θ τ) F = 0 := by
  rw [theta_decomposition_via_scaling h, homogeneous_eval_scaling_group_action_height_bounds hF, hτ, mul_zero]

end

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem countable_cover_exists_point (hK2 : subharmonic_constancy) (hG : nullstellensatz_over_countable_field) (hM : presentation_data_descent_data_frobenius_lifting X θ 𝒯) {W : Set A}
    {K : Set ℂ} (hW : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) (hKc : K.Countable) : ∃ p ∈ W, W ⊆ unit_avoidance_subset X θ K p := by
  have w_subset_x : W ⊆ X := by
    obtain ⟨⟨T₀, -, h_t_prop⟩, -⟩ := hW
    rw [h_t_prop]
    exact fun τ h => h.1
  obtain ⟨τ₀, h_tau0_nonneg⟩ := hW.2.1
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne τ₀ (w_subset_x h_tau0_nonneg))
  obtain ⟨hB, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hprime, h_diff_5, T, hT, h_intro_var_9⟩ := hB W hW ⟨τ₀, h_tau0_nonneg, hc₀⟩
  obtain ⟨x, hx, hgen⟩ := hG κ (affine_substitution θ c₀ W) (K ∪ Set.range ((↑) : ℤ → ℂ)) hprime
    (hKc.union (Set.countable_range _))
  have h_prod_ne_zero : ∏ i ∈ T, x i ≠ 0 := by
    intro h0
    refine h_intro_var_9 (hgen _ (fun m => Or.inr ?_) ?_)
    · have is_unit_preserved_under_ring_map : (∏ i ∈ T, MvPolynomial.X i : MvPolynomial κ ℂ) =
          map (Int.castRingHom ℂ) (∏ i ∈ T, MvPolynomial.X i) := by
        simp [map_prod]
      rw [is_unit_preserved_under_ring_map]
      exact int_polynomial_coeff_is_integer _ m
    · simp only [map_prod, eval_X]
      exact h0
  have h_ratio_le : affine_substitution θ c₀ X ≤ affine_substitution θ c₀ W :=
    vanishingIdeal_anti_mono (Set.image_mono fun τ h => ⟨w_subset_x h.1, h.2⟩)
  obtain ⟨p, hp, hpc, hpx⟩ := (hC _ h_ratio_le).1 x hx ⟨T, hT, h_prod_ne_zero⟩
  rw [h_diff_5] at hp
  refine ⟨p, hp, fun σ hσ => ⟨w_subset_x hσ, ?_⟩⟩
  rintro f ⟨k, F, hF, transcendence_rank_bundle, rfl⟩ hfp
  have h_nonzero_9 : eval x F = 0 := hpx ▸ homogeneous_vanish_transfer_forward hpc hF hfp
  rw [← h_diff_5] at hσ
  exact hσ.2 F (hgen F (fun m => Or.inl (transcendence_rank_bundle m)) h_nonzero_9) k hF

private theorem dimension_and_independence_characterization (hK1 : adjoin_range_T) (hK2 : subharmonic_constancy) (k_div_r_nonneg : domain_regular_axiom) (hP1 : poly_q)
    (hM : presentation_data_descent_data_frobenius_lifting X θ 𝒯) (hX : homogeneous_span_condition θ algebraic_closure_Q_in_C X) (K : Subfield ℂ) (hK : IsAlgClosed K) {p : A}
    (hp : p ∈ X) {c₀ : κ} (hc₀ : θ p c₀ ≠ 0) :
    is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (unit_avoidance_subset X θ K p) ∧ affine_substitution θ c₀ (unit_avoidance_subset X θ K p) = coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p) ∧
      ∀ r, r ≤ dim X (theta_specialization θ) (unit_avoidance_subset X θ K p) ↔
        ∃ j : Fin r → κ, AlgebraicIndependent K (proportional_entries_from θ c₀ p ∘ j) := by
  have hprime : (coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p)).IsPrime := (hP1 κ K (proportional_entries_from θ c₀ p)).1 hK
  have house_one_le_one_house_function_and_theta_polynomials : proportional_entries_from θ c₀ p c₀ = 1 := div_self hc₀
  have hsub : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p) := by
    refine Ideal.subset_span ⟨fun m => ?_, by simp [house_one_le_one_house_function_and_theta_polynomials]⟩
    have is_unit_preserved_under_ring_map : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) =
        map (Int.castRingHom ℂ) (MvPolynomial.X c₀ - 1) := by
      simp
    obtain ⟨n, hn⟩ := is_unit_preserved_under_ring_map ▸ int_polynomial_coeff_is_integer (MvPolynomial.X c₀ - 1) m
    rw [← hn]
    exact intCast_mem K n
  have degree_eq_reflect : integer_bounded_by_99 X θ (coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p)) = unit_avoidance_subset X θ K p := by
    ext τ
    constructor
    · rintro ⟨hτ, hQ⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨k, F, hF, transcendence_rank_bundle, rfl⟩ hfp
      exact hQ F (Ideal.subset_span ⟨transcendence_rank_bundle, homogeneous_vanish_transfer_forward hc₀ hF hfp⟩) k hF
    · rintro ⟨hτ, hloc⟩
      refine ⟨hτ, fun Q hQ k h_top_le_preimage => ?_⟩
      refine Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) ?_ ?_ ?_ ?_
        ((hP1 κ K (proportional_entries_from θ c₀ p)).2.1 Q hQ k h_top_le_preimage)
      · rintro F ⟨hF, transcendence_rank_bundle, h_nonzero_9⟩
        exact hloc (fun σ => eval (θ σ) F) ⟨k, F, hF, transcendence_rank_bundle, rfl⟩ (homogeneous_vanish_transfer_backward hc₀ hF h_nonzero_9)
      · simp
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro a b _ hb
        simp [smul_eval, hb]
  have hT : ∃ T ∈ 𝒯, ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial κ ℂ) ∉ coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p) := by
    obtain ⟨T, hT, type_nonempty⟩ := hM.Z_F_family p hp
    refine ⟨T, hT, fun hmem => ?_⟩
    have h0 := eval_zero_on_ideal hmem
    simp only [map_prod, eval_X] at h0
    obtain ⟨i, hi, hxi⟩ := Finset.prod_eq_zero_iff.mp h0
    have theta_ratio_zero : θ p i / θ p c₀ = 0 := hxi
    exact Finset.prod_ne_zero_iff.mp type_nonempty i hi ((div_eq_zero_iff.mp theta_ratio_zero).resolve_right hc₀)
  have h_max_bound_3 : affine_substitution θ c₀ X ≤ coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p) := by
    intro Q hQ
    have h_q_exists_6 : ∀ τ ∈ X, θ τ c₀ ≠ 0 → eval (proportional_entries_from θ c₀ τ) Q = 0 := fun τ hτ h_scaling_factor =>
      (mem_vanishingIdeal_iff.mp hQ) _ ⟨τ, ⟨hτ, h_scaling_factor⟩, rfl⟩
    let H : MvPolynomial κ ℂ := MvPolynomial.X c₀ * ∑ i ∈ Finset.range (Q.totalDegree + 1),
      homogeneousComponent i Q * MvPolynomial.X c₀ ^ (Q.totalDegree - i)
    have hH : H.IsHomogeneous (Q.totalDegree + 1) := by
      rw [add_comm]
      refine (isHomogeneous_X ℂ c₀).mul (IsHomogeneous.sum _ _ _ fun i hi => ?_)
      have hi' : i + (Q.totalDegree - i) = Q.totalDegree :=
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      simpa [hi'] using (homogeneousComponent_isHomogeneous i Q).mul
        (isHomogeneous_X_pow (R := ℂ) c₀ (Q.totalDegree - i))
    have h_elimination_bound : ∀ y : κ → ℂ, y c₀ = 1 → eval y H = eval y Q := by
      intro y hy
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, hy]
    have h_continuous_on_4 : ∀ τ ∈ X, eval (θ τ) H = 0 := by
      intro τ hτ
      by_cases h_scaling_factor : θ τ c₀ = 0
      · simp [H, h_scaling_factor]
      · exact homogeneous_vanish_transfer_backward h_scaling_factor hH
          ((h_elimination_bound (proportional_entries_from θ c₀ τ) (div_self h_scaling_factor)).trans (h_q_exists_6 τ hτ h_scaling_factor))
    have h_bound_80 : H ∈ coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p) := by
      refine Submodule.span_induction (p := fun F _ => F ∈ coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p)) ?_ ?_ ?_ ?_
        (hX (Q.totalDegree + 1) H hH h_continuous_on_4)
      · rintro F ⟨hF, field_decomp_hypothesis, h_bound_105⟩
        exact Ideal.subset_span ⟨fun m => algebraically_closed_field_extends_base K hK (field_decomp_hypothesis m),
          homogeneous_vanish_transfer_forward hc₀ hF (h_bound_105 p hp)⟩
      · exact zero_mem _
      · intro a b _ _ ha hb
        exact add_mem ha hb
      · intro a b _ hb
        rw [smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ hb
    have main_conjunction_third_group_holds : Ideal.Quotient.mk (coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p)) (MvPolynomial.X c₀) = 1 := by
      rw [Ideal.Quotient.eq.mpr hsub, map_one]
    have h_quotient_eq : Ideal.Quotient.mk (coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p)) H =
        Ideal.Quotient.mk (coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p)) Q := by
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, main_conjunction_third_group_holds]
    rw [← Ideal.Quotient.eq_zero_iff_mem] at h_bound_80 ⊢
    rw [← h_quotient_eq]
    exact h_bound_80
  obtain ⟨-, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨integrality_under_hasse_derivative_property, normalized_ratio_eq_p⟩ := (hC _ h_max_bound_3).2 hprime hT
  rw [degree_eq_reflect] at integrality_under_hasse_derivative_property normalized_ratio_eq_p
  refine ⟨integrality_under_hasse_derivative_property, normalized_ratio_eq_p, fun r => ?_⟩
  rw [(k_div_r_nonneg A κ X θ 𝒯 hM).2 _ c₀ integrality_under_hasse_derivative_property ⟨p, ⟨hp, fun _ _ h => h⟩, hc₀⟩, normalized_ratio_eq_p,
    (hK1 κ _ hprime).1 r]
  exact exists_congr fun j => (hP1 κ K (proportional_entries_from θ c₀ p)).2.2 r j

end
end matrix_quadratic_form_bounds.F

theorem matrix_quadratic_form_bounds.F.main_theorem_implication_chain_2 : matrix_quadratic_form_bounds.F.adjoin_range_T → matrix_quadratic_form_bounds.F.subharmonic_constancy → matrix_quadratic_form_bounds.F.domain_regular_axiom → matrix_quadratic_form_bounds.F.poly_q → matrix_quadratic_form_bounds.F.nullstellensatz_over_countable_field → matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms := by
  intro hK1 hK2 k_div_r_nonneg hP1 hG A κ _ X θ 𝒯 hM
  refine ⟨fun W K hW hKc => countable_cover_exists_point hK2 hG hM hW hKc, fun hX K hK p hp => ?_⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne p hp)
  exact ⟨(dimension_and_independence_characterization hK1 hK2 k_div_r_nonneg hP1 hM hX K hK hp hc₀).1, fun c₁ hc₁ =>
    (dimension_and_independence_characterization hK1 hK2 k_div_r_nonneg hP1 hM hX K hK hp hc₁).2⟩
