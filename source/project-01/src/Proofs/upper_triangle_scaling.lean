module
public import Proofs.theta_function_gaussian_bounds
public import Proofs.weighted_homogeneous_vanishing_5
public import Proofs.vanishing_frame_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure

open Matrix Complex MvPolynomial Filter Topology

variable {g M : ℕ}

private theorem upper_triangle_indices_cardinality_frame_existence_vanishing_bounds (g : ℕ) : Fintype.card (upper_triangle_indices g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem card_option_sum_eq (g : ℕ) :
    Fintype.card (Option (Option (upper_triangle_indices (g + 1)))) = Fintype.card (Option (upper_triangle_indices g) ⊕ Fin (g + 2)) := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, upper_triangle_indices_cardinality_frame_existence_vanishing_bounds]
  have : (g + 1) * (g + 1 + 1) / 2 = g * (g + 1) / 2 + (g + 1) := by
    rw [show (g + 1) * (g + 1 + 1) = g * (g + 1) + 2 * (g + 1) by ring, Nat.add_mul_div_left _ _ two_pos]
  omega

private def sum_elim_construction_frame_existence_vanishing_bounds (f : Frame g M) (c : Fin (g + 2) → derivation_rank_kernel_structure g M) (e₀ e₁ : Fin M) :
    Option (upper_triangle_indices g) ⊕ Fin (g + 2) → derivation_rank_kernel_structure (g + 1) M :=
  Sum.elim (fun i => extend_pair_by_last_cases (f i) e₀ e₀) fun j => extend_pair_by_last_cases (c j) e₁ e₀

private theorem continuous_aeval_mvPolynomial {σ : Type} (p : MvPolynomial σ ℤ) {x : ℂ → σ → ℂ}
    (hx : ∀ k, Continuous fun μ => x μ k) : Continuous fun μ => aeval (x μ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hx i)

private theorem weighted_homogeneous_scaling_frame_existence_vanishing_bounds_3 {σ : Type} {w : σ → ℕ} {n : ℕ} {Q : MvPolynomial σ ℤ}
    (hQ : IsWeightedHomogeneous w Q n) (r : ℂ) (x : σ → ℂ) :
    aeval (fun k => r ^ w k * x k) Q = r ^ n * aeval x Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hQ (mem_support_iff.mp hd), aeval_monomial, aeval_monomial, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul, mul_comm (w _)]
  ring

theorem inductive_step_theta_vanishing (hM : 0 < M) (h4 : 4 ∣ M) {s : ℕ}
    (h : ∀ a : derivation_rank_kernel_structure (g + 1) M, frame_dependent_vanishing (g := g + 1) s M 1 fun τ => theta_series_zero_linear_term M τ a)
    (f : Frame g M) (c : Fin (g + 2) → derivation_rank_kernel_structure g M) :
    simultaneous_vanishing_simultaneous_vanishing_lift s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | symmetric_positive_definite_complex_matrix d.2.1}
      (Sum.elim (fun i d => d.1.1 * theta_series_zero_linear_term M d.2.1 (f i)) fun j d =>
        d.1.2 * theta_series_with_shift_gaussian_theta_transformations_3 M d.2.1 d.2.2 (c j)) := by
  classical
  have h3 : 3 ≤ M := by obtain ⟨k, rfl⟩ := h4; omega
  obtain ⟨E⟩ : Nonempty (Option (Option (upper_triangle_indices (g + 1))) ≃ Option (upper_triangle_indices g) ⊕ Fin (g + 2)) :=
    ⟨Fintype.equivOfCardEq (card_option_sum_eq g)⟩
  set L := sum_elim_construction_frame_existence_vanishing_bounds f c ⟨0, hM⟩ ⟨1, by omega⟩ with hL
  obtain ⟨P, hP0, hPb, h_matrix_identity⟩ := h (L (E none)) fun o => L (E (some o))
  set P₁ := rename E P with hP₁
  have hv1 : ∀ (μ : ℂ) (τ' : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ), symmetric_positive_definite_complex_matrix τ' →
      aeval (fun k => μ * theta_series_zero_linear_term M τ' (L k)) P₁ = 0 := by
    intro μ τ' hτ'
    have := h_matrix_identity (μ, τ') hτ'
    rw [hP₁, aeval_rename]
    convert this using 3
    funext o
    cases o <;> simp
  have h_p1_ne_zero : P₁ ≠ 0 := by
    intro h0
    apply hP0
    apply rename_injective _ E.injective
    rw [← hP₁, h0, map_zero]
  set w := sum_component_weight (Option (upper_triangle_indices g)) (Fin (g + 2)) with hw
  have hex : ∃ j, weightedHomogeneousComponent w j P₁ ≠ 0 := by
    obtain ⟨d, hd⟩ := ne_zero_iff.mp h_p1_ne_zero
    refine ⟨Finsupp.weight w d, fun h0 => hd ?_⟩
    have := congrArg (fun p => p.coeff d) h0
    simpa [coeff_weightedHomogeneousComponent] using this
  set j₀ := Nat.find hex with sieve_bound
  have ideal_restriction_norm_bound : ∀ i < j₀, weightedHomogeneousComponent w i P₁ = 0 := fun i hi => not_not.mp (Nat.find_min hex hi)
  refine ⟨weightedHomogeneousComponent w j₀ P₁, Nat.find_spec hex,
    (hPb.rename_equiv E).weighted_homogeneous_component_frame_existence_vanishing_bounds _ _, ?_⟩
  rintro ⟨⟨μ₁, μ₂⟩, τ, z⟩ hτ
  change symmetric_positive_definite_complex_matrix τ at hτ
  have h_one_le_mul : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hz : (M : ℂ)⁻¹ • ((M : ℂ) • z) = z := by rw [smul_smul, inv_mul_cancel₀ h_one_le_mul, one_smul]
  have mixed_sub : ∀ μ : ℂ, aeval (Sum.elim (fun i => μ * theta_series_zero_linear_term M τ (f i))
      fun j => μ * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (c j)) (weightedHomogeneousComponent w j₀ P₁) = 0 := by
    intro μ
    have hq : Tendsto (fun t : ℝ => cexp (-(Real.pi * t / (M : ℂ) ^ 2))) atTop (𝓝 0) := by
      rw [Complex.tendsto_exp_nhds_zero_iff]
      have hasFDeriv_re_of_hasDerivAt : ∀ t : ℝ, (-(Real.pi * (t : ℂ) / (M : ℂ) ^ 2)).re = -(Real.pi / (M : ℝ) ^ 2) * t := by
        intro t
        rw [show -(Real.pi * (t : ℂ) / (M : ℂ) ^ 2) = ((-(Real.pi / (M : ℝ) ^ 2) * t : ℝ) : ℂ) by
          push_cast; ring, Complex.ofReal_re]
      simp only [hasFDeriv_re_of_hasDerivAt]
      have hneg : -(Real.pi / (M : ℝ) ^ 2) < 0 := by
        have : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
        exact neg_neg_of_pos (div_pos Real.pi_pos this)
      exact tendsto_id.const_mul_atTop_of_neg hneg
    refine vanishing_weighted_component ideal_restriction_norm_bound
      (fun t i => μ * theta_series_zero_linear_term M (bordered_matrix_extension τ ((M : ℂ) • z) ((t : ℂ) * I)) (extend_pair_by_last_cases (f i) ⟨0, hM⟩ ⟨0, hM⟩))
      (fun t j => μ * theta_series_zero_linear_term M (bordered_matrix_extension τ ((M : ℂ) • z) ((t : ℂ) * I))
        (extend_pair_by_last_cases (c j) ⟨1, by omega⟩ ⟨0, hM⟩))
      (fun t : ℝ => cexp (-(Real.pi * t / (M : ℂ) ^ 2))) _ _ ?_ ?_ hq
      (Eventually.of_forall fun t => Complex.exp_ne_zero _) ?_
    · exact tendsto_pi_nhds.2 fun i => (theta_shifted_tendsto hM hτ _ (f i)).const_mul μ
    · refine tendsto_pi_nhds.2 fun j => ?_
      have := (theta_cexp_shifted_tendsto h3 hτ ((M : ℂ) • z) (c j)).const_mul μ
      rw [hz] at this
      refine this.congr fun t => ?_
      simp only [Pi.smul_apply, smul_eq_mul, ← Complex.exp_neg, neg_neg]
      ring
    · filter_upwards [bordered_matrix_property_preserved_eventually hτ ((M : ℂ) • z)] with t ht
      have := hv1 μ _ ht
      convert this using 3
      funext k
      cases k <;> rfl
  set F : ℂ → ℂ := fun μ => aeval (Sum.elim (fun i => μ * theta_series_zero_linear_term M τ (f i))
      fun j => μ₂ * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (c j)) (weightedHomogeneousComponent w j₀ P₁) with hF
  have key : ∀ μ : ℂ, μ ≠ 0 → F μ = 0 := by
    intro μ hμ
    have existence_special_eigenvector : (Sum.elim (fun i => μ * theta_series_zero_linear_term M τ (f i)) fun j => μ₂ * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (c j)) =
        fun k => (μ₂ / μ) ^ w k * Sum.elim (fun i => μ * theta_series_zero_linear_term M τ (f i))
          (fun j => μ * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (c j)) k := by
      funext k
      cases k with
      | inl i => simp [hw, sum_component_weight]
      | inr j => simp only [hw, sum_component_weight, Sum.elim_inr, pow_one]; field_simp
    simp only [hF, existence_special_eigenvector, weighted_homogeneous_scaling_frame_existence_vanishing_bounds_3 (weightedHomogeneousComponent_isWeightedHomogeneous _ _),
      mixed_sub, mul_zero]
  have hFc : Continuous F := continuous_aeval_mvPolynomial _ fun k => by
    cases k with
    | inl i => exact continuous_id.mul continuous_const
    | inr j => exact continuous_const
  have complex_sign_to_zmod2 : F μ₁ = 0 := by
    by_cases hμ : μ₁ = 0
    · subst hμ
      have h1 : Tendsto F (𝓝[≠] 0) (𝓝 (F 0)) := (hFc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto F (𝓝[≠] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun μ hμ => (key μ hμ).symm)
      exact tendsto_nhds_unique h1 h2
    · exact key μ₁ hμ
  convert complex_sign_to_zmod2 using 3
  funext k
  cases k <;> rfl

end bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure
