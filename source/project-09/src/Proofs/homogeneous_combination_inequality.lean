import Proofs.height_bound_statements_2

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial Module Height effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

private theorem fintype_card_positive {q : ℕ} (hq : 0 < q) (N : ℕ) : 0 < Fintype.card (bounded_composition_main_development q N) := by
  refine Fintype.card_pos_iff.mpr ⟨⟨fun i => if i = ⟨0, hq⟩ then Fin.last N else 0, ?_⟩⟩
  simp [apply_ite (fun x : Fin (N + 1) => (x : ℕ))]

private theorem homogeneous_combination_degree {K α π : Type} [Field K] {q m a N₀ : ℕ}
    {ω : α → MvPolynomial (Fin q) K} {l : π → MvPolynomial (Fin q) K} (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (product_of_evaluations_sigma_ideal_homogeneous_decomposition ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

private theorem log_product_decomposition_main_development {n q m a N₀ R : ℕ} (hq : 0 < q) :
    Real.log ((((2 * n + 1) ^ (2 * n) * q ^ m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) =
      (q * a * R : ℕ) * Real.log ((2 * n + 1) ^ (2 * n) * q ^ m) + (q * N₀ * R : ℕ) * Real.log (2 * q) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h₁ : ((2 * n + 1 : ℝ) ^ (2 * n) * (q : ℝ) ^ m) ≠ 0 := by positivity
  have h₂ : (2 * q : ℝ) ≠ 0 := by positivity
  push_cast
  rw [Real.log_mul (pow_ne_zero _ h₁) (pow_ne_zero _ h₂), Real.log_pow, Real.log_pow]
  push_cast
  ring

private theorem inequality_rearrangement {q a k N₀ m R h twisted_eval_teichmuller_eval_continuity cH d C₁ C₂ : ℝ} (hD : 0 < N₀ + a * m) (hR : 0 < R)
    (hyp : (q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h ≤
      q * a * R * cH + (N₀ + a * m) * R * twisted_eval_teichmuller_eval_continuity + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂)) :
    ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h ≤
      twisted_eval_teichmuller_eval_continuity + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂) := by
  have coproduct_pair_prop : 0 < (N₀ + a * m) * R := mul_pos hD hR
  have e : ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h -
      (twisted_eval_teichmuller_eval_continuity + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂)) =
      ((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * twisted_eval_teichmuller_eval_continuity + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R) := by
    field_simp
    ring
  have : (((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * twisted_eval_teichmuller_eval_continuity + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) coproduct_pair_prop.le
  linarith

theorem main_theorem_5 : hypothesis_chain_for_main_main_development := by
  intro h_approx_update h_homogeneous_in_ideal h_intro_9 h_theta_diff h_param_8 h_phi_3 h_integrality_bounds h_intro_8 F ι τ _ _ _ n Λ ρ s z q y hq hcard hm hW hΛ h_ideal_bound_2
    h_w_exists_2 h_ae_linear
  have hz : z ≠ 0 := by simpa using h_ae_linear.ne_zero 0
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hz
  obtain ⟨N₀, hN₀⟩ := h_approx_update F q s.m (Fin s.N) (log_deriv_pairing s z y b₀) (h_homogeneous_in_ideal F τ Λ s z q y b₀)
    (h_intro_9 F ι τ Λ ρ s z q y b₀ h_ideal_bound_2 h_w_exists_2 h_ae_linear hb₀)
  refine ⟨N₀, fun a ha => ?_⟩
  obtain ⟨hl, h_second_comp⟩ := h_theta_diff F τ q z y
  have h_deformation := h_param_8 F q (Fin s.N) (τ × τ) (log_deriv_pairing s z y b₀) (cross_difference_polynomial z y) s.m N₀ s.pos
    (h_homogeneous_in_ideal F τ Λ s z q y b₀) hl (h_second_comp h_ae_linear) hN₀ a
  obtain ⟨if_then_pick, generic_point_eq⟩ := h_phi_3 F q (N₀ + a * s.m) ((Fin a → Fin s.N) × (Fin N₀ → τ × τ))
    (fun AB => product_of_evaluations_sigma_ideal_homogeneous_decomposition (log_deriv_pairing s z y b₀) (cross_difference_polynomial z y) AB.1 AB.2)
    (fun AB => homogeneous_combination_degree (h_homogeneous_in_ideal F τ Λ s z q y b₀) hl AB.1 AB.2) h_deformation
  have hloc := fun v => h_integrality_bounds F ι τ v n Λ ρ s z q y b₀ a N₀ if_then_pick hq hcard hm hW hΛ h_ideal_bound_2 h_w_exists_2 h_ae_linear hb₀
  set R := Fintype.card (bounded_composition_main_development q (N₀ + a * s.m))
  have hL : (1 : ℝ) ≤ ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key := h_intro_8 F _ q (q * a * R * s.k + (N₀ + a * s.m) * R * (q + 1)) (q * a * R * (s.W + s.k)) (q * a * R)
    ((N₀ + a * s.m) * R) (2 * q * N₀ * R) τ (Σ i, (s.σ i).support)
    ((Fin (q + 1) → τ) × (Fin (q + 1) → τ)) τ _ (z b₀) z (fun p => (s.σ p.1).coeff p.2)
    (fun p => weighted_minor_determinant Λ z (Fin.cons z y) p.1 p.2) z hL generic_point_eq hb₀ hz (fun v _ => (hloc v).1)
    (fun v boolean_component_weight => (hloc v).2 (AdmissibleAbsValues.isNonarchimedean v boolean_component_weight))
  rw [log_product_decomposition_main_development hq] at key
  change _ ≤ _ * log_height_of_polynomial_family s.σ + _ * auxiliary_log_height_bound Λ z y + _ + _ at key
  have hR : (0 : ℝ) < R := Nat.cast_pos.mpr (fintype_card_positive hq _)
  have hD : (0 : ℝ) < N₀ + a * s.m := by
    have : (0 : ℝ) < a * s.m := mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr s.pos)
    positivity
  push_cast at key
  exact inequality_rearrangement hD hR (by linarith)

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
