module
public import Proofs.cyclotomic_modular_valuation
public import Proofs.modular_form_norm_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace sl2_finite_set_bounds

open modular_form_norm_bounds

variable {p : ℕ} [Fact p.Prime]

theorem plus_two_bounded_by_l (S : Finset SL(2, ZMod p)) : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : S.card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_le_univ S).trans
      (Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem norm_bound_sl2_sum (coeff_sum_bounded : root_of_unity_conjugation) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : is_valid_weil_representation ρ) (S : Finset SL(2, ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖eta_power_theta_series κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * eta_power_theta_series κ s τ y) = μ' ^ k * weil_tensor_action ρ γ (eta_power_theta_series κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * sum_over_group_elements ρ S (eta_power_theta_series κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have hsum : μ ^ k * sum_over_group_elements ρ S (eta_power_theta_series κ s τ) x =
      ∑ h ∈ S, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * eta_power_theta_series κ s τ y) := by
    simp only [sum_over_group_elements, weil_tensor_action, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => by ring
  have inner : ∀ h : SL(2, ZMod p),
      ‖σ (∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * eta_power_theta_series κ s τ y))‖ ≤
        (p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) := by
    intro h
    rw [map_sum]
    have hb := norm_sum_le_card_times_bound_modular_form_norm_bounds Finset.univ
      (fun y => σ ((∏ i, ρ h (x i) (y i)) * (μ ^ k * eta_power_theta_series κ s τ y))) (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))
      (fun y _ => by
        rw [map_mul, hconj, norm_mul, norm_mul, norm_pow, map_prod, norm_prod]
        calc (∏ i, ‖σ (ρ h (x i) (y i))‖) * (‖μ'‖ ^ k * ‖weil_tensor_action ρ γ (eta_power_theta_series κ s τ') y‖)
            ≤ 1 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) :=
              mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
                  coeff_sum_bounded p ρ hw σ h (x i) (y i))
                (mul_le_mul_of_nonneg_left (group_action_sum_bound_modular_form_norm_bounds coeff_sum_bounded hw γ hM y) (by positivity))
                (by positivity) zero_le_one
          _ = ‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M) := one_mul _)
    rwa [Finset.card_univ, card_fin3_zmodp_eq_p_cubed, Nat.cast_pow] at hb
  have omega1_relation : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [hsum, map_sum]
  calc _ ≤ (S.card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        norm_sum_le_card_times_bound_modular_form_norm_bounds _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact plus_two_bounded_by_l S

end sl2_finite_set_bounds

open modular_form_norm_bounds sl2_finite_set_bounds in
theorem archimedean_bound_implication_modular_forms_eisenstein_galois_2 : sl2_finite_set_bounds := by
  intro alt_path_symplectic hC h_one_le_max term_ljdlln h_idempotent coeff_sum_bounded hypothesis_unused hDL F _ _ W p n s k _ κ ρ S L _ _ _ z hΔ hp ht hs hw hz σ x
  obtain ⟨ι, τ, μ, infimum_related_value, infimum_bound_2⟩ := hz
  obtain ⟨σ', hσ'⟩ := h_idempotent L ι σ
  have h_nonneg_2 := prime_lower_bound_10B hp
  have hp_lower_bound : 20 ≤ p := le_trans (by norm_num) h_nonneg_2
  have hP : (10 : ℝ) ^ 7 ≤ p := by exact_mod_cast h_nonneg_2
  have hrel : 1728 * ι (algebraMap F L W.Δ) =
      ι (algebraMap F L W.c₄) ^ 3 - ι (algebraMap F L W.c₆) ^ 2 := by
    have h := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have h_alg_extension_eq : 1728 * σ' (ι (algebraMap F L W.Δ)) =
      σ' (ι (algebraMap F L W.c₄)) ^ 3 - σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    have h := congrArg σ' hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have moller_character_formula : σ' (ι (algebraMap F L W.Δ)) ≠ 0 := by
    rw [hσ']; exact (map_ne_zero σ).2 ((map_ne_zero _).2 hΔ)
  have h_extra_16 : σ' (ι (algebraMap F L W.c₄)) ^ 3 ≠ σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    intro h
    apply moller_character_formula
    have h' := h_alg_extension_eq
    rw [h, sub_self] at h'
    simpa using h'
  obtain ⟨τ', μ', hfd, h_j_related, -, -⟩ := h_one_le_max _ _ h_extra_16
  obtain ⟨γ, hγ⟩ := conjugation_compatibility_modular_form_norm_bounds alt_path_symplectic hC term_ljdlln hp_lower_bound ht hs hw σ' infimum_related_value h_j_related
  have hκ : ∀ v, κ v ^ 2 ≤ 1 := fun v => by rw [hs.1 v]; split_ifs <;> norm_num
  have hθ : ∀ y : Fin 3 → ZMod p, ‖eta_power_theta_series κ s τ' y‖ ≤ 1000 * (p : ℝ) ^ 2 * ‖ModularForm.eta τ'‖ ^ s := by
    intro y
    rw [eta_power_theta_series, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((hypothesis_unused p κ τ' hκ hfd).2 y) (by positivity)
  have hnum := norm_bound_sl2_sum coeff_sum_bounded hw S σ' _ hθ hγ x
  have h_sigma_cond : σ (z x) = σ' (μ ^ k * sum_over_group_elements ρ S (eta_power_theta_series κ s τ) x) := by rw [← hσ', infimum_bound_2]
  have sigma_threshold : σ (algebraMap F L W.Δ) = μ' ^ 12 * ModularForm.discriminant τ' := by
    rw [← hσ']; exact discriminant_from_c4_c6 h_alg_extension_eq h_j_related
  have h_sigma_ne_zero : σ (algebraMap F L (j_invariant_variant W)) =
      ModularForm.E₄ τ' ^ 3 / ModularForm.discriminant τ' := by
    have e1 : σ (algebraMap F L (j_invariant_variant W)) =
        σ' (ι (algebraMap F L W.c₄)) ^ 3 / σ (algebraMap F L W.Δ) := by
      simp only [j_invariant_variant, map_div₀, map_pow, hσ']
    have hμ' := h_j_related.1
    rw [e1, h_j_related.2.1, sigma_threshold]
    field_simp
  have hm : 0 < ‖μ'‖ := norm_pos_iff.2 h_j_related.1
  have he : 0 < ‖ModularForm.eta τ'‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero τ'.im_pos)
  have hD : ‖ModularForm.discriminant τ'‖ = ‖ModularForm.eta τ'‖ ^ 24 := by
    rw [ModularForm.discriminant, norm_pow]
  rw [map_div₀, map_pow, map_pow, norm_div, norm_pow, norm_pow, h_sigma_cond, sigma_threshold, h_sigma_ne_zero, norm_mul, norm_pow]
  exact z24_over_m12D2k_bound (ht.2.2.imp (fun h => h.2) (fun h => h.2)) hP (norm_nonneg _) hnum hm he hD
    (discriminant_norm_lower_bound_modular_form_norm_bounds hDL hfd) (le_max_left _ _)

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
