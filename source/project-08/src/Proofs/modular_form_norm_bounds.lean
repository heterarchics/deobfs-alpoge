module
public import Proofs.modular_form_height_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace modular_form_norm_bounds

variable {p : ℕ} [Fact p.Prime]

theorem norm_sum_le_card_times_bound_modular_form_norm_bounds {α : Type} (t : Finset α) (f : α → ℂ) (M : ℝ)
    (h : ∀ a ∈ t, ‖f a‖ ≤ M) : ‖∑ a ∈ t, f a‖ ≤ t.card * M := by
  calc ‖∑ a ∈ t, f a‖ ≤ ∑ _a ∈ t, M := norm_sum_le_of_le t h
    _ = t.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

theorem card_fin3_zmodp_eq_p_cubed : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by
  simp [ZMod.card]

theorem matrix_set_card_le_p4 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((stabilizer_orbit_set J).card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : (stabilizer_orbit_set J).card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ]
      exact Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem group_action_sum_bound_modular_form_norm_bounds (coeff_sum_bounded : root_of_unity_conjugation) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hw : is_valid_weil_representation ρ) (g : SL(2, ZMod p)) {φ : (Fin 3 → ZMod p) → ℂ} {M : ℝ} (hφ : ∀ y, ‖φ y‖ ≤ M)
    (x : Fin 3 → ZMod p) : ‖weil_tensor_action ρ g φ x‖ ≤ (p : ℝ) ^ 3 * M := by
  have h := norm_sum_le_card_times_bound_modular_form_norm_bounds Finset.univ (fun y => (∏ i, ρ g (x i) (y i)) * φ y) M
    (fun y _ => by
      rw [norm_mul, norm_prod]
      calc (∏ i, ‖ρ g (x i) (y i)‖) * ‖φ y‖ ≤ 1 * M :=
            mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
              simpa using coeff_sum_bounded p ρ hw (RingEquiv.refl ℂ) g (x i) (y i)) (hφ y) (norm_nonneg _)
              zero_le_one
        _ = M := one_mul M)
  rwa [Finset.card_univ, card_fin3_zmodp_eq_p_cubed, Nat.cast_pow] at h

theorem conjugation_compatibility_modular_form_norm_bounds (alt_path_symplectic : theta_series_modular_transformation_valuation_height_bounds_5) (hC : galois_equiv_modular_forms) (term_ljdlln : qparam_series_cusp_behavior) {n s k : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p)
    (ht : is_admissible_triple_valuation_height_bounds_5 p n s k) (hs : is_valid_theta_kernel n κ) (hw : is_valid_weil_representation ρ) (σ : ℂ ≃+* ℂ) {c₄ c₆ μ μ' : ℂ}
    {τ τ' : ℍ} (infimum_related_value : is_scaled_eisenstein_pair c₄ c₆ τ μ) (h_j_related : is_scaled_eisenstein_pair (σ c₄) (σ c₆) τ' μ') :
    ∃ γ : SL(2, ℤ), ∀ y, σ (μ ^ k * eta_power_theta_series κ s τ y) =
      μ' ^ k * weil_tensor_action ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (eta_power_theta_series κ s τ') y := by
  have hF := fun x => term_ljdlln p n s k κ ρ hp ht hs hw x
  choose g hg hint _ _ using hF
  have h_g_eq_series : ∀ x, (g x : ℍ → ℂ) = fun τ => eta_power_theta_series κ s τ x := fun x => funext (hg x)
  have analyticity_hyp := (alt_path_symplectic p n s k κ ρ hp ht hs hw).1
  have h_discriminant_div : ∀ (γ : SL(2, ℤ)) x, (g x : ℍ → ℂ) ∣[(k : ℤ)] γ =
      ∑ y, (∏ i, ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (y i)) • (g y : ℍ → ℂ) := by
    intro γ x
    funext τ
    rw [h_g_eq_series, analyticity_hyp γ τ x]
    simp [weil_tensor_action, Finset.sum_apply, hg]
  obtain ⟨γ, hγ⟩ := hC p (Fin 3 → ZMod p) (fun _ => k) g σ (Equiv.refl _) (by omega) (fun _ => rfl)
    (fun x γ => by
      rw [h_discriminant_div γ x]
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl, rfl⟩))
    (fun x m => by obtain ⟨a, ha⟩ := hint x m; simp [ha])
    c₄ c₆ τ τ' μ μ' infimum_related_value h_j_related
  refine ⟨γ, fun y => ?_⟩
  have h := hγ y
  simp only [Equiv.refl_apply] at h
  rw [← hg y, h, h_g_eq_series, analyticity_hyp γ τ' y]

theorem conjugated_modular_form_norm_bound (coeff_sum_bounded : root_of_unity_conjugation) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : is_valid_weil_representation ρ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖eta_power_theta_series κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * eta_power_theta_series κ s τ y) = μ' ^ k * weil_tensor_action ρ γ (eta_power_theta_series κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * orbit_sum_weil_action ρ J (eta_power_theta_series κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have omega1_relation : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsum : μ ^ k * orbit_sum_weil_action ρ J (eta_power_theta_series κ s τ) x =
      ∑ h ∈ stabilizer_orbit_set J, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * eta_power_theta_series κ s τ y) := by
    simp only [orbit_sum_weil_action, weil_tensor_action, Finset.sum_apply, Finset.mul_sum]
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
  rw [hsum, map_sum]
  calc _ ≤ ((stabilizer_orbit_set J).card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        norm_sum_le_card_times_bound_modular_form_norm_bounds _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact matrix_set_card_le_p4 J

theorem discriminant_from_c4_c6 {d c₄ c₆ μ : ℂ} {τ : ℍ} (hd : 1728 * d = c₄ ^ 3 - c₆ ^ 2)
    (h : is_scaled_eisenstein_pair c₄ c₆ τ μ) : d = μ ^ 12 * ModularForm.discriminant τ := by
  obtain ⟨-, h4, reduction_coordinate_height_dichotomy⟩ := h
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  subst h4 reduction_coordinate_height_dichotomy
  linear_combination hd / 1728

theorem discriminant_norm_lower_bound_modular_form_norm_bounds (hDL : discriminant_or_e4_lower_bound) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    1 / ‖ModularForm.discriminant τ‖ ≤
      1000 * max 1 ‖ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ‖ := by
  have hΔ : ModularForm.discriminant τ ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  have hpos : 0 < ‖ModularForm.discriminant τ‖ := norm_pos_iff.2 hΔ
  rw [norm_div, norm_pow]
  rcases le_max_iff.1 (hDL τ hτ) with h | h
  · calc 1 / ‖ModularForm.discriminant τ‖ ≤ 1000 := by rw [div_le_iff₀ hpos]; linarith
      _ ≤ _ := by nlinarith [le_max_left 1 (‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖)]
  · calc 1 / ‖ModularForm.discriminant τ‖ ≤
          1000 * (‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]; linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem z24_over_m12D2k_bound {k s : ℕ} (homomorphism_lift_via_surjection : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10) {P Z m e D M : ℝ}
    (hP : 10 ^ 7 ≤ P) (h_z_nonneg : 0 ≤ Z)
    (morphism_evaluation_at_points : Z ≤ P ^ 4 * (P ^ 3 * (m ^ k * (P ^ 3 * (1000 * P ^ 2 * e ^ s))))) (hm : 0 < m) (he : 0 < e)
    (hD : D = e ^ 24) (hinv : 1 / D ≤ 1000 * M) (hM : 1 ≤ M) :
    Z ^ 24 / (m ^ 12 * D) ^ (2 * k) ≤ P ^ 300 * M ^ 3 := by
  subst hD
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  set A : ℝ := 1000 * P ^ 12 with hA
  have hZ' : Z ≤ A * (m ^ k * e ^ s) := by rw [hA]; convert morphism_evaluation_at_points using 1; ring
  have h_ratio_in_oval : Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) ≤ A ^ 24 * (1 / e ^ 24) ^ 3 := by
    calc Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k)
        ≤ (A * (m ^ k * e ^ s)) ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) := by
          gcongr
      _ = A ^ 24 * (1 / e ^ 24) ^ 3 := by
          have hm' : m ≠ 0 := hm.ne'
          have coroot_commutes_with_other_e : e ≠ 0 := he.ne'
          rcases homomorphism_lift_via_surjection with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp <;> ring
  have sigma_zero_result : 0 ≤ 1 / e ^ 24 := by positivity
  have h_poly_ineq_2 : (1 / e ^ 24) ^ 3 ≤ (1000 * M) ^ 3 := pow_le_pow_left₀ sigma_zero_result hinv 3
  have h_pow_bound_7 : (10 : ℝ) ^ 84 ≤ P ^ 12 := by
    calc (10 : ℝ) ^ 84 = ((10 : ℝ) ^ 7) ^ 12 := by norm_num
      _ ≤ P ^ 12 := pow_le_pow_left₀ (by norm_num) hP 12
  have hconst : A ^ 24 * 1000 ^ 3 ≤ P ^ 300 := by
    rw [hA]
    have h_pow_nonneg_3 : (0 : ℝ) ≤ P ^ 288 := by positivity
    calc (1000 * P ^ 12) ^ 24 * 1000 ^ 3 = 10 ^ 81 * P ^ 288 := by ring
      _ ≤ P ^ 12 * P ^ 288 := by nlinarith
      _ = P ^ 300 := by ring
  calc Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) ≤ A ^ 24 * (1 / e ^ 24) ^ 3 := h_ratio_in_oval
    _ ≤ A ^ 24 * (1000 * M) ^ 3 := by gcongr
    _ = A ^ 24 * 1000 ^ 3 * M ^ 3 := by ring
    _ ≤ P ^ 300 * M ^ 3 := by gcongr

def power_of_two_definition (m : ℕ) : ℕ := 2 ^ m

theorem pow_two_ge_ten_million (m : ℕ) (hm : 24 ≤ m) : 10 ^ 7 ≤ power_of_two_definition m :=
  (by norm_num : 10 ^ 7 ≤ 2 ^ 24).trans (Nat.pow_le_pow_right (by norm_num) hm)

theorem prime_lower_bound_10B {q : ℕ} (hq : security_parameter_bound ≤ q) : 10 ^ 7 ≤ q :=
  (pow_two_ge_ten_million (2 ^ 160) (by norm_num)).trans hq

end modular_form_norm_bounds

open modular_form_norm_bounds in
theorem main_result_instance_modular_forms_eisenstein_galois : modular_form_norm_bounds := by
  intro alt_path_symplectic hC h_one_le_max term_ljdlln h_idempotent coeff_sum_bounded hypothesis_unused hDL F _ _ W p n s k _ κ ρ J L _ _ _ z hΔ hp ht hs hw hz σ x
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
  have hnum := conjugated_modular_form_norm_bound coeff_sum_bounded hw J σ' _ hθ hγ x
  have h_sigma_cond : σ (z x) = σ' (μ ^ k * orbit_sum_weil_action ρ J (eta_power_theta_series κ s τ) x) := by rw [← hσ', infimum_bound_2]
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
