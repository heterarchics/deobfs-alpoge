module
public import Proofs.polynomial_growth_bound
public import Proofs.matrix_vector_lower_bound
public import Proofs.gaussian_theta_transformations_10
public import Proofs.galois_finite_orbits
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private theorem degree_bound_preserved_under_projection {M d : ℕ} {G F : localized_ring_gaussian_theta_transformations g} (hG : G ∈ generated_subalgebra_closure g M)
    (Γ : automorphism_data_structure g M) (hΓ : Γ.comap_alg_hom G = F) (hF : is_polynomial_of_degree d F) : is_polynomial_of_degree d G := by
  obtain ⟨D, H, hH, rfl⟩ := existence_of_degree_bound_gaussian_theta_transformations g M G hG
  set H' : ℕ → localized_ring_gaussian_theta_transformations g := fun e => if e < D then H e else 0 with h_apply_14
  have poly_degree_h : ∀ e, is_polynomial_of_degree e (H' e) := fun e => by
    by_cases he : e < D
    · simpa [h_apply_14, he] using (hH e).2
    · simpa [h_apply_14, he] using zero_element_has_degree_zero_in_localized_ring (g := g) e
  have hsum : ∑ e ∈ Finset.range D, H e = ∑ e ∈ Finset.range (max D (d + 1)), H' e := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left D (d + 1)),
      Finset.sum_eq_zero (s := Finset.Ico D _) fun e he => by
        simp [h_apply_14, not_lt.2 (Finset.mem_Ico.1 he).1], add_zero]
    exact Finset.sum_congr rfl fun e he => by simp [h_apply_14, Finset.mem_range.1 he]
  set K : ℕ → localized_ring_gaussian_theta_transformations g := fun e => Γ.comap_alg_hom (H' e) + (-1 : ℂ) • (if e = d then F else 0) with hK
  have hKf : ∀ e, is_polynomial_of_degree e (K e) := fun e => by
    refine (Γ.preserves_degree_bound (poly_degree_h e)).add (is_polynomial_of_degree.smul ?_ _)
    split_ifs with h
    · subst h
      exact hF
    · exact zero_element_has_degree_zero_in_localized_ring e
  have h_sum_log_factorial : ∑ e ∈ Finset.range (max D (d + 1)), K e = 0 := by
    have hd : d ∈ Finset.range (max D (d + 1)) := Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))
    simp only [hK, Finset.sum_add_distrib, ← map_sum, ← hsum, hΓ, neg_one_smul]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp [hd]
  have hK0 := sum_zero_implies_each_zero hKf h_sum_log_factorial
  rw [hsum, Finset.sum_eq_single d]
  · exact poly_degree_h d
  · intro e he hed
    apply Γ.action_injective
    have h0 := hK0 e (Finset.mem_range.1 he)
    simpa [hK, hed] using h0
  · intro hd
    exact absurd (Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))) hd

private theorem norm_bound_by_degree {M d : ℕ} {G : localized_ring_gaussian_theta_transformations g} (hG : G ∈ rational_adjoin_subalgebra g M)
    (hd : is_polynomial_of_degree d G) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : invertible_matrix_opens g,
      positive_definite_imaginary_bound c (matrix_from_extended_function y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d := by
  obtain ⟨C, D, hC⟩ := polynomial_growth_bound_exists hG hc
  obtain ⟨f, hf⟩ := hd
  refine ⟨max C 0 * 2 ^ D, by positivity, fun y hy => ?_⟩
  obtain ⟨z, h_z_exists, coordinate_satisfies_H⟩ := extend_invertible_matrix hy.1 1
  have h1 := hC z (h_z_exists ▸ hy)
  rw [hf z, coordinate_satisfies_H, h_z_exists, one_pow, one_mul, norm_one] at h1
  rw [hf y, norm_mul, norm_pow, mul_comm]
  gcongr
  calc ‖f (matrix_from_extended_function y.1)‖ ≤ C * (1 + 1) ^ D := h1
    _ ≤ max C 0 * 2 ^ D := by
      norm_num

theorem norm_bound_from_family {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    ∀ (d : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ generated_subalgebra_closure g M → is_polynomial_of_degree d F →
      ∃ C : ℝ, ∀ x : invertible_matrix_opens g, ‖F.1 x‖ ≤ C * ‖fun a => (theta_series_with_characteristic M a).1 x‖ ^ d := by
  have hc := hL.good_pair_c_positive
  have hM := hL.to_nat_primrec
  have hA := hL.prop_gives_prop_M
  intro d F hF h_exists_f_2
  set c₀ : ℝ := 1 / 2 with c_zero
  have hc₀ : 0 < c₀ := by norm_num [c_zero]
  obtain ⟨S, hSR, hS⟩ := galois_finite_orbit_existence hF
  have hK : ∀ G ∈ S, ∃ K : ℝ, 0 ≤ K ∧ (is_polynomial_of_degree d G → ∀ y : invertible_matrix_opens g,
      positive_definite_imaginary_bound c (matrix_from_extended_function y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d) := by
    intro G hG
    by_cases hd : is_polynomial_of_degree d G
    · obtain ⟨K, hK0, hK⟩ :=
        norm_bound_by_degree (subalgebra_contains_target g M (hSR G hG)) hd hc
      exact ⟨K, hK0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h => absurd h hd⟩
  choose K hK0 hK using hK
  have sum_abs_nonneg : 0 ≤ ∑ G ∈ S.attach, K G.1 G.2 := Finset.sum_nonneg fun G _ => hK0 G.1 G.2
  refine ⟨(∑ G ∈ S.attach, K G.1 G.2) * c₀⁻¹ ^ d, fun x => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hL.good_pair_subproperty le_rfl (matrix_from_extended_function x.1) x.2
  obtain ⟨G, h_log_height_7, h_option_equiv_eq⟩ := hS Γ
  have h_log_height_bound_17 := degree_bound_preserved_under_projection (hSR G h_log_height_7) Γ h_option_equiv_eq h_exists_f_2
  let x' : invertible_matrix_opens g := ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  have hx' : matrix_from_extended_function x'.1 = Γ.act (matrix_from_extended_function x.1) := Γ.matrix_commutes x
  have h_nonzero_9 : F.1 x = G.1 x' := by
    rw [← h_option_equiv_eq]
    rfl
  have hb := hK G h_log_height_7 h_log_height_bound_17 x' (hx' ▸ hΓ)
  obtain ⟨a, ha⟩ := matrix_vector_lower_bound hM hA _ hΓ
  have hn : ‖fun a => (theta_series_with_characteristic M a).1 x'‖ = ‖fun a => (theta_series_with_characteristic M a).1 x‖ := Γ.norm_invariance_under_map x
  have hκ : ‖x'.1 none‖ ≤ c₀⁻¹ * ‖fun a => (theta_series_with_characteristic M a).1 x‖ := by
    have h1 : ‖(theta_series_with_characteristic M a).1 x'‖ ≤ ‖fun a => (theta_series_with_characteristic M a).1 x'‖ :=
      norm_le_pi_norm (fun a => (theta_series_with_characteristic M a).1 x') a
    rw [eval_of_single_coefficient, norm_mul, hx', hn] at h1
    rw [le_inv_mul_iff₀ hc₀]
    calc c₀ * ‖x'.1 none‖ ≤ ‖theta_series_zero_linear_term M (Γ.act (matrix_from_extended_function x.1)) a‖ * ‖x'.1 none‖ := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact h1
  have hKG : K G h_log_height_7 ≤ ∑ G ∈ S.attach, K G.1 G.2 :=
    Finset.single_le_sum (f := fun G : S => K G.1 G.2) (fun G _ => hK0 G.1 G.2) (Finset.mem_attach S ⟨G, h_log_height_7⟩)
  rw [h_nonzero_9]
  calc ‖G.1 x'‖ ≤ K G h_log_height_7 * ‖x'.1 none‖ ^ d := hb
    _ ≤ (∑ G ∈ S.attach, K G.1 G.2) * (c₀⁻¹ * ‖fun a => (theta_series_with_characteristic M a).1 x‖) ^ d := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

theorem norm_bound_eventually (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∀ (d : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ generated_subalgebra_closure g M → is_polynomial_of_degree d F →
      ∃ C : ℝ, ∀ x : invertible_matrix_opens g, ‖F.1 x‖ ≤ C * ‖fun a => (theta_series_with_characteristic M a).1 x‖ ^ d := by
  obtain ⟨c, M₀, h_continuous_bound⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M m_le_m_sq hM h4 => norm_bound_from_family (h_continuous_bound M m_le_m_sq hM h4)⟩

end bounded_height_framework_2.gaussian_theta_transformations
