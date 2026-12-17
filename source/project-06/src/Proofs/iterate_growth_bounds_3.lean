module
public import Proofs.teichmuller_lift_construction
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.height_bound_assembly
open Fintype (card)

private theorem ball_radius_monotone {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem small_nonzero_not_divisible_by_p {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) : ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

private theorem lower_bounds_on_x {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans (hG.billion_le_triple_iterate b)

private theorem lift_linear_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b g ρ s m : ℕ} (hg : g ≤ G^[3] b) (hρ : ρ ≤ G^[3] b)
    (hs : s ≤ G^[3] b) (hm : m ≤ G^[3] b) :
    100 * m * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s ≤ G^[7] b := by
  have x₁ : 100 * m ≤ G^[4] b := hG.entropy_subadditive (lower_bounds_on_x hG (by norm_num)) hm
  have x₂ : (ρ + 1) * g ^ s ≤ G^[5] b :=
    hG.entropy_subadditive (hG.c_plus_8_le_C hρ (lower_bounds_on_x hG (by norm_num))) (hG.two_pow_q_le_C hg hs)
  have x₃ : 2000 * g * s ^ 3 ≤ G^[5] b :=
    hG.entropy_subadditive (hG.entropy_subadditive (lower_bounds_on_x hG (by norm_num)) hg) (hG.two_pow_q_le_C hs (lower_bounds_on_x hG (by norm_num)))
  exact hG.entropy_subadditive (hG.entropy_subadditive (hG.up x₁ (by norm_num)) x₂) (hG.two_pow_q_le_C x₃ (hG.up hs (by norm_num)))

private theorem iterate_bound_cubic {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b g s c : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) : 27 * g * s ^ 2 * (4 * c) ≤ G^[10] b :=
  hG.entropy_subadditive (hG.entropy_subadditive (hG.entropy_subadditive (hG.up (lower_bounds_on_x hG (by norm_num)) (by norm_num)) (hG.up hg (by norm_num)))
    (hG.two_pow_q_le_C (hG.up hs (by norm_num)) (hG.up (lower_bounds_on_x hG (by norm_num)) (by norm_num))))
    (hG.up (hG.entropy_subadditive (hG.up (lower_bounds_on_x hG (by norm_num)) (by norm_num)) hc) (by norm_num))

private theorem power_bound_U_sixty {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b g s c l : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) (hl : l ≤ G^[3] b) :
    2 ^ l + 1 + (2 ^ l * s * (l + 4 * c) + 4 * c) + max (s * (l + 4 * c + 1))
      (max (27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c)) (2 * 2 ^ l)) ≤ G^[14] b := by
  have e : 2 ^ l ≤ G^[4] b := hG.bound_power_of_two hl
  have h_c_2 : 4 * c ≤ G^[8] b := hG.entropy_subadditive (hG.up (lower_bounds_on_x hG (by norm_num)) (by norm_num)) hc
  have n : 2 ^ l + 1 ≤ G^[5] b := hG.c_plus_8_le_C e (hG.up (lower_bounds_on_x hG (by norm_num)) (by norm_num))
  have lc : l + 4 * c ≤ G^[9] b := hG.c_plus_8_le_C (hG.up hl (by norm_num)) h_c_2
  have w : 2 ^ l * s * (l + 4 * c) + 4 * c ≤ G^[11] b :=
    hG.c_plus_8_le_C (hG.entropy_subadditive (hG.up (hG.entropy_subadditive e (hG.up hs (by norm_num))) (by norm_num)) lc) (hG.up h_c_2 (by norm_num))
  have k₁ : s * (l + 4 * c + 1) ≤ G^[11] b :=
    hG.entropy_subadditive (hG.up hs (by norm_num)) (hG.c_plus_8_le_C lc (hG.up (lower_bounds_on_x hG (by norm_num)) (by norm_num)))
  have k₂ : 27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c) ≤ G^[13] b :=
    hG.c_plus_8_le_C (hG.up (iterate_bound_cubic hG hg hs hc) (by norm_num))
      (hG.entropy_subadditive (hG.up (lower_bounds_on_x hG (by norm_num)) (by norm_num)) w)
  have k₃ : 2 * 2 ^ l ≤ G^[5] b := hG.entropy_subadditive (hG.up (lower_bounds_on_x hG (by norm_num)) (by norm_num)) e
  exact hG.c_plus_8_le_C (hG.up (hG.c_plus_8_le_C (hG.up n (by norm_num)) w) (by norm_num))
    (max_le (hG.up k₁ (by norm_num)) (max_le k₂ (hG.up k₃ (by norm_num))))

theorem main_growth_result_teichmuller_lift_construction : conditional_lift_preserves_property_b_teichmuller_lift_construction_2 := by
  intro hom loc G G' hL univ γ Φ B _ _ _ s 𝓜 g₀ hs hB
  classical
  have hG := hL.1
  obtain ⟨g, ρ, w_rho_exists, hU⟩ := univ γ Φ B s 𝓜 g₀ hB
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c' = 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s := ⟨_, rfl⟩
  have norm_inv_two_complex_le_one : 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' := by
    rw [hc']; exact Nat.lt_two_pow_self
  have hsB : s + card B ≤ g₀ := by have := hB.1; omega
  have atoms : ∀ b, g₀ ≤ b → g ≤ G^[3] b ∧ s ≤ G^[3] b ∧ c' ≤ G^[7] b := by
    intro b hb
    have approx_comap_prop : G^[1] g₀ ≤ G^[3] b := hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) hb
    have hg : g ≤ G^[3] b := (le_trans (Nat.le_add_right _ _) w_rho_exists).trans approx_comap_prop
    have hs' : s ≤ G^[3] b := (by omega : s ≤ b).trans (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 3 b)
    refine ⟨hg, hs', ?_⟩
    rw [hc']
    exact lift_linear_bound hG hg ((le_trans (Nat.le_add_left _ _) w_rho_exists).trans approx_comap_prop) hs'
      ((by omega : card B ≤ b).trans (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 3 b))
  refine ⟨27 * g * s ^ 2 * (4 * c'), 4 * c', ?_, fun l => ?_⟩
  · obtain ⟨hg, hs', hc⟩ := atoms g₀ le_rfl
    exact hL.le (hG.c_plus_8_le_C (iterate_bound_cubic hG hg hs' hc)
      (hG.up (hG.entropy_subadditive (hG.up (lower_bounds_on_x hG (by norm_num)) (by norm_num)) hc) (by norm_num))) (by norm_num)
  obtain ⟨hg, hs', hc⟩ := atoms (g₀ + l) (Nat.le_add_right _ _)
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * c') + 4 * c',
    max (s * (l + 4 * c' + 1))
      (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)),
    hL.le (power_bound_U_sixty hG hg hs' hc ((Nat.le_add_left _ _).trans (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 3 _))) (by norm_num),
    Nat.succ_pos _, fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have lt_max_right := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, algebraic_closure_witness, h_alg_closure, M, hM⟩ := hU I hI (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) c hc
  obtain ⟨Q, h_log_height_nonneg_2, hq_exists, hQ⟩ :=
    loc p (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 𝒜 Φ B s g ρ l c' M (RingHom.id _) hs hp2 norm_inv_two_complex_le_one
  have hR : ((27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * c' + 1))
        (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)) : ℕ) : ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, h_log_height_nonneg_2, ball_radius_monotone hq_exists (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g ρ M hM l (2 ^ l) (27 * g * s ^ 2 * (4 * c'))
    (4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, h_has_fderiv, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, ball_radius_monotone h_has_fderiv hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := small_nonzero_not_divisible_by_p hi (lt_of_le_of_lt (hA i) lt_max_right)
    obtain ⟨R, h_has_fderiv, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, ball_radius_monotone h_has_fderiv hR, hF⟩
  · obtain ⟨R, h_has_fderiv, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, ball_radius_monotone h_has_fderiv hR, hF⟩

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
