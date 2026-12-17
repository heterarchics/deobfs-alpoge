module
public import Proofs.quadratic_field_height_bounds_5

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open valuation_height_bounds_3.collinear_cospherical_decomposition

variable {K : Type} [Field K]

private lemma cross_ratio_difference {a b c z w : K} (hab : a ≠ b) (hz : z ≠ c) (hw : w ≠ c) :
    row_update_pair a b c z - row_update_pair a b c w =
      (a - c) * (b - c) / (a - b) * (z - w) / ((z - c) * (w - c)) := by
  have h₁ : a - b ≠ 0 := sub_ne_zero.2 hab
  have h₂ : z - c ≠ 0 := sub_ne_zero.2 hz
  have h₃ : w - c ≠ 0 := sub_ne_zero.2 hw
  unfold row_update_pair
  field_simp
  ring

private lemma cross_ratio_injective {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Set.InjOn (row_update_pair a b c) {c}ᶜ := by
  intro z hz w hw h
  rw [Set.mem_compl_singleton_iff] at hz hw
  have key := cross_ratio_difference hab hz hw
  rw [h, sub_self, eq_comm] at key
  simpa [sub_eq_zero, hab, hac, hbc, hz, hw] using key

private lemma cross_ratio_m_bius_invariance {a b c a' b' c' z : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : a' ≠ c) (hb' : b' ≠ c) (hc' : c' ≠ c) (hz : z ≠ c) :
    row_update_pair (row_update_pair a b c a') (row_update_pair a b c b') (row_update_pair a b c c') (row_update_pair a b c z) =
      row_update_pair a' b' c' z := by
  rcases eq_or_ne a' b' with rfl | hab'
  · simp only [row_update_pair.eq_1 (row_update_pair a b c a'), row_update_pair.eq_1 a', sub_self, zero_mul, div_zero]
  rcases eq_or_ne z c' with rfl | reverse_direction
  · simp only [row_update_pair.eq_1 (row_update_pair a b c a'), row_update_pair.eq_1 a', sub_self, mul_zero, div_zero]
  rw [row_update_pair.eq_1 (row_update_pair a b c a'), row_update_pair.eq_1 a', cross_ratio_difference hab ha' hc',
    cross_ratio_difference hab hz hb', cross_ratio_difference hab ha' hb', cross_ratio_difference hab hz hc']
  have := sub_ne_zero.2 hab
  have := sub_ne_zero.2 hac
  have := sub_ne_zero.2 hbc
  have := sub_ne_zero.2 ha'
  have := sub_ne_zero.2 hb'
  have := sub_ne_zero.2 hc'
  have := sub_ne_zero.2 hz
  have := sub_ne_zero.2 hab'
  have := sub_ne_zero.2 reverse_direction
  field_simp

private lemma cross_ratio_preserves_galois_invariant_set [NumberField K] (σ : K ≃ₐ[ℚ] K) {S : Set K} {a b c : K} (hab : a ≠ b)
    (hS : is_square_conjugate_pair σ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    is_square_conjugate_pair σ (row_update_pair a b c '' (S \ {c})) := by
  rintro _ ⟨z, ⟨h_witness_4, hz⟩, rfl⟩ _ ⟨w, ⟨w_in_s, hw⟩, rfl⟩
  obtain ⟨p, hp⟩ := hS a ha c hc
  obtain ⟨q, hq⟩ := hS b hb c hc
  obtain ⟨r, hr⟩ := hS a ha b hb
  obtain ⟨s, hs⟩ := hS z h_witness_4 w w_in_s
  obtain ⟨t, ht⟩ := hS z h_witness_4 c hc
  obtain ⟨u, hu⟩ := hS w w_in_s c hc
  refine ⟨p * q * s / (r * t * u), ?_⟩
  rw [cross_ratio_difference hab hz hw]
  simp only [map_div₀, map_mul]
  calc _ = (a - c) * σ (a - c) * ((b - c) * σ (b - c)) * ((z - w) * σ (z - w)) /
        ((a - b) * σ (a - b) * ((z - c) * σ (z - c)) * ((w - c) * σ (w - c))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [hp, hq, hr, hs, ht, hu]; push_cast; ring

private lemma bilinear_substitution_expansion {α α' b c b' c' z w x x' A B C D : K}
    (hx : x = α * (z - b) / (z - c)) (hx' : x' = α' * (w - b') / (w - c')) (hz : z ≠ c)
    (hw : w ≠ c') :
    (z - c) * (w - c') * (A * x * x' + B * x + C * x' + D) =
      (A * α * α' + B * α + C * α' + D) * z * w +
        -(A * α * α' * b' + B * α * c' + C * α' * b' + D * c') * z +
        -(A * α * α' * b + B * α * b + C * α' * c + D * c) * w +
        (A * α * α' * b * b' + B * α * b * c' + C * α' * c * b' + D * c * c') := by
  have := sub_ne_zero.2 hz
  have := sub_ne_zero.2 hw
  subst hx hx'
  field_simp
  ring

private lemma bilinear_coefficients_vanish {α α' b c b' c' A B C D : K} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hbc : b ≠ c) (hbc' : b' ≠ c') (h₁ : A * α * α' + B * α + C * α' + D = 0)
    (h₂ : A * α * α' * b' + B * α * c' + C * α' * b' + D * c' = 0)
    (h₃ : A * α * α' * b + B * α * b + C * α' * c + D * c = 0)
    (h₄ : A * α * α' * b * b' + B * α * b * c' + C * α' * c * b' + D * c * c' = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hcb := sub_ne_zero.2 hbc.symm
  have h_coeff_bound_22 := sub_ne_zero.2 hbc'.symm
  have hA : A * (α * α' * (c - b) * (c' - b')) = 0 := by
    linear_combination (c * c') * h₁ - c * h₂ - c' * h₃ + h₄
  have hB : B * (α * (c - b) * (b' - c')) = 0 := by
    linear_combination (c * b') * h₁ - c * h₂ - b' * h₃ + h₄
  have hC : C * (α' * (b - c) * (c' - b')) = 0 := by
    linear_combination (b * c') * h₁ - b * h₂ - c' * h₃ + h₄
  have hD : D * ((b - c) * (b' - c')) = 0 := by
    linear_combination (b * b') * h₁ - b * h₂ - b' * h₃ + h₄
  have sub_ne_zero_2 := sub_ne_zero.2 hbc
  have sub_ne_zero_4 := sub_ne_zero.2 hbc'
  refine ⟨(mul_eq_zero.1 hA).resolve_right ?_, (mul_eq_zero.1 hB).resolve_right ?_,
    (mul_eq_zero.1 hC).resolve_right ?_, (mul_eq_zero.1 hD).resolve_right ?_⟩ <;>
    simp [*]

private lemma cross_ratio_preserves_galois_invariant_set_level_n [NumberField K] (σ : K ≃ₐ[ℚ] K) {S : Set K} {a b c : K} {n : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hS : bounded_quadratic_roots σ S n) :
    bounded_quadratic_roots σ (row_update_pair a b c '' (S \ {c})) n := by
  intro A B C D kernel_nonzero
  obtain ⟨α, hα⟩ : ∃ α, α = (a - c) / (a - b) := ⟨_, rfl⟩
  have hα₀ : α ≠ 0 := hα ▸ div_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hab)
  have hφ (z : K) : row_update_pair a b c z = α * (z - b) / (z - c) := by
    rw [hα, row_update_pair, div_mul_eq_mul_div, div_div]
  have h_sigma_row_update (z : K) : σ (row_update_pair a b c z) = σ α * (σ z - σ b) / (σ z - σ c) := by
    rw [hφ, map_div₀, map_mul, map_sub, map_sub]
  refine le_trans ?_ (hS (A * α * σ α + B * α + C * σ α + D)
    (-(A * α * σ α * σ b + B * α * σ c + C * σ α * σ b + D * σ c))
    (-(A * α * σ α * b + B * α * b + C * σ α * c + D * c))
    (A * α * σ α * b * σ b + B * α * b * σ c + C * σ α * c * σ b + D * c * σ c) ?_)
  · refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (row_update_pair a b c) _)
    rintro _ ⟨⟨z, ⟨h_witness_4, hz⟩, rfl⟩, hy⟩
    refine ⟨z, ⟨h_witness_4, ?_⟩, rfl⟩
    rw [← bilinear_substitution_expansion (hφ z) (h_sigma_row_update z) hz (σ.injective.ne hz), hy, mul_zero]
  · intro h₀
    simp only [Prod.mk.injEq, neg_eq_zero] at h₀
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h₀
    obtain ⟨rfl, rfl, rfl, rfl⟩ := bilinear_coefficients_vanish hα₀ ((map_ne_zero σ).2 hα₀) hbc
      (σ.injective.ne hbc) h₁ h₂ h₃ h₄
    exact kernel_nonzero rfl

theorem main_result_88 : mobius_transform_preserves_structure := by
  intro K _ _ σ S a b c hab hac hbc
  exact ⟨cross_ratio_injective hab hac hbc,
    fun _ _ _ _ ha' hb' hc' hz => cross_ratio_m_bius_invariance hab hac hbc ha' hb' hc' hz,
    fun ha hb hc hS => cross_ratio_preserves_galois_invariant_set σ hab hS ha hb hc,
    fun _ h => cross_ratio_preserves_galois_invariant_set_level_n σ hab hac hbc h⟩

end valuation_height_bounds_3.quadratic_field_height_bounds
