module
public import Proofs.torsion_x_shift_bound

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

private lemma nonarchimedean_mul_close_approx {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (boolean_component_weight : IsNonarchimedean v) {a b c d : L} (ha : v a ≤ 1) (hd : v d ≤ 1)
    (hab : v (a - b) < 1) (hcd : v (c - d) < 1) : v (a * c - b * d) < 1 := by
  have h1 : v (a * (c - d)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) ha) hcd
  have h2 : v ((a - b) * d) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) hd) hab
  have h : a * c - b * d = a * (c - d) + (a - b) * d := by ring
  rw [h]
  exact lt_of_le_of_lt (boolean_component_weight _ _) (max_lt h1 h2)

private lemma nonarchimedean_close_implies_bounded {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (boolean_component_weight : IsNonarchimedean v) {a b : L} (hb : v b ≤ 1) (hab : v (a - b) < 1) : v a ≤ 1 := by
  have h : a = (a - b) + b := by ring
  rw [h]
  exact (boolean_component_weight _ _).trans (max_le hab.le hb)

private lemma iterate_galois_close {F L : Type} [Field F] [Field L] [Algebra F L]
    {v : AbsoluteValue L ℝ} (boolean_component_weight : IsNonarchimedean v) {σ : L ≃ₐ[F] L}
    (hσ : ∀ x, v x ≤ 1 → v (σ x - x) < 1) (n : ℕ) :
    ∀ x, v x ≤ 1 → v ((σ ^ n) x - x) < 1 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h1 := hσ x hx
    have h2 : v (σ x) ≤ 1 := nonarchimedean_close_implies_bounded boolean_component_weight hx h1
    rw [pow_succ, AlgEquiv.mul_apply]
    have h : (σ ^ n) (σ x) - x = ((σ ^ n) (σ x) - σ x) + (σ x - x) := by ring
    rw [h]
    exact lt_of_le_of_lt (boolean_component_weight _ _) (max_lt (ih _ h2) h1)

private lemma nonarchimedean_prod_close {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (boolean_component_weight : IsNonarchimedean v) {f : ℕ → L} {b : L} (hb : v b ≤ 1)
    (hf : ∀ j, v (f j - b) < 1) (n : ℕ) :
    v (∏ j ∈ Finset.range n, f j - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have number_field_height_bound_main : v (b ^ n) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ (v.nonneg _) hb
    exact nonarchimedean_mul_close_approx boolean_component_weight (nonarchimedean_close_implies_bounded boolean_component_weight number_field_height_bound_main ih) hb ih (hf n)

open scoped Classical in
private lemma galois_action_preserves_x_coordinate {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) :
    (galois_action_on_weierstrass_points W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some x y h => rfl

open scoped Classical in
private lemma galois_iterate_scalar_multiple_x_coord {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) (c : ℤ)
    (hP : galois_action_on_weierstrass_points W σ P = c • P) (n : ℕ) :
    ((c ^ n) • P).xRep 0 = (σ ^ n) (P.xRep 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (c ^ (n + 1)) • P = galois_action_on_weierstrass_points W σ ((c ^ n) • P) := by
      rw [map_zsmul, hP, smul_smul, ← pow_succ]
    rw [h, galois_action_preserves_x_coordinate, ih, pow_succ', AlgEquiv.mul_apply]

open scoped Classical in
theorem x_shift_galois_scalaring_bound : x_shift_galois_scalaring := by
  intro F _ _ W v δ p σ P c boolean_component_weight hΔ _ _ _ hδ hσ hP hX
  set W' := W.baseChange (AlgebraicClosure F) with hW'
  have delta_ne_zero_5 : W'.Δ = algebraMap F _ W.Δ := by simp [W', WeierstrassCurve.baseChange]
  have hb₂ : W'.b₂ = algebraMap F _ W.b₂ := by simp [W', WeierstrassCurve.baseChange]
  have h_delta_pow_ne_zero : δ ^ 12 ≠ 0 := by
    rw [hδ, delta_ne_zero_5]
    exact (map_ne_zero _).mpr hΔ
  have h_delta_nonneg : δ ^ 2 ≠ 0 := by
    intro h0
    apply h_delta_pow_ne_zero
    rw [show 12 = 2 * 6 by norm_num, pow_mul, h0, zero_pow (by norm_num)]
  set η := σ (δ ^ 2) / δ ^ 2 with eta_def
  have sigma_pow_delta_sq : ∀ n : ℕ, (σ ^ n) (δ ^ 2) = (∏ j ∈ Finset.range n, (σ ^ j) η) * δ ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, show σ (δ ^ 2) = η * δ ^ 2 from
        (div_mul_cancel₀ _ h_delta_nonneg).symm, map_mul, ih, Finset.prod_range_succ]
      ring
  have hfix : σ (δ ^ 12) = δ ^ 12 := by rw [hδ, delta_ne_zero_5, AlgEquiv.commutes]
  have eta_pow_six : η ^ 6 = 1 := by
    rw [eta_def, div_pow, ← map_pow, ← pow_mul, show 2 * 6 = 12 from rfl, hfix, div_self h_delta_pow_ne_zero]
  have hη : v η ≤ 1 := by
    have h : v η ^ 6 = 1 := by rw [← map_pow, eta_pow_six, map_one]
    exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) (by norm_num)).mp h).le
  have hu : v (∏ j ∈ Finset.range 6, (σ ^ j) η - 1) < 1 := by
    have h := nonarchimedean_prod_close boolean_component_weight hη (fun j ↦ iterate_galois_close boolean_component_weight hσ j η hη) 6
    rwa [eta_pow_six] at h
  have hN : (σ ^ 6) (36 * P.xRep 0 + 3 * W'.b₂) =
      36 * ((c ^ 6) • P).xRep 0 + 3 * W'.b₂ := by
    rw [galois_iterate_scalar_multiple_x_coord W σ P c hP 6, hb₂, map_add, map_mul, map_mul, AlgEquiv.commutes,
      map_ofNat, map_ofNat]
  have sigma_delta_sq_ne_zero : (σ ^ 6) (δ ^ 2) ≠ 0 := (map_ne_zero _).mpr h_delta_nonneg
  have h_entropy_subadd : x_shift_by_delta W' δ ((c ^ 6) • P) =
      (σ ^ 6) (x_shift_by_delta W' δ P) * ∏ j ∈ Finset.range 6, (σ ^ j) η := by
    rw [show ∏ j ∈ Finset.range 6, (σ ^ j) η = (σ ^ 6) (δ ^ 2) / δ ^ 2 by
      rw [sigma_pow_delta_sq, mul_div_cancel_right₀ _ h_delta_nonneg]]
    simp only [x_shift_by_delta]
    rw [map_div₀, hN]
    field_simp
  rw [h_entropy_subadd]
  have h_inverse_ext := iterate_galois_close boolean_component_weight hσ 6 _ hX
  have h := nonarchimedean_mul_close_approx boolean_component_weight (nonarchimedean_close_implies_bounded boolean_component_weight hX h_inverse_ext) (by simp) h_inverse_ext hu
  simpa using h

end valuation_height_bounds_4
