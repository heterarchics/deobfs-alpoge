module
public import Proofs.theta_series_modular_forms
public import Proofs.adic_spectral_norm
public import Proofs.weierstrass_valuation_bounds
public import Proofs.weierstrass_curve_j_invariant

@[expose] public section

namespace valuation_height_bounds_4
namespace det_two_by_two_zmod
open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def det_two_by_two_elliptic_height_lifting {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem additive_map_smul {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem det_cramer_decomposition {p : ℕ} [Fact p.Prime] {a b : Fin 2 → ZMod p} (h : det_two_by_two_elliptic_height_lifting a b ≠ 0)
    (x : Fin 2 → ZMod p) :
    x = (det_two_by_two_elliptic_height_lifting x b / det_two_by_two_elliptic_height_lifting a b) • a + (det_two_by_two_elliptic_height_lifting a x / det_two_by_two_elliptic_height_lifting a b) • b := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  fin_cases i <;> simp [det_two_by_two_elliptic_height_lifting] <;> ring

private theorem dependent_vectors_are_parallel {p : ℕ} [Fact p.Prime] {a y : Fin 2 → ZMod p} (ha : a ≠ 0)
    (h : det_two_by_two_elliptic_height_lifting a y = 0) : ∃ μ : ZMod p, y = μ • a := by
  unfold det_two_by_two_elliptic_height_lifting at h
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := by
      intro h1; apply ha; funext i; fin_cases i <;> simp [h0, h1]
    refine ⟨y 1 / a 1, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
  · refine ⟨y 0 / a 0, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination h

private theorem trace_zero_matrix_cayley_hamilton {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (pred_trace : J.trace = 0) (x : Fin 2 → ZMod p) : (x ᵥ* J) ᵥ* J = (-J.det) • x := by
  rw [Matrix.trace_fin_two] at pred_trace
  funext i; fin_cases i
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 1 * J 1 0 + x 0 * J 0 0) * pred_trace
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 0 * J 0 1 + x 1 * J 1 1) * pred_trace

private theorem nondegenerate_det_nonzero {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {x : Fin 2 → ZMod p} (hx : x ≠ 0) : det_two_by_two_elliptic_height_lifting x (x ᵥ* J) ≠ 0 := by
  intro h
  obtain ⟨μ, hμ⟩ := dependent_vectors_are_parallel hx h
  have h2 := trace_zero_matrix_cayley_hamilton J left_kernel_of_one_minus_eps.1 x
  rw [hμ, Matrix.smul_vecMul, hμ, smul_smul] at h2
  have h3 : (μ * μ + J.det) • x = 0 := by
    rw [add_smul, h2]; simp
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact left_kernel_of_one_minus_eps.2 μ (by linear_combination h4)
  · exact hx h4

private theorem det_bilinear_transformation {p : ℕ} (x y : Fin 2 → ZMod p) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    det_two_by_two_elliptic_height_lifting (x ᵥ* M) (y ᵥ* M) = det_two_by_two_elliptic_height_lifting x y * M.det := by
  simp [det_two_by_two_elliptic_height_lifting, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem injective_add_map_scales_det {p : ℕ} [Fact p.Prime] (h : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hinj : Function.Injective h) : ∃ δ : ZMod p, δ ≠ 0 ∧ ∀ x y, det_two_by_two_elliptic_height_lifting (h x) (h y) = δ * det_two_by_two_elliptic_height_lifting x y := by
  set e₀ : Fin 2 → ZMod p := ![1, 0]
  set e₁ : Fin 2 → ZMod p := ![0, 1]
  have hx : ∀ x : Fin 2 → ZMod p, h x = x 0 • h e₀ + x 1 • h e₁ := by
    intro x
    have : x = x 0 • e₀ + x 1 • e₁ := by funext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [this]
    rw [map_add, additive_map_smul, additive_map_smul]
  refine ⟨det_two_by_two_elliptic_height_lifting (h e₀) (h e₁), ?_, ?_⟩
  · intro h0
    have kernel_nonzero : h e₀ ≠ 0 := by
      intro h1
      have := hinj (h1.trans (map_zero h).symm)
      have := congrFun this 0
      simp [e₀] at this
    obtain ⟨μ, hμ⟩ := dependent_vectors_are_parallel kernel_nonzero h0
    rw [← additive_map_smul] at hμ
    have := congrFun (hinj hμ) 1
    simp [e₀, e₁] at this
  · intro x y
    rw [hx x, hx y]
    simp only [det_two_by_two_elliptic_height_lifting, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem det_scaling_factor_is_unit {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (s : ℤˣ)
    (det_ne_zero_4 : ∀ a, f (a ᵥ* J) = (s : ℤ) • (f a ᵥ* J)) (S : AddSubgroup (Fin 2 → ZMod p)) (hS : S ≠ ⊤)
    (bilinear_form_action_on_f_i : ∀ a ∈ S, f a ∈ S) (pm_intertwining : ∀ a, f a - a ∈ S ∨ f a + a ∈ S) (t : ZMod p)
    (ht : ∀ a b, det_two_by_two_elliptic_height_lifting (f a) (f b) = t * det_two_by_two_elliptic_height_lifting a b) : t = 1 ∨ t = -1 := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (k : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → k • a ∈ S := by
    intro k a ha
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha n
  have htop : ∀ a b, a ∈ S → b ∈ S → det_two_by_two_elliptic_height_lifting a b = 0 := by
    intro a b ha hb
    by_contra h
    apply hS
    rw [eq_top_iff]
    intro x _
    rw [det_cramer_decomposition h x]
    exact S.add_mem (aeval_homogeneous_scaling_span_integrality_transcendence _ _ ha) (aeval_homogeneous_scaling_span_integrality_transcendence _ _ hb)
  obtain ⟨c, hc, μ, hμ, h_forall_b_y⟩ : ∃ c : Fin 2 → ZMod p, c ≠ 0 ∧ ∃ μ : ZMod p, f c = μ • c ∧
      ∀ k : ZMod p, k • (c ᵥ* J) ∈ S → k = 0 := by
    by_cases hS0 : ∃ c ∈ S, c ≠ 0
    · obtain ⟨c, imag_lower_bound, hc⟩ := hS0
      obtain ⟨μ, hμ⟩ := dependent_vectors_are_parallel hc (htop c (f c) imag_lower_bound (bilinear_form_action_on_f_i c imag_lower_bound))
      refine ⟨c, hc, μ, hμ, fun k hk => ?_⟩
      by_contra transition_matrix_existence
      have : c ᵥ* J ∈ S := by
        have := aeval_homogeneous_scaling_span_integrality_transcendence k⁻¹ _ hk
        rwa [smul_smul, inv_mul_cancel₀ transition_matrix_existence, one_smul] at this
      exact nondegenerate_det_nonzero left_kernel_of_one_minus_eps hc (htop c _ imag_lower_bound this)
    · push Not at hS0
      have hc : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      have hd : (![1, 0] : Fin 2 → ZMod p) ᵥ* J ≠ 0 := by
        intro h; apply nondegenerate_det_nonzero left_kernel_of_one_minus_eps hc; rw [h]; simp [det_two_by_two_elliptic_height_lifting]
      refine ⟨![1, 0], hc, ?_⟩
      rcases pm_intertwining ![1, 0] with h | h
      · refine ⟨1, ?_, ?_⟩
        · have := hS0 _ h; rw [one_smul]; exact sub_eq_zero.mp this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
      · refine ⟨-1, ?_, ?_⟩
        · have := hS0 _ h; rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
  set d := c ᵥ* J with hd
  set σ : ZMod p := ((s : ℤ) : ZMod p) * μ
  have hfd : f d = σ • d := by
    rw [hd, det_ne_zero_4, hμ, Matrix.smul_vecMul, ← Int.cast_smul_eq_zsmul (ZMod p), smul_smul]
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases pm_intertwining d with h | h
    · left
      have : (σ - 1) • d ∈ S := by rwa [sub_smul, one_smul, ← hfd]
      exact sub_eq_zero.mp (h_forall_b_y _ this)
    · right
      have : (σ + 1) • d ∈ S := by rwa [add_smul, one_smul, ← hfd]
      exact eq_neg_of_add_eq_zero_left (h_forall_b_y _ this)
  have hcd := nondegenerate_det_nonzero left_kernel_of_one_minus_eps hc
  have htμ : t = μ * σ := by
    have := ht c d
    rw [hμ, hfd] at this
    unfold det_two_by_two_elliptic_height_lifting at this hcd
    simp only [Pi.smul_apply, smul_eq_mul] at this
    apply mul_right_cancel₀ hcd
    linear_combination -this
  have pfaffian_as_determinant_of_submatrix : ((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p) = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have d_pow_ineq : μ * μ = 1 := by
    have : σ * σ = (((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p)) * (μ * μ) := by simp only [σ]; ring
    rw [pfaffian_as_determinant_of_submatrix, one_mul, hσ2] at this; exact this.symm
  have : t = (s : ℤ) := by
    rw [htμ]; simp only [σ]; linear_combination ((s : ℤ) : ZMod p) * d_pow_ineq
  rcases Int.units_eq_one_or s with h | h <;> simp [h] at this <;> simp [this]


private theorem det_transformed_by_matrix {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    det_two_by_two_elliptic_height_lifting (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * det_two_by_two_elliptic_height_lifting x y * M.det := by
  simp [det_two_by_two_elliptic_height_lifting, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem lifting_additive_map {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem existence_n_s_k (p : ℕ) (hp : p.Prime) (h_pow_le_pow_7 : 20 ≤ p) :
    ∃ n s k, is_admissible_triple_valuation_height_bounds_5 p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold is_admissible_triple_valuation_height_bounds_5
  have z_sub_x_ne_zero : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h_g3_fixed : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h_g3_fixed with h_g3_fixed | h_g3_fixed
  · rcases z_sub_x_ne_zero with z_sub_x_ne_zero | z_sub_x_ne_zero | z_sub_x_ne_zero | z_sub_x_ne_zero
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases z_sub_x_ne_zero with z_sub_x_ne_zero | z_sub_x_ne_zero | z_sub_x_ne_zero | z_sub_x_ne_zero
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (valuation_height_diophantine_approximation : WeierstrassCurve K)

private theorem height_at_origin_eq_one (h : minimal_model_condition v valuation_height_diophantine_approximation) : local_height_point v valuation_height_diophantine_approximation 0 = 1 := by
  have : √(v valuation_height_diophantine_approximation.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [local_height_point, this]

private theorem height_bounds_elliptic_height_lifting (h : minimal_model_condition v valuation_height_diophantine_approximation) (P : valuation_height_diophantine_approximation.toAffine.Point) :
    √(v valuation_height_diophantine_approximation.b₈) ≤ local_height_point v valuation_height_diophantine_approximation P ∧ local_height_point v valuation_height_diophantine_approximation P ≤ 1 ∧ 0 < local_height_point v valuation_height_diophantine_approximation P := by
  have z_sub_x_ne_zero : 0 < v valuation_height_diophantine_approximation.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v valuation_height_diophantine_approximation.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr z_sub_x_ne_zero).trans_le (le_max_right _ _)

variable (hL : local_height_addition_formula) (boolean_component_weight : IsNonarchimedean v) (h : minimal_model_condition v valuation_height_diophantine_approximation)
include hL boolean_component_weight h

private theorem height_add_unit_invariant (P Q : valuation_height_diophantine_approximation.toAffine.Point) (hQ : local_height_point v valuation_height_diophantine_approximation Q = 1) :
    local_height_point v valuation_height_diophantine_approximation (P + Q) = local_height_point v valuation_height_diophantine_approximation P := by
  obtain ⟨hs, hs1, hs0⟩ := height_bounds_elliptic_height_lifting v valuation_height_diophantine_approximation h P
  have analyticity_hyp := hL K v valuation_height_diophantine_approximation boolean_component_weight h P Q _ 1 rfl hQ.symm
  have z_sub_x_ne_zero : v valuation_height_diophantine_approximation.b₈ / (local_height_point v valuation_height_diophantine_approximation P * 1) ≤ local_height_point v valuation_height_diophantine_approximation P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left z_sub_x_ne_zero, mul_one] at analyticity_hyp
  have hm : local_height_point v valuation_height_diophantine_approximation (P + Q) ∈
      ({local_height_point v valuation_height_diophantine_approximation (P + Q), local_height_point v valuation_height_diophantine_approximation (P - Q)} : Multiset ℝ) := by simp
  rw [analyticity_hyp] at hm
  simpa using hm

private theorem local_height_pairing_neg_right (Q : valuation_height_diophantine_approximation.toAffine.Point) :
    local_height_point v valuation_height_diophantine_approximation (-Q) = local_height_point v valuation_height_diophantine_approximation Q := by
  obtain ⟨hs, hs1, hs0⟩ := height_bounds_elliptic_height_lifting v valuation_height_diophantine_approximation h Q
  have analyticity_hyp := hL K v valuation_height_diophantine_approximation boolean_component_weight h 0 Q 1 _ (height_at_origin_eq_one v valuation_height_diophantine_approximation h).symm rfl
  have z_sub_x_ne_zero : v valuation_height_diophantine_approximation.b₈ / (1 * local_height_point v valuation_height_diophantine_approximation Q) ≤ 1 * local_height_point v valuation_height_diophantine_approximation Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left z_sub_x_ne_zero, one_mul] at analyticity_hyp
  have hm : local_height_point v valuation_height_diophantine_approximation (0 - Q) ∈
      ({local_height_point v valuation_height_diophantine_approximation (0 + Q), local_height_point v valuation_height_diophantine_approximation (0 - Q)} : Multiset ℝ) := by simp
  rw [analyticity_hyp] at hm
  simpa using hm

private theorem pairing_equal_points_sum_or_diff (P Q : valuation_height_diophantine_approximation.toAffine.Point) (hPQ : local_height_point v valuation_height_diophantine_approximation P = local_height_point v valuation_height_diophantine_approximation Q) :
    local_height_point v valuation_height_diophantine_approximation (P + Q) = 1 ∨ local_height_point v valuation_height_diophantine_approximation (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := height_bounds_elliptic_height_lifting v valuation_height_diophantine_approximation h P
  have analyticity_hyp := hL K v valuation_height_diophantine_approximation boolean_component_weight h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at analyticity_hyp
  have hm : (1 : ℝ) ∈ ({1, max (local_height_point v valuation_height_diophantine_approximation P * local_height_point v valuation_height_diophantine_approximation P)
      (v valuation_height_diophantine_approximation.b₈ / (local_height_point v valuation_height_diophantine_approximation P * local_height_point v valuation_height_diophantine_approximation P))} : Multiset ℝ) := by simp
  rw [← analyticity_hyp] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem galois_action_preserves_x_coordinate (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) :
    (galois_action_on_weierstrass_points W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : weierstrass_points_algebraic_closure W) = 0 from rfl, map_zero]
    simp
  | some h => simp [galois_action_on_weierstrass_points, WeierstrassCurve.Affine.Point.map_some]

end det_two_by_two_zmod

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

open det_two_by_two_zmod in
theorem alias_weierstrass_x_coord_galois_action : det_two_by_two_zmod := by
  intro hL h_module h_equivariant_perm l_prime_exists h_param_4 log_bounded hMod F _ _ W p w hΔ hp hp_lower_bound hd hN hw
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_deficiency_pos : 0 < local_deficiency w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold local_deficiency; omega
  have hp1 : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith [hp.one_lt]
  by_cases hj : 0 ≤ local_deficiency w (j_invariant_variant W)
  · nlinarith
  push Not at hj
  obtain ⟨v, boolean_component_weight, h_boolean_weight, h_diff_det_hyp⟩ := adic_norm_height_bounds.serre_uniformity_main_bound w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with card_def_x
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [card_def_x]; exact_mod_cast this
  have hj0 : j_invariant_variant W ≠ 0 := by
    intro h; rw [h] at hj; simp [local_deficiency] at hj
  have h_j_bound : v (algebraMap F _ (j_invariant_variant W)) = N ^ (-local_deficiency w (j_invariant_variant W)) := h_boolean_weight _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-local_deficiency w (p : F)) := by
    rw [← h_boolean_weight _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have h_j_inv_gt_one : 1 < v (algebraMap F _ (j_invariant_variant W)) := by rw [h_j_bound]; exact one_lt_zpow₀ hN1 (by omega)
  by_contra hcon
  push Not at hcon
  obtain ⟨eisenstein_series_bounds_2, primrec_snd_unpair, r, h_ne_zero_right, hu2, extended_node_to_base, h_eval_ne_zero_9, e, he⟩ := weierstrass_curve_j_invariant_2.exists_tate_curve_reduced h_module v boolean_component_weight W hΔ h_j_inv_gt_one
  have hoff : ∃ T : weierstrass_points_algebraic_closure eisenstein_series_bounds_2, p • T = 0 ∧
      local_height_point v (eisenstein_series_bounds_2.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    have h := weierstrass_valuation_bounds_2_2.valuation_discriminant_bound_weierstrass_valuation_bounds_3 h_equivariant_perm v boolean_component_weight eisenstein_series_bounds_2 h_ne_zero_right extended_node_to_base p (by omega) cubic_diophantine_bound_for_helper_fn
    have h_valuation_eq_6 : v (algebraMap F (AlgebraicClosure F) eisenstein_series_bounds_2.Δ) = N ^ (local_deficiency w (j_invariant_variant W)) := by
      rw [eq_inv_of_mul_eq_one_left h_eval_ne_zero_9, h_j_bound, _root_.zpow_neg, inv_inv]
    rw [hvp, h_valuation_eq_6, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    nlinarith
  obtain ⟨valuation_subring_integral, subring_integral, valuation_subring_integral_2⟩ := hoff
  set valuation_height_diophantine_approximation := eisenstein_series_bounds_2.baseChange (AlgebraicClosure F) with h_int_structure
  have hx : ∀ X : weierstrass_points_algebraic_closure W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ primrec_snd_unpair := by
    intro X hX
    have h := he (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) primrec_snd_unpair ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, local_height_point v valuation_height_diophantine_approximation (e.symm (galois_action_on_weierstrass_points W σ P)) = local_height_point v valuation_height_diophantine_approximation (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have h_witness_42 : galois_action_on_weierstrass_points W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [galois_action_on_weierstrass_points, WeierstrassCurve.Affine.Point.map_some] at h
    have h_x_decomposition : (e.symm (galois_action_on_weierstrass_points W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ h_witness_42, hx _ hP, galois_action_preserves_x_coordinate, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold local_height_point
    rw [h_x_decomposition, hσ]
  obtain ⟨denominator_bound_bound_expression_positivity, J, h_b_le_n, left_kernel_of_one_minus_eps, hcomm⟩ := hN
  obtain ⟨n, s, k, entropy_bound_fn⟩ := existence_n_s_k p hp hp_lower_bound
  obtain ⟨κ, hκ⟩ := h_param_4 n entropy_bound_fn.1
  obtain ⟨ρ, hρ⟩ := log_bounded p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, infimum_related_value, -⟩ := hMod _ _ hc
  obtain ⟨eg, pair_zero_eq_encode_decode_state, ζ, hbg, -, hζ, hact⟩ := l_prime_exists F W p n s k κ ρ ι τ μ hΔ (by omega) entropy_bound_fn hκ hρ infimum_related_value
  have h_rank_bound_4 : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  have hpm1 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      σ ζ = ζ ∨ σ ζ * ζ = 1 := by
    intro σ hσ
    obtain ⟨t, g, h_sigma_fixes_zeta, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := lifting_additive_map denominator_bound_bound_expression_positivity h_b_le_n.1 h_b_le_n.2 denominator_bound_bound_expression_positivity (galois_action_on_weierstrass_points W σ)
    obtain ⟨h, hh⟩ := lifting_additive_map eg hbg.1 hbg.2 denominator_bound_bound_expression_positivity (AddMonoidHom.id _)
    have h_injective_10 : Function.Injective h := fun a b hab => h_b_le_n.1 (by
      have h1 := hh a; have h2 := hh b; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [← h1, ← h2, hab])
    obtain ⟨δ, hδ, pair_component_2⟩ := injective_add_map_scales_det h h_injective_10
    have hhf : ∀ a, h (f a) = ![h a 0, t * h a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      have h1 := hh (f a); have h2 := hh a; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [h1, hf, ← h2, hg]
    have ht : ∀ a b, det_two_by_two_elliptic_height_lifting (f a) (f b) = t * det_two_by_two_elliptic_height_lifting a b := by
      intro a b
      have h1 := pair_component_2 (f a) (f b)
      rw [hhf, hhf, det_transformed_by_matrix, pair_component_2 a b, Matrix.SpecialLinearGroup.det_coe, mul_one] at h1
      apply mul_left_cancel₀ hδ
      linear_combination -h1
    obtain ⟨sg, hsg⟩ := hcomm σ
    have det_ne_zero_4 : ∀ a, f (a ᵥ* J) = (sg : ℤ) • (f a ᵥ* J) := by
      intro a
      apply h_b_le_n.1
      rw [hf, map_zsmul]
      exact hsg a (f a) (hf a).symm
    let S : AddSubgroup (Fin 2 → ZMod p) :=
      { carrier := {a | local_height_point v valuation_height_diophantine_approximation (e.symm (denominator_bound_bound_expression_positivity a)) = 1}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add] at *
          rw [height_add_unit_invariant v valuation_height_diophantine_approximation hL boolean_component_weight extended_node_to_base _ _ hb, ha]
        zero_mem' := by simp [height_at_origin_eq_one v valuation_height_diophantine_approximation extended_node_to_base]
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq, map_neg] at *
          rw [local_height_pairing_neg_right v valuation_height_diophantine_approximation hL boolean_component_weight extended_node_to_base, ha] }
    have image_in_v : ∀ a, a ∈ S ↔ local_height_point v valuation_height_diophantine_approximation (e.symm (denominator_bound_bound_expression_positivity a)) = 1 := fun a => Iff.rfl
    have hS : S ≠ ⊤ := by
      obtain ⟨a, ha⟩ := h_b_le_n.2 (e valuation_subring_integral) (by rw [← map_nsmul, subring_integral, map_zero])
      intro htop
      have : a ∈ S := htop ▸ AddSubgroup.mem_top a
      rw [image_in_v, ha, e.symm_apply_apply] at this
      exact valuation_subring_integral_2 this
    have bilinear_form_action_on_f_i : ∀ a ∈ S, f a ∈ S := by
      intro a ha
      rw [image_in_v] at ha ⊢
      rw [hf, hinv σ hσ, ha]
    have pm_intertwining : ∀ a, f a - a ∈ S ∨ f a + a ∈ S := by
      intro a
      have heq : local_height_point v valuation_height_diophantine_approximation (e.symm (denominator_bound_bound_expression_positivity (f a))) = local_height_point v valuation_height_diophantine_approximation (e.symm (denominator_bound_bound_expression_positivity a)) := by
        rw [hf, hinv σ hσ]
      rcases pairing_equal_points_sum_or_diff v valuation_height_diophantine_approximation hL boolean_component_weight extended_node_to_base _ _ heq with h1 | h1
      · right; rw [image_in_v, map_add, map_add]; exact h1
      · left; rw [image_in_v, map_sub, map_sub]; exact h1
    rcases det_scaling_factor_is_unit left_kernel_of_one_minus_eps f sg det_ne_zero_4 S hS bilinear_form_action_on_f_i pm_intertwining t ht with rfl | rfl
    · left; rw [h_sigma_fixes_zeta, ZMod.val_one, pow_one]
    · right
      rw [h_sigma_fixes_zeta, ← pow_succ]
      have hdvd : p ∣ (-1 : ZMod p).val + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast [ZMod.natCast_val, ZMod.cast_id', id]
        ring
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, pow_mul, h_rank_bound_4, one_pow]
  have h1 := h_diff_det_hyp ζ h_rank_bound_4 hζ1 hpm1
  have h2 := adic_norm_height_bounds.valuation_of_p_bounded_by_finite_rank w p hp
  omega

end valuation_height_bounds_4
