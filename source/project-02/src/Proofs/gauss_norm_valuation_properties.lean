import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val.valuation_gauss_norm_basic

open Module reduced_basis_valuation IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem val_mul_pow_succ (v : k → ℝ) (hm : ∀ a a', v (a * a') = v a * v a') (a : k) (n : ℕ) :
    v (a ^ (n + 1)) = v a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hm, ih]; ring

theorem val_scalar_transcendental (X : Frame k K) (hx : Transcendental k X.x) (ψ : K) (c : k)
    (h1 : trace_via_adjoin_simple X ψ) (h2 : trace_via_adjoin_simple X (c • ψ)) : sqrt_eight_lambda_eta X (c • ψ) = C c * sqrt_eight_lambda_eta X ψ := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k X.x) : k[X] → k⟮X.x⟯) := by
    intro p q hpq
    have h := congrArg (algebraMap k⟮X.x⟯ K) hpq
    rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at h
    exact (transcendental_iff_injective.mp hx) h
  apply hinj
  rw [h2, map_mul, aeval_C, h1, LinearMap.map_smul_of_tower, Algebra.smul_def]

theorem gauss_norm_constant_factor (v : k → ℝ) (frame_derivative_formula : ∀ a, 0 ≤ v a) (hm : ∀ a a', v (a * a') = v a * v a')
    (a : k) (p : k[X]) (c : k) (ρ : ℝ) : val_ev_dominated_by_const v (C a * p) c ρ = v a * val_ev_dominated_by_const v p c ρ := by
  unfold val_ev_dominated_by_const
  rw [Real.mul_iSup_of_nonneg (frame_derivative_formula a)]
  congr 1
  ext j
  rw [← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, hm, mul_assoc]

theorem gauss_val_nonneg (v : k → ℝ) (frame_derivative_formula : ∀ a, 0 ≤ v a) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ val_ev_dominated_by_const v p c ρ :=
  Real.iSup_nonneg fun j => mul_nonneg (frame_derivative_formula _) (pow_nonneg hρ j)

end bounded_height_framework.scheme_height_bounds.Val.valuation_gauss_norm_basic

namespace bounded_height_framework.scheme_height_bounds.Val

open Module reduced_basis_valuation IntermediateField Polynomial valuation_gauss_norm_basic
open scoped NNReal Classical

theorem opaque_main_theorem_diophantine_complexity_bounds : preserves_multisorted_complexity_diophantine_complexity_bounds := by
  intro hO hF k K _ _ _ _ X s b hb v frame_derivative_formula _ hm w φ hφ a
  have hx : Transcendental k X.x := (hO k K X s b hb).1
  have hfac : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ →
      (0 ≤ ⨆ i : Fin (degree_2 X), val_ev_dominated_by_const v (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) ∧
      (⨆ i : Fin (degree_2 X), val_ev_dominated_by_const v (sqrt_eight_lambda_eta X ((a • φ * minimal_poly_product X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) =
        v a * ⨆ i : Fin (degree_2 X), val_ev_dominated_by_const v (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ)) := by
    intro c ρ hρ
    refine ⟨Real.iSup_nonneg fun i => Real.rpow_nonneg (gauss_val_nonneg v frame_derivative_formula _ c hρ) _, ?_⟩
    rw [Real.mul_iSup_of_nonneg (frame_derivative_formula a)]
    congr 1
    ext i
    have aeval_homogeneous_scaling_span_integrality_transcendence : (a • φ * minimal_poly_product X b ^ w) ^ (i.1 + 1) = a ^ (i.1 + 1) • (φ * minimal_poly_product X b ^ w) ^ (i.1 + 1) := by
      rw [smul_mul_assoc, _root_.smul_pow]
    have h1 := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have h2 := (hF k K X s b hb w (a • φ) ((X.R w 0).smul_mem a hφ) (i.1 + 1)).1
    rw [aeval_homogeneous_scaling_span_integrality_transcendence] at h2 ⊢
    rw [val_scalar_transcendental X hx _ _ h1 h2, gauss_norm_constant_factor v frame_derivative_formula hm, val_mul_pow_succ v hm,
      Real.mul_rpow (pow_nonneg (frame_derivative_formula a) _) (gauss_val_nonneg v frame_derivative_formula _ c hρ)]
    congr 1
    have he : (1 / (i.1 + 1 : ℝ)) = ((i.1 + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
    rw [he, Real.pow_rpow_inv_natCast (frame_derivative_formula a) (Nat.succ_ne_zero _)]
  have hq : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ (ρ / ∏ j, max ρ (v (c - b j))) ^ w := fun c ρ hρ =>
    pow_nonneg (div_nonneg hρ (Finset.prod_nonneg fun j _ => le_max_of_le_left hρ)) w
  have hgs : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ g_image_finset v X b w φ c ρ ∧ g_image_finset v X b w (a • φ) c ρ = v a * g_image_finset v X b w φ c ρ := by
    intro c ρ hρ
    unfold g_image_finset
    refine ⟨mul_nonneg (hfac c ρ hρ).1 (hq c ρ hρ), ?_⟩
    rw [(hfac c ρ hρ).2, mul_assoc]
  refine ⟨hgs, Real.iSup_nonneg fun π => (hgs _ _ (frame_derivative_formula _)).1, ?_⟩
  unfold pairwise_sup_bound
  rw [Real.mul_iSup_of_nonneg (frame_derivative_formula a)]
  congr 1
  ext π
  exact (hgs _ _ (frame_derivative_formula _)).2

end bounded_height_framework.scheme_height_bounds.Val
