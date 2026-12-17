import Proofs.fiber_bijection_interpolation

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : integral_data k d}

theorem det_squared_relation_for_eigenvalues (hF : discriminant_and_separability) (hD : monic_discriminant_and_inclusion) (hA : order_gap_property A γ) (hk : 0 < k) (hu : quadratic_extension_data φ f u)
    {b e : Fin k → A} (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (he : ∀ a, e a = ∑ a', aeval φ (M a a') * b a') {c c' : ℂ} {χ D : ℂ[X]} (hχ : χ.Monic) (hD' : D.Monic)
    (hM : M.det = C c' * χ) (hg : ∀ T, (adjoin_element_of_sequence φ T).ncard = k → vandermonde_moment_matrix φ e T = c * D.eval T) {T : ℂ}
    (hT : (u.F T).Separable) : c' ^ 2 * vandermonde_moment_matrix φ b T = c * (pad_with_N u.2).eval T := by
  obtain ⟨b₀, x, H⟩ := exists_interpolation_data hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨-, h_intro_var_5, hbasis, -⟩ := hD A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨c'', -, h_constant_bound⟩ := hbasis _ b hu.2.2.2 hb
  have h₁ : C (c' ^ 2 * c'') * (χ ^ 2 * pad_with_N u.2) = C c * D :=
    eq_of_infinite_eval_eq _ _ <| infinite_of_finite_compl <| H.cofinite.mono fun T hT => by
      have h := h_intro_var_5 b e M T he
      rw [hg T (H.branch_cardinality_equality hT), h_constant_bound T (H.branch_cardinality_equality hT), hM] at h
      simp only [eval_mul, eval_C, eval_pow] at h ⊢
      linear_combination -h
  have h₂ : c' ^ 2 * c'' = c := by
    have h := congrArg leadingCoeff h₁
    rwa [leadingCoeff_mul_monic ((hχ.pow 2).mul (coeff_vec_monic _)), leadingCoeff_mul_monic hD', leadingCoeff_C,
      leadingCoeff_C] at h
  rw [h_constant_bound T (H.branch_cardinality_equality hT), ← mul_assoc, h₂]

theorem matrix_det_nonzero_at_separable (hF : discriminant_and_separability) (hA : order_gap_property A γ) (hk : 0 < k) (hu : quadratic_extension_data φ f u) {b : Fin k → A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ a : Fin k, f ^ (a : ℕ) = ∑ a', aeval φ (N a a') * b a') {T : ℂ}
    (hT : (u.F T).Separable) : N.det.eval T ≠ 0 := by
  obtain ⟨b₀, x, H⟩ := exists_interpolation_data hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨w, hw, hr⟩ := embeddings_existence hk (H.branch_cardinality_equality hT)
  have hm : ∀ i, w i ∈ adjoin_element_of_sequence φ T := fun i => hr ▸ mem_range_self i
  have hd : (Matrix.vandermonde fun i => w i f).det = _ :=
    Eq.trans (congrArg Matrix.det (Matrix.ext fun i a => (map_pow (w i) f a).symm)) (determinant_factorization_discriminant_fiber_algebra hm hN)
  exact left_ne_zero_of_mul <| hd ▸ Matrix.det_vandermonde_ne_zero_iff.2
    fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
