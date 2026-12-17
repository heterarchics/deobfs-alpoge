module
public import Proofs.det_over_linear_form
public import Proofs.j_invariant_sl2z
public import Proofs.frame_determinant
import Proofs.eisenstein_series_identities
import Proofs.modular_approximation
import Proofs.symmetric_function_factorization
import Proofs.matrix_factorization_finite
import Proofs.q_expansion_conjecture
import Proofs.j_invariant_conjunction
import Proofs.j_invariant_surjectivity

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section section_scope_7

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
  {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {j_invariant_from_period_pair : L} {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

private lemma sl2z_element_order_six {c : ℕ} {U : SL(2, ℤ)}
    (hU : U ∈ stabilizer_generators c) : U ^ 6 = 1 ∨ U ^ 6 = -1 := by
  unfold stabilizer_generators at hU
  split_ifs at hU <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hU <;>
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit [Fact p.Prime] in
private lemma j_invariant_ratio_identity (j_ratio_eq : ι j_invariant_from_period_pair = modular_j_invariant_ratio τ) (hξ : ∀ k b, ι (ξ k b) = scaled_weierstrass_triple k p b τ)
    (hj : modular_j_invariant_ratio τ ≠ 0) (hj1 : modular_j_invariant_ratio τ - 1728 ≠ 0) (a b : Fin 2 → ZMod p) :
    ι ((ξ 0 a - ξ 0 b) ^ 12 / (j_invariant_from_period_pair ^ 4 * (j_invariant_from_period_pair - 1728) ^ 6)) = eta_quotient_ratio p a b τ := by
  have hD := discriminant_nonzero_valuation_height_bounds_5_3 τ
  have left_kernel_of_one_minus_eps : modular_j_invariant_ratio τ = eisenstein_g2_scaled τ ^ 3 / discriminant_j_invariant τ := (conjunction_of_four_results.2.2.2 τ).symm
  have hJ1 : modular_j_invariant_ratio τ - 1728 = eisenstein_g3_scaled τ ^ 2 / discriminant_j_invariant τ := by
    rw [left_kernel_of_one_minus_eps, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [discriminant_j_invariant]
    ring
  have h4 : eisenstein_g2_scaled τ ≠ 0 := by
    intro h
    apply hj
    rw [left_kernel_of_one_minus_eps, h]
    simp
  have reduction_coordinate_height_dichotomy : eisenstein_g3_scaled τ ≠ 0 := by
    intro h
    apply hj1
    rw [hJ1, h]
    simp
  rw [map_div₀, map_pow, map_sub, hξ, hξ, map_mul, map_pow, map_pow, map_sub, j_ratio_eq, map_ofNat, hJ1,
    left_kernel_of_one_minus_eps]
  simp only [scaled_weierstrass_triple, eta_quotient_ratio]
  field_simp

private lemma matrix_action_eigenvalue_constraint (hζ : IsPrimitiveRoot ζ p) (h_j_pow_eq_w_pow : valuation_log_at w (6 * p : L) = 0)
    (j_ratio_eq : ι j_invariant_from_period_pair = modular_j_invariant_ratio τ) (hj0 : w.valuation L j_invariant_from_period_pair = 1) (hj1 : w.valuation L (j_invariant_from_period_pair - 1728) = 1)
    (hξ : ∀ k b, ι (ξ k b) = scaled_weierstrass_triple k p b τ) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_is_pull_family_8 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) (a : Fin 2 → ZMod p) : M *ᵥ a = a ∨ M *ᵥ a = -a := by
  rcases eq_or_ne a 0 with rfl | ha
  · left
    simp
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  set b := M *ᵥ a with hb
  have corollary_Q : b ≠ 0 := hM a ha
  have h_selector_def := (valuation_two_three_p_eq_one w (Fact.out : p.Prime).ne_zero h_j_pow_eq_w_pow).2.2
  have h_s_lt_j_plus_l : j_invariant_from_period_pair ≠ 0 := by
    rintro rfl
    simp at hj0
  have h_j_inv_minus_1728_ne : j_invariant_from_period_pair - 1728 ≠ 0 := by
    intro h
    rw [h] at hj1
    simp at hj1
  have hj : modular_j_invariant_ratio τ ≠ 0 := by
    rw [← j_ratio_eq]
    exact (map_ne_zero ι).2 h_s_lt_j_plus_l
  have h_ch_2 : modular_j_invariant_ratio τ - 1728 ≠ 0 := by
    rw [← j_ratio_eq, ← map_ofNat ι 1728, ← map_sub]
    exact (map_ne_zero ι).2 h_j_inv_minus_1728_ne
  have hden : w.valuation L (j_invariant_from_period_pair ^ 4 * (j_invariant_from_period_pair - 1728) ^ 6) = 1 := by
    rw [map_mul, map_pow, map_pow, hj0, hj1]
    simp
  set u : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → L :=
    fun x => (ξ 0 x.1 - ξ 0 x.2) ^ 12 / (j_invariant_from_period_pair ^ 4 * (j_invariant_from_period_pair - 1728) ^ 6) with hu
  have complex_sign_to_zmod2 : ∀ x, w.valuation L (u x) = w.valuation L (ξ 0 x.1 - ξ 0 x.2) ^ 12 := by
    intro x
    simp only [hu]
    rw [map_div₀, hden, div_one, map_pow]
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w.valuation L (u x) ≤ 1 := by
    intro x h₁ h₂
    have i₁ := xi_elements_have_bounded_valuation hζ h_j_pow_eq_w_pow j_ratio_eq hj0.le hξ 0 h₁
    have i₂ := xi_elements_have_bounded_valuation hζ h_j_pow_eq_w_pow j_ratio_eq hj0.le hξ 0 h₂
    rw [complex_sign_to_zmod2]
    exact pow_le_one' ((Valuation.map_sub _ _ _).trans (max_le i₁ i₂)) _
  obtain ⟨s, k, m, c, y, hbs, hk, hs, -, hy, h_smul_eq, H_product_rule⟩ :=
    existence_of_modular_approximation (symmetric_function_factorization_from_q_expansion single_function_q_expansion_conjecture_valuation_height_bounds_5_2)
      j_invariant_surjectivity p b a corollary_Q ha kernel_nonzero.1 kernel_nonzero.2
  obtain ⟨y', h_y_prime_exists, rfl⟩ :=
    Subring.mem_map.1 (cyclotomic_in_valuation_ring (ι := ι) (w := w) hζ hy)
  have h_val_bound_3 : w.valuation L y' ≤ 1 := h_y_prime_exists
  set U : L := (∏ x ∈ s, (p : L) ^ 24 * u x) ^ k with hU
  have h_eq_5 : ι U = c := by
    rw [← H_product_rule τ, hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (j_invariant_ratio_identity j_ratio_eq hξ hj h_ch_2 x.1 x.2)
  have hUy : U * y' = (p : L) ^ m :=
    ι.injective (by rw [map_mul, h_eq_5, h_smul_eq, map_pow, map_natCast])
  have independent_on_Z : 1 ≤ w.valuation L U := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w.valuation L) hUy
    rw [map_mul, map_pow (w.valuation L) (p : L) m, h_selector_def, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt h_val_bound_3).ne h
  have hvU : w.valuation L U = (∏ x ∈ s, w.valuation L (u x)) ^ k := by
    rw [hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, h_selector_def, one_pow, one_mul]
  have hunit : w.valuation L (u (b, a)) = 1 := by
    refine le_antisymm (hint (b, a) corollary_Q ha) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w.valuation L (u x) < 1 := by
      rw [← Finset.mul_prod_erase s _ hbs]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvU] at h
    exact absurd independent_on_Z (not_le.2 h)
  have hsep : w.valuation L (ξ 0 b - ξ 0 a) = 1 := by
    rw [complex_sign_to_zmod2] at hunit
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 hunit
  have h_approx_bound_7 := hσ _ (xi_elements_have_bounded_valuation hζ h_j_pow_eq_w_pow j_ratio_eq hj0.le hξ 0 ha)
  rw [h_is_pull_family_8, hsep] at h_approx_bound_7
  exact lt_irrefl _ h_approx_bound_7

end section_scope_7

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem frame_sixth_power_is_square (f : Frame W p L) (hp : 1000 ≤ p) (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L)
    (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (hw : valuation_log_at w (6 * p : L) = 0)
    (h_nilpotent : 0 ≤ valuation_log_at w (a (j_invariant_variant W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) :
    is_scalar_matrix (f.S s a ^ 6) := by
  have h_nonneg_3 : 7 ≤ p := by omega
  set M := f.S s a with matrix_def_proof
  set j_invariant_from_period_pair := a (j_invariant_variant W) with h_s_lt_j_plus_l
  have j_ratio_eq : f.ι j_invariant_from_period_pair = modular_j_invariant_ratio (f.τ a) := f.invariant a
  have h_is_pull_family_8 : ∀ k b, (s : L →+* L) (f.ξ a k b) = f.ξ a k (M *ᵥ b) := fun k b => by
    have h := f.galois_action_on_frame_coordinates s a k b
    rw [hsa] at h
    exact h
  have hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0 := fun b hb h0 => by
    apply hb
    have := congrArg (M.adjugate *ᵥ ·) h0
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (frame_det_nonzero f s a)
  have h_valuation_le_one_2 : w.valuation L j_invariant_from_period_pair ≤ 1 := by
    unfold valuation_log_at at h_nilpotent
    by_cases h0 : w.valuation L j_invariant_from_period_pair = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at h_nilpotent
      exact h_nilpotent
  have ball_nonzero : ∀ g U : SL(2, ℤ), U ^ 6 = 1 ∨ U ^ 6 = -1 →
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) → is_scalar_matrix (M ^ 6) := by
    intro g U h_g_mem_u hMU
    have height_invariance_under_field_embedding : ∀ X : SL(2, ℤ), (X.1.map ((↑) : ℤ → ZMod p)) ^ 6 = (X ^ 6).1.map (↑) := fun X => by
      rw [Matrix.SpecialLinearGroup.coe_pow]
      exact (map_pow (Int.castRingHom (ZMod p)).mapMatrix X.1 6).symm
    rw [hMU, height_invariance_under_field_embedding, conj_pow]
    rcases h_g_mem_u with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · have e : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
        exact (map_neg (Int.castRingHom (ZMod p)).mapMatrix 1).trans (by rw [map_one])
      exact ⟨-1, by rw [h, mul_neg, mul_one, neg_mul, mul_inv_cancel, e]; simp⟩
  by_cases h0 : w.valuation L j_invariant_from_period_pair < 1
  · obtain ⟨g, U, hU, hMU⟩ := matrix_conjugation_in_sl2z h_nonneg_3 f.root hw j_ratio_eq (f.eq_scaled_weierstrass a)
      (c := 0) (Or.inl rfl) (by simpa using h0) hs h_is_pull_family_8 hM
    exact ball_nonzero g U (sl2z_element_order_six hU) hMU
  by_cases h1 : w.valuation L (j_invariant_from_period_pair - 1728) < 1
  · obtain ⟨g, U, hU, hMU⟩ := matrix_conjugation_in_sl2z h_nonneg_3 f.root hw j_ratio_eq (f.eq_scaled_weierstrass a)
      (c := 1728) (Or.inr rfl) (by simpa using h1) hs h_is_pull_family_8 hM
    exact ball_nonzero g U (sl2z_element_order_six hU) hMU
  have hj0 : w.valuation L j_invariant_from_period_pair = 1 := le_antisymm h_valuation_le_one_2 (not_lt.1 h0)
  have h_1728_ne_zero : w.valuation L (1728 : L) ≤ 1 := by
    have hn : ∀ n : ℕ, w.valuation L (n : L) ≤ 1 := fun n => by
      simpa using w.valuation_le_one (K := L) (n : 𝓞 L)
    exact_mod_cast hn 1728
  have hj1 : w.valuation L (j_invariant_from_period_pair - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le h_valuation_le_one_2 h_1728_ne_zero)) (not_lt.1 h1)
  have pm_intertwining_2 := matrix_action_eigenvalue_constraint f.root hw j_ratio_eq hj0 hj1 (f.eq_scaled_weierstrass a) hs h_is_pull_family_8 hM
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := matrix_factorization_finite_set_holds p {1, -1} M 1 h_nonneg_3 hμ fun b => by
    rcases pm_intertwining_2 b with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, by rw [hMU, hU]; simp⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨1, by rw [hMU]; norm_num⟩

end valuation_height_bounds_4.entropy_structure
