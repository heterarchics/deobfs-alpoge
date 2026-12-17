module

public import Proofs.spectral_sum_bump_bound
public import Proofs.multiple_integral_factorization
public import Proofs.equivariant_bump_integral
public import Proofs.weighted_sum_bump_bound
public import Proofs.sum_quadratic_bound
public import Proofs.essential_variation_bounds

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem spectral_bound_with_error_terms {sh : G → ℕ → ℝ} {K0 : ℕ} {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (h_vanishing : η ≤ β) (h_beta_in_span : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) {C1 δ : ℝ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hε : 0 < ε) (h_eps_lt : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 < δ)
    (hu0 : 1 ≤ 2 * ε * T) (obtain_hyp : 4 * Real.log (1 / ε + 1) ≤ T)
    (h_orthogonality_4 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (h_phi_prop_2 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (h_max_ideal_prop : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    (hQ : ∀ (ι : Type) [Fintype ι] (approximation_step_frobenius_approximation_convergence : ι → G) (num start : ι → ℕ),
      (∀ i, Real.exp (ε * T) ≤ num i ∧ (num i : ℝ) ≤ Real.exp (9 / 10 * T)) →
      (∀ i, (start i : ℝ) * η + β ≤ T) →
      (∀ i j, i ≠ j → approximation_step_frobenius_approximation_convergence i = approximation_step_frobenius_approximation_convergence j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      prime_expansion_integral sh K0 T (group_indexed_step_sum η φ approximation_step_frobenius_approximation_convergence num start) ≤
        weighted_integral_sum_spectral_character_approximation T (group_indexed_step_sum η φ approximation_step_frobenius_approximation_convergence num start) * top_val T (group_indexed_step_sum η φ approximation_step_frobenius_approximation_convergence num start) /
            Fintype.card G +
          ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) * (C1 * Real.log (num i) + δ * T) +
          Real.exp (ε * T) * (1 + weighted_integral_sum_spectral_character_approximation T (group_indexed_step_sum η φ approximation_step_frobenius_approximation_convergence num start)))
    (ratio_bounded : ∀ τ u, 0 ≤ summed_weighted_ratio φ η β ε T Δ γ ψ R τ u ∧ summed_weighted_ratio φ η β ε T Δ γ ψ R τ u ≤ 16) :
    prime_expansion_integral sh K0 T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) ≤
      weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) * top_val T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) / Fintype.card G +
        7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have exp_inv_level_two : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h_ne_zero_right : 0 < Δ := by rw [hΔ]; positivity
  have abs_disc_ge_one : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have h_four_beta_le_delta : 4 * β ≤ Δ := by
    rw [hΔ]
    have : β ≤ 1 / (4 * m) := h_beta_in_span
    rw [le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ hm0]
    linarith
  have h_beta_bound_11 : β ≤ 1 / 16 := by linarith
  have valuation_subring_integral : 0 < T := by nlinarith
  have h_card_eq_degree : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have valuation_bound_submodule_2 : 0 < scaling_constant ε T Δ c1 := by unfold scaling_constant; positivity
  have hrR : ∀ r : Fin R, ((r : ℕ) : ℝ) * Δ + Δ ≤ T := by
    intro r
    have h1 : ((r : ℕ) : ℝ) + 1 ≤ R := by exact_mod_cast r.2
    nlinarith
  have hfl : ∀ r : ℕ, ∀ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold finset_grid_indices at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine floor_eq_at_grid_point (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have hcell := fun (τ : G) (r : Fin R) => spectral_sum_inequality_bump_function_integral_bounds (C1 := C1) (δ := δ) (γ := γ) hψ hη h_vanishing h_beta_bound_11 h_four_beta_le_delta abs_disc_ge_one hε h_eps_lt
    hc1 hδ.le hu0 obtain_hyp h_orthogonality_4 h_phi_prop_2 h_max_ideal_prop (hrR r) τ (hfl r)
  have hsS : ∀ (r : ℕ), ∀ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ,
      (r : ℝ) * Δ ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ (r : ℝ) * Δ + Δ := by
    intro r s hs
    unfold finset_grid_indices at hs
    exact (Finset.mem_filter.1 hs).2
  have h_intro_48 := weighted_sum_bound_bump_function_integral_bounds sh K0 T η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => step_count_bound_bump_function_integral_bounds ε T Δ i.2) (fun i : G × Fin R => finset_grid_indices η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => ratio_of_integrals φ η β ε T Δ γ ψ i.1 i.2 * scaling_constant ε T Δ c1 * Real.exp ((s : ℝ) * η / 2))
    (fun i => ((i.2 : ℕ) : ℝ) * Δ)
    (fun i s => (step_count_bound_bump_function_integral_bounds ε T Δ i.2 : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
      (C1 * Real.log (step_count_bound_bump_function_integral_bounds ε T Δ i.2) + δ * T)) (Real.exp (ε * T))
    (fun i s => (hcell i.1 i.2).1 s) (fun i => (hcell i.1 i.2).2.1) (fun τ b n k => (h_orthogonality_4 τ b n k).1)
    (by
      intro i s hs u hu
      rw [hfl i.2 s hs] at hu
      have psi_zero_eq : ∀ k, 0 ≤ phi_eval_at_threshold φ ε T Δ i.1 i.2 k := fun k => (h_orthogonality_4 _ _ _ _).1
      have psi_lt_bound : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → phi_eval_at_threshold φ ε T Δ i.1 i.2 k = 0 :=
        fun k hk => h_phi_prop_2 _ _ _ _ hk
      obtain ⟨hsup, -⟩ := support_and_integral_bounds_for_step hη (by positivity) psi_zero_eq psi_lt_bound hs (T := T) (hrR i.2)
      have h := hsup u hu
      have h2 := hsS i.2 s hs
      constructor <;> linarith)
    (by
      intro J st hst
      let e := J.equivFin.symm
      have hcs := equivariant_bump_function_integral_bounds e η φ (fun i : J => (i : G × Fin R).1)
        (fun i : J => step_count_bound_bump_function_integral_bounds ε T Δ (i : G × Fin R).2) (fun i : J => st i)
      have hmem : ∀ k, st (e k) ∈ finset_grid_indices η β ((((e k : G × Fin R).2 : ℕ) : ℝ) * Δ) Δ :=
        fun k => hst _ (e k).2
      have qj_le_mu := hQ (Fin J.card) (fun k => (e k : G × Fin R).1)
        (fun k => step_count_bound_bump_function_integral_bounds ε T Δ (e k : G × Fin R).2) (fun k => st (e k))
        (fun k => by
          obtain ⟨-, -, h1, h2, -⟩ := bounds_and_sum_estimate (φ := φ) (c1 := c1) (r := ((e k : G × Fin R).2 : ℕ)) hη h_vanishing h_beta_bound_11 hε h_eps_lt hc1 h_ne_zero_right
            hu0 obtain_hyp h_orthogonality_4 h_max_ideal_prop (by linarith [hrR (e k : G × Fin R).2, h_ne_zero_right]) (e k : G × Fin R).1
          exact ⟨h1, h2⟩)
        (fun k => by
          have := hsS _ _ (hmem k)
          have := hrR (e k : G × Fin R).2
          linarith [hη])
        (by
          intro k k' hkk' almost_every
          have kernel_nonzero_2 : (e k : G × Fin R) ≠ (e k' : G × Fin R) := by
            intro h
            exact hkk' (e.injective (Subtype.ext h))
          have hr : (e k : G × Fin R).2 ≠ (e k' : G × Fin R).2 := by
            intro h
            exact kernel_nonzero_2 (Prod.ext almost_every h)
          have h1 := hsS _ _ (hmem k)
          have h2 := hsS _ _ (hmem k')
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with h | h
          · left
            have h3 : (((e k : G × Fin R).2 : ℕ) : ℝ) + 1 ≤ (((e k' : G × Fin R).2 : ℕ) : ℝ) := by
              exact_mod_cast h
            nlinarith
          · right
            have h3 : (((e k' : G × Fin R).2 : ℕ) : ℝ) + 1 ≤ (((e k : G × Fin R).2 : ℕ) : ℝ) := by
              exact_mod_cast h
            nlinarith)
      rw [hcs] at qj_le_mu
      have hsum : ∑ k : Fin J.card, (step_count_bound_bump_function_integral_bounds ε T Δ (e k : G × Fin R).2 : ℝ) ^ 2 *
            Real.exp (-((st (e k) : ℝ) * η)) *
              (C1 * Real.log (step_count_bound_bump_function_integral_bounds ε T Δ (e k : G × Fin R).2) + δ * T) =
          ∑ i ∈ J, (step_count_bound_bump_function_integral_bounds ε T Δ i.2 : ℝ) ^ 2 * Real.exp (-((st i : ℝ) * η)) *
              (C1 * Real.log (step_count_bound_bump_function_integral_bounds ε T Δ i.2) + δ * T) := by
        rw [← Finset.sum_coe_sort J]
        exact Equiv.sum_comp e (fun i : J => (step_count_bound_bump_function_integral_bounds ε T Δ (i : G × Fin R).2 : ℝ) ^ 2 *
          Real.exp (-((st i : ℝ) * η)) * (C1 * Real.log (step_count_bound_bump_function_integral_bounds ε T Δ (i : G × Fin R).2) + δ * T))
      rw [hsum] at qj_le_mu
      exact qj_le_mu)
  rw [multiple_integral_factorization hm hΔ hη h_vanishing h_beta_in_span hRT, quadratic_form_smul_bump_function_integral_bounds, scalar_mul_kernel_function_bounds_2,
    smul_bump_function_integral_bounds] at h_intro_48
  set N := scaling_constant ε T Δ c1 with card_def_x
  clear_value N
  have log_bound_8 : N ^ 2 * prime_expansion_integral sh K0 T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) ≤
      N * weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) * (N * top_val T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R))) / Fintype.card G +
        ∑ i : G × Fin R, N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((((i.2 : ℕ)) : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) +
        Real.exp (ε * T) * (1 + N * weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R))) := by
    refine h_intro_48.trans ?_
    gcongr with i
    exact (hcell i.1 i.2).2.2
  have hB := sum_bound_by_quadratic_expression (R := R) (C1 := C1) h_ne_zero_right abs_disc_ge_one hε h_eps_lt hu0 hc1 hδ.le hRT
  have weighted_sum_eq_2 : ∑ i : G × Fin R, N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((((i.2 : ℕ)) : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) =
      Fintype.card G * (N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun r : ℕ => (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) R
  rw [weighted_sum_eq_2] at log_bound_8
  have h_orth_nilp : weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) ≤ 16 * T * Fintype.card G := by
    unfold weighted_integral_sum_spectral_character_approximation
    calc _ ≤ ∑ τ : G, 16 * T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine (le_abs_self _).trans ?_
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 16) ?_).trans ?_
          · intro u hu
            rw [Set.uIoc_of_le valuation_subring_integral.le] at hu
            unfold exponentially_weighted_function
            rw [Real.norm_eq_abs, abs_of_nonneg (by
              have := (ratio_bounded τ u).1
              positivity)]
            have h1 : Real.exp (u / 2) * Real.exp (-u) ≤ 1 := by
              rw [← Real.exp_add]
              exact Real.exp_le_one_iff.2 (by linarith [hu.1])
            have h2 := ratio_bounded τ u
            have h3 : 0 ≤ Real.exp (u / 2) * Real.exp (-u) := by positivity
            calc Real.exp (u / 2) * summed_weighted_ratio φ η β ε T Δ γ ψ R τ u * Real.exp (-u)
                = (Real.exp (u / 2) * Real.exp (-u)) * summed_weighted_ratio φ η β ε T Δ γ ψ R τ u := by ring
              _ ≤ 1 * 16 := mul_le_mul h1 h2.2 h2.1 zero_le_one
              _ = 16 := one_mul _
          · rw [sub_zero, abs_of_pos valuation_subring_integral]
      _ = 16 * T * Fintype.card G := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  clear h_intro_48 hcell
  have h_log_le_self : 0 ≤ Real.log (1 + 1 / (2 * ε)) := Real.log_nonneg (by
    have : 0 < 1 / (2 * ε) := by positivity
    linarith)
  have h_nonneg_product_27 : 0 ≤ (2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) := by
    positivity
  have h_mem_z : 2 * ε * T ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
    have h2 : 2 * ε * T ≤ (1 + |C1|) * (2 * ε * T) :=
      le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg C1))
    linarith
  have jac_det_field : 1 ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := le_trans hu0 h_mem_z
  have h_exp_eq_3 : Real.exp (ε * T) = N * (40 * Δ * ε) / c1 := by
    rw [card_def_x]; unfold scaling_constant; field_simp
  have he1 : 1 ≤ Real.exp (ε * T) := Real.one_le_exp (by positivity)
  have from_membership : Real.exp (ε * T) ≤ N ^ 2 * (2 / c1 ^ 2) := by
    have h0 : 0 ≤ 40 * Δ * ε := by positivity
    have root_decomposition_last : 40 * Δ * ε ≤ 5 / 4 := by
      calc 40 * Δ * ε ≤ 40 * (1 / 4) * (1 / 8) := by gcongr
        _ = 5 / 4 := by norm_num
    have h_bound_86 : (40 * Δ * ε) ^ 2 ≤ 2 := by
      calc (40 * Δ * ε) ^ 2 = (40 * Δ * ε) * (40 * Δ * ε) := sq _
        _ ≤ (5 / 4) * (5 / 4) := mul_le_mul root_decomposition_last root_decomposition_last h0 (by norm_num)
        _ ≤ 2 := by norm_num
    have hN2 : N ^ 2 * (2 / c1 ^ 2) = 2 * Real.exp (ε * T) ^ 2 / (40 * Δ * ε) ^ 2 := by
      rw [card_def_x]; unfold scaling_constant; field_simp
    rw [hN2, le_div_iff₀ (by positivity)]
    calc Real.exp (ε * T) * (40 * Δ * ε) ^ 2 ≤ Real.exp (ε * T) * 2 :=
          mul_le_mul_of_nonneg_left h_bound_86 (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (ε * T) ^ 2 := by
          have := le_self_pow₀ he1 (show (2 : ℕ) ≠ 0 by norm_num)
          linarith
  have transfer_prop_a : Real.exp (ε * T) * (N * weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R))) ≤
      N ^ 2 * (80 * Fintype.card G / c1) * (2 * ε * T) := by
    calc Real.exp (ε * T) * (N * weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)))
        ≤ Real.exp (ε * T) * (N * (16 * T * Fintype.card G)) := by gcongr
      _ = N ^ 2 * (640 * Δ * ε * T * Fintype.card G / c1) := by rw [h_exp_eq_3]; ring
      _ ≤ N ^ 2 * (80 * Fintype.card G / c1 * (2 * ε * T)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg N)
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc1]
          have hX : 0 ≤ ε * T * (Fintype.card G : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_right abs_disc_ge_one hX
          linarith
      _ = _ := by ring
  have h_one_le_k : Real.exp (ε * T) ≤ N ^ 2 * (2 / c1 ^ 2) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) :=
    le_trans from_membership (le_mul_of_one_le_right (by positivity) jac_det_field)
  have pow_bound_q : Real.exp (ε * T) * (N * weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R))) ≤
      N ^ 2 * (80 * Fintype.card G / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) :=
    transfer_prop_a.trans (mul_le_mul_of_nonneg_left h_mem_z (by positivity))
  have hB' := mul_le_mul_of_nonneg_left hB (show 0 ≤ (Fintype.card G : ℝ) * N ^ 2 by positivity)
  have hc : (Fintype.card G : ℝ) * (6570 / c1 ^ 2) + 2 / c1 ^ 2 + 80 * Fintype.card G / c1 ≤
      7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) := by
    have h1 : 0 < 1 / c1 ^ 2 := by positivity
    have h2 : 0 < 1 / c1 := by positivity
    have e1 : (Fintype.card G : ℝ) * (6570 / c1 ^ 2) = 6570 * Fintype.card G * (1 / c1 ^ 2) := by ring
    have e2 : (2 : ℝ) / c1 ^ 2 = 2 * (1 / c1 ^ 2) := by ring
    have eval_rename_sum_inr_eq_aeval_map : 80 * (Fintype.card G : ℝ) / c1 = 80 * Fintype.card G * (1 / c1) := by ring
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    have h3 : 0 ≤ (Fintype.card G : ℝ) * (1 / c1 ^ 2) := by positivity
    have h4 : 0 ≤ (Fintype.card G : ℝ) * (1 / c1) := by positivity
    have bounded_rational_projection_from_linear_map : 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) =
        7000 * ((Fintype.card G : ℝ) * (1 / c1 ^ 2)) + 7000 * ((Fintype.card G : ℝ) * (1 / c1)) +
          7000 * (1 / c1 ^ 2) + 7000 * (1 / c1) := by ring
    rw [bounded_rational_projection_from_linear_map]
    linarith
  have hA : (Fintype.card G : ℝ) * N ^ 2 * (6570 / c1 ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) +
      N ^ 2 * (2 / c1 ^ 2) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) + N ^ 2 * (80 * Fintype.card G / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) ≤
      N ^ 2 * (7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by
    have h_z_nonneg : 0 ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by linarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg N) h_z_nonneg)
    calc _ = ((Fintype.card G : ℝ) * (6570 / c1 ^ 2) + 2 / c1 ^ 2 + 80 * Fintype.card G / c1) *
          (N ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hsplit : N * weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) * (N * top_val T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R))) / Fintype.card G =
      N ^ 2 * (weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) * top_val T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) / Fintype.card G) := by ring
  have exp_nilpotent_intertiner : Real.exp (ε * T) * (1 + N * weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R))) =
      Real.exp (ε * T) + Real.exp (ε * T) * (N * weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R))) := by ring
  have hmul : (Fintype.card G : ℝ) * (N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) =
      (Fintype.card G : ℝ) * N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by ring
  rw [hsplit, exp_nilpotent_intertiner, hmul] at log_bound_8
  have v_le_bound_expr : N ^ 2 * prime_expansion_integral sh K0 T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) ≤ N ^ 2 * (weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) * top_val T (exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R)) /
      Fintype.card G + 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left v_le_bound_expr (by positivity)

end spectral_character_approximation.bump_function_integral_bounds
