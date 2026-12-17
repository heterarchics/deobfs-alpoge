module
public import Proofs.sextic_lift_chain
public import Proofs.height_galois_invariance
public import Proofs.valuation_height_triangle
public import Proofs.height_nonnegativity

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

private theorem lift_growth_bound_algebraic_height_bounds_2_2 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    50 * (g + 1) + 3 * G (g + 40) ≤ G' g := by
  have h₀ := hG.1.thousand_le_double_iterate g
  have h₀' : 1000 ≤ G^[3] g := hG.1.up h₀ (by norm_num)
  have h₁ : g + 40 ≤ G^[3] g := hG.1.c_plus_8_le_C (hG.1.le_iterate_self 2 g) (by omega)
  have h₂ : 3 * G (g + 40) ≤ G^[5] g :=
    hG.1.entropy_subadditive (hG.1.up (i := 3) (by omega) (by norm_num)) (hG.1.iterate_bound_apply_g h₁)
  have h₃ : 50 * (g + 1) ≤ G^[4] g := hG.1.entropy_subadditive (by omega) (by omega)
  exact hG.le (hG.1.c_plus_8_le_C (hG.1.up h₃ (by norm_num)) h₂) (by norm_num)

open scoped Classical in
theorem lift_implies_interpolation_bound_algebraic_height_bounds_2_2 : lift_implies_interpolation_bound_algebraic_height_bounds_2_3 := by
  intro G G' hG has_deriv_at_smul_single h_factorization_7 complex_sign_to_zmod2 g F _ _ τ T p A B hF hT hp hpT hpg hAn h_polarization hA hB hAB z hz hL
  have h_witness_6 : ∀ ρ ∈ orbit_union_finset τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    · exact hpg i
    · rw [height_galois_invariance_theorem F τ]
      exact hpg i
  have hR : (orbit_union_finset τ p).card ≤ 40 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := p)
    have h₂ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  have hN : ((50 * (g + 1) + 3 * G (g + 40) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast lift_growth_bound_algebraic_height_bounds_2_2 hG g
  refine le_trans ?_ hN
  push_cast
  have hG₁ : (0 : ℝ) ≤ G (g + 40) := Nat.cast_nonneg _
  by_cases h_coord : z ∈ orbit_union_finset τ p
  · linarith [h_witness_6 z h_coord]
  have hg₁ : (g : ℝ) ≤ (g + 40 : ℕ) := by exact_mod_cast (by omega : g ≤ g + 40)
  have ideal_restriction_norm_bound := has_deriv_at_smul_single g F hF (g + 40) (orbit_union_finset τ p) (by omega) (by omega)
    (fun ρ hρ => (h_witness_6 ρ hρ).trans hg₁) z h_coord
  have bound_monotone_exponent := h_factorization_7 (g + 40) F τ 20 p A B (by omega) (fun i => (hpg i).trans hg₁)
    (hA.mono (by omega)) (hB.mono (by omega)) hAB z (fun i => hT z hz (p i) (hpT i)) h_coord hL
  have ps_eq_z := complex_sign_to_zmod2 (g + 40) 10 F A B (by omega) hAn h_polarization (hA.mono (by omega))
    (hB.mono (by omega)) z (τ z)
  rw [height_galois_invariance_theorem F τ] at bound_monotone_exponent ps_eq_z
  set R := orbit_union_finset τ p
  set E := R \ Finset.univ.image p
  have hsub : Finset.univ.image p ⊆ R := Finset.subset_union_left
  have hcard : (R.card : ℝ) = 20 + E.card := by
    rw [← Finset.card_sdiff_add_card_eq_card hsub,
      Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hE : (E.card : ℝ) ≤ 40 := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hR
  have hdiff : ∑ i, ht (z - p i) ≤ ∑ _i : Fin 20, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun i _ => by
      linarith [height_triangle_inequality_valuation_height_bounds_5_3 F z (p i), hpg i, Real.log_two_lt_d9]
  have sum_bound_2 : ∑ ρ ∈ E, ht (z - ρ) ≤ ∑ sum_bound_index ∈ E, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun ρ hρ => by
      linarith [height_triangle_inequality_valuation_height_bounds_5_3 F z ρ, h_witness_6 ρ (Finset.sdiff_subset hρ), Real.log_two_lt_d9]
  clear_value E R
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff sum_bound_2
  rw [hcard] at ideal_restriction_norm_bound
  push_cast at ideal_restriction_norm_bound ps_eq_z
  have hh := height_nonnegativity F z
  have hε : 1 / ((g : ℝ) + 40 + 1) * ht z ≤ 1 / 2 * ht z :=
    mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])) hh
  have h_eval_factorization : (E.card : ℝ) * ((g : ℝ) + 1) ≤ 40 * ((g : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hE (by positivity)
  linarith

end valuation_height_bounds_4.algebraic_height_bounds
