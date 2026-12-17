module

public import Proofs.algebraic_height_bounds_lift
public import Proofs.height_galois_invariance
public import Proofs.valuation_height_properties

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

private theorem eval_vanishes_monotone {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R}
    (h : bounded_algebraic_dependence e t) (he : e ≤ e') : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

open scoped Classical in
theorem main_result_galois_height : lift_preserves_galois_height_property := by
  intro G G' hL H_product_rule h_factorization_7 g F _ _ τ p hF hp hp0 hph z hsq
  have hG := hL.1
  have hB : G (g + 4) ≤ G^[5] g := hG.iterate_bound_apply_g (hG.iterate_growth_bound_growing_function_iteration_bounds 4 g)
  have hgB : g + 4 ≤ G (g + 4) := (Nat.le_add_right _ 2).trans (hG.grows_at_least_b_plus_two _)
  have pow_k_eq_16 : 16 ≤ G^[5] g :=
    hG.up ((by norm_num : 16 ≤ 1000).trans (hG.thousand_le_double_iterate g)) (by norm_num)
  have h_aux_5 : 16 * G (g + 4) ≤ G' g := hL.le (hG.entropy_subadditive pow_k_eq_16 hB) (by norm_num)
  have h_g_le_n_2 : (g : ℝ) ≤ ((g + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right g 4
  have height_galois_inv := height_galois_invariance_theorem F τ
  have hτ : Function.Injective fun i => τ (p i) := τ.injective.comp hp
  by_cases hz : ∃ i, z = p i
  ·
    obtain ⟨i, rfl⟩ := hz
    right
    have : (g : ℝ) ≤ G' g := by exact_mod_cast (by omega : g ≤ 16 * G (g + 4)).trans h_aux_5
    exact (hph i).trans this
  push Not at hz
  have h_z_pow_eq : z ∉ Finset.univ.image p := by simpa [eq_comm] using hz
  have h_nonvanish_2 : τ z ∉ Finset.univ.image fun i => τ (p i) := by
    simpa [τ.injective.eq_iff, eq_comm] using hz
  have hcard : (Finset.univ.image p).card = 4 := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have witness_2 : (Finset.univ.image fun i => τ (p i)).card = 4 := by
    rw [Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin]
  have h_dual_compatibility := H_product_rule (g + 4) F (Finset.univ.image p) (Finset.univ.image fun i => τ (p i))
    (hF.mono (Nat.le_add_right g 4)) (Finset.univ_nonempty.image _)
    (Finset.univ_nonempty.image _) (by simpa using hp0)
    (by simpa using hp0) (by omega) (by omega)
    (by simpa using fun i => (hph i).trans h_g_le_n_2)
    (by simpa [height_galois_inv] using fun i => (hph i).trans h_g_le_n_2) z h_z_pow_eq (τ z) h_nonvanish_2
  rcases h_dual_compatibility with hex | h_dual_compatibility
  · exact Or.inl (eval_vanishes_monotone hex (by omega))
  right
  have deg_sum_le := h_factorization_7 (g + 4) F 4 p (fun i => τ (p i)) (by norm_num) (by omega) hp hτ
    (fun i => (hph i).trans h_g_le_n_2) (fun i => by rw [height_galois_inv]; exact (hph i).trans h_g_le_n_2) z (τ z) hz
    (fun i h => hz i (τ.injective h)) (fun i => by simpa only [map_sub] using hsq i)
  simp only [← map_sub, height_galois_inv] at deg_sum_le
  rw [hcard, witness_2, height_galois_inv] at h_dual_compatibility
  have hdiff : ∑ i, diophantine_approximation_height_bounds.ht (z - p i) ≤ ∑ i : Fin 4, (ht z + g + Real.log 2) :=
    Finset.sum_le_sum fun i _ => (valuation_height_bounds_4.ht_sub_le z (p i)).trans (by linarith [hph i])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff
  set ε : ℝ := 1 / (((g + 4 : ℕ) : ℝ) + 1) with hε
  have h_frac_lt_five : ε ≤ 1 / 5 := by
    rw [hε]
    gcongr
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hh := valuation_height_bounds_4.height_elem_nonneg z
  have h_witt_vector_def : ε * ht z ≤ 1 / 5 * ht z := mul_le_mul_of_nonneg_right h_frac_lt_five hh
  have h_b_le_c_n : (g : ℝ) + 4 ≤ G (g + 4) := by exact_mod_cast hgB
  have hfin : (16 * G (g + 4) : ℝ) ≤ G' g := by exact_mod_cast h_aux_5
  have nonvanishing_log_representation := Real.log_two_lt_d9
  push_cast at h_dual_compatibility deg_sum_le hfin
  linarith

end valuation_height_bounds_4.algebraic_height_bounds
