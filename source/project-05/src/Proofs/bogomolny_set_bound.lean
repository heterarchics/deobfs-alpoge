module
public import Proofs.algebraic_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

variable {F : Type} [Field F] [NumberField F]

private theorem height_one_spectrum_finite_exceptional_set (R : Finset F) {x : F} (hx : x ∉ R) :
    {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1}.Finite := by
  have hρ : ∀ ρ ∈ (R : Set F),
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F (x - ρ) < 1}.Finite := by
    intro ρ hρ
    have kernel_nonzero : x - ρ ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ hρ)
    refine (HeightOneSpectrum.Support.finite (𝓞 F) (x - ρ)⁻¹).subset fun v boolean_component_weight => ?_
    change 1 < v.valuation F (x - ρ)⁻¹
    rwa [Valuation.one_lt_val_iff _ (inv_ne_zero kernel_nonzero), inv_inv]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (R.finite_toSet.biUnion hρ)).subset ?_
  rintro v (boolean_component_weight | ⟨ρ, hρ, boolean_component_weight⟩)
  · exact Or.inl boolean_component_weight
  · exact Or.inr (Set.mem_biUnion hρ boolean_component_weight)

private theorem valuation_product_root_factorization (R : Finset F) (x : F)
    (v : HeightOneSpectrum (𝓞 F))
    (h : v.valuation F ((∏ ρ ∈ R, (X - C ρ)).eval x) < 1) :
    ∃ ρ ∈ R, v.valuation F (x - ρ) < 1 := by
  by_contra! hle
  simp only [eval_prod, eval_sub, eval_X, eval_C, map_prod] at h
  exact h.not_ge (Finset.one_le_prod hle)

private theorem product_eval_height_bound (R : Finset F) {x : F} (hx : x ∉ R) :
    normalized_log_height_at (∏ ρ ∈ R, (X - C ρ)) x ≤ normalized_log_height_avoiding R x := by
  classical
  have hB := height_one_spectrum_finite_exceptional_set R hx
  have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
      (1 < v.valuation F x ∨ v.valuation F ((∏ ρ ∈ R, (X - C ρ)).eval x) < 1) →
        1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1 := by
    rintro v (h | h)
    · exact Or.inl h
    · exact Or.inr (valuation_product_root_factorization R x v h)
  unfold normalized_log_height_at normalized_log_height_avoiding
  simp only [finsum_eq_if]
  refine div_le_div_of_nonneg_right (finsum_le_finsum ?_ ?_ fun v => ?_) (Nat.cast_nonneg _)
  · exact hB.subset fun v boolean_component_weight => hsub v (by_contra fun h => boolean_component_weight (ite_eq_right h))
  · exact hB.subset fun v boolean_component_weight => by_contra fun h => boolean_component_weight (ite_eq_right h)
  · split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (hsub v h₁) h₂
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

private theorem height_lower_bound_with_error {G : ℕ → ℕ} {g₀ g g₁ : ℕ} (H_product_rule : height_bound_polynomial_product_coefficients)
    (has_deriv_at_smul_single : univariate_bogomolny_bound F G g₀) (hg : g₀ ≤ g) (hgg : g ≤ g₁) (hg₁ : 2 ^ g * (g + 1) ≤ g₁)
    (R : Finset F) (hcard : R.card ≤ g) (hR : ∀ ρ ∈ R, ht ρ ≤ g) {x : F} (hx : x ∉ R) :
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ normalized_log_height_avoiding R x + G g₁ := by
  have total_coeff_degree : (∏ ρ ∈ R, (X - C ρ)).natDegree = R.card := by
    rw [Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card, Finset.card_val]
  have hP : poly_height_bounded_by g₁ (∏ ρ ∈ R, (X - C ρ)) := by
    refine ⟨total_coeff_degree.le.trans (hcard.trans hgg), fun k => ?_⟩
    have hk := H_product_rule F R.val g (Nat.cast_nonneg g) (fun r hr => hR r hr) k
    rw [← Finset.prod_eq_multiset_prod, Finset.card_val] at hk
    refine hk.trans ?_
    calc (2 : ℝ) ^ R.card * ((g : ℝ) + 1) ≤ 2 ^ g * ((g : ℝ) + 1) := by
          gcongr
          norm_num
      _ ≤ g₁ := by exact_mod_cast hg₁
  have hsep : (∏ ρ ∈ R, (X - C ρ)).Separable :=
    separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => h
  have heval : (∏ ρ ∈ R, (X - C ρ)).eval x ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro ρ hρ
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    rintro rfl
    exact hx hρ
  have key := has_deriv_at_smul_single g₁ _ (hg.trans hgg) hP hsep x heval
  rw [total_coeff_degree] at key
  have hε : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
  calc ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x
      ≤ ((R.card : ℝ) - 1 - 1 / ((g₁ : ℝ) + 1)) * ht x :=
        mul_le_mul_of_nonneg_right (by linarith) (height_elem_nonneg x)
    _ ≤ normalized_log_height_at (∏ ρ ∈ R, (X - C ρ)) x + G g₁ := key
    _ ≤ normalized_log_height_avoiding R x + G g₁ := by
        have := product_eval_height_bound R hx
        linarith

theorem univariate_implies_set_bound_main : univariate_implies_set_bound := by
  intro G G' hG H_product_rule F _ _ g₀ has_deriv_at_smul_single g R hg hcard hR x hx
  have hgg : g ≤ 2 ^ g * (g + 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ g.succ_pos)
  have h₁ : g + 1 ≤ G^[1] g := hG.1.lower_tail_sup g
  have h₂ : 2 ^ g ≤ G^[1] g := hG.1.two_pow_leq_growth (i := 0) le_rfl
  have h_thousand_le : G (2 ^ g * (g + 1)) ≤ G' g := hG.le (hG.1.iterate_bound_apply_g (hG.1.entropy_subadditive h₂ h₁)) (by norm_num)
  have := height_lower_bound_with_error H_product_rule has_deriv_at_smul_single hg hgg le_rfl R hcard hR hx
  have hcast : (G (2 ^ g * (g + 1)) : ℝ) ≤ G' g := by exact_mod_cast h_thousand_le
  linarith

end valuation_height_bounds_4.algebraic_height_bounds
