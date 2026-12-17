module
public import Proofs.j_invariant_height_bound
public import Proofs.height_one_weighted_bounds

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem valuation_decomposition_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ∃ a : ℤ, v.valuation F x = WithZero.exp a ∧ valuation_log_at v x = -a :=
  ⟨WithZero.log (v.valuation F x), (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm, rfl⟩

private theorem nonzero_valuation_finite_valuation_height_bounds_5 (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | valuation_log_at v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_at]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset fun v boolean_component_weight => ?_
  obtain ⟨a, ha, ho⟩ := valuation_decomposition_valuation_height_bounds_5 v hx
  have ha0 : a ≠ 0 := by
    rw [Set.mem_ofPred_eq, ho] at boolean_component_weight
    omega
  rcases lt_or_gt_of_ne ha0 with h | h
  · refine Or.inr (show 1 < v.valuation F x⁻¹ from ?_)
    rw [map_inv₀, ha, ← WithZero.exp_neg, WithZero.one_lt_exp_iff]
    omega
  · refine Or.inl (show 1 < v.valuation F x from ?_)
    rw [ha, WithZero.one_lt_exp_iff]
    exact h

private theorem height_one_nonneg_iff_valuation_le_one (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    0 ≤ valuation_log_at v x ↔ v.valuation F x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_at]
  obtain ⟨a, ha, ho⟩ := valuation_decomposition_valuation_height_bounds_5 v hx
  rw [ho, ha, WithZero.exp_le_one_iff]
  omega

private theorem nonneg_at_j_from_j_minus_1728 (v : HeightOneSpectrum (𝓞 F)) {j : F}
    (h : 0 < valuation_log_at v (j - 1728)) : 0 ≤ valuation_log_at v j := by
  rw [height_one_nonneg_iff_valuation_le_one]
  have h1 := (height_one_nonneg_iff_valuation_le_one v (j - 1728)).1 h.le
  have h2 : v.valuation F (algebraMap (𝓞 F) F 1728) ≤ 1 := v.valuation_le_one _
  rw [map_ofNat] at h2
  calc v.valuation F j = v.valuation F ((j - 1728) + 1728) := by rw [sub_add_cancel]
    _ ≤ max (v.valuation F (j - 1728)) (v.valuation F 1728) := Valuation.map_add _ _ _
    _ ≤ 1 := max_le h1 h2

private theorem valuation_of_divisor (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : valuation_log_at v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F n) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact h
  rw [map_natCast] at h1
  simp [valuation_log_at, h1]

private theorem j_or_j_minus_1728_nonzero_valuation {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : good_reduction_or_nondivisibility v j) : valuation_log_at v j ≠ 0 ∨ valuation_log_at v (j - 1728) ≠ 0 := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h.ne
  · exact Or.inl h.ne'
  · exact Or.inr h.ne'

private theorem finsum_subset_monotone {α : Type*} {s t : Set α} (g : α → ℝ) (hg : ∀ v, 0 ≤ g v)
    (ht : t.Finite) (hst : s ⊆ t) :
    ∑ᶠ v ∈ s, g v ≤ ∑ᶠ v ∈ t, g v := by
  rw [← Set.union_sdiff_cancel hst, finsum_mem_union Set.disjoint_sdiff_right (ht.subset hst)
    (ht.subset Set.sdiff_subset)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ => hg v)

theorem main_height_inequality_valuation_height_bounds_5 (j₁ j₂ : F) (p M : ℕ) (hM : 1 ≤ M) :
    sum_abs_norms_div_degree (good_reduction_set (6 * p) j₁) + sum_abs_norms_div_degree (bounded_valuation_set (6 * p) M j₁) ≤
      restricted_height_sum_two_j M p j₁ j₂ +
        sum_abs_norms_div_degree {v : HeightOneSpectrum (𝓞 F) | valuation_log_at v j₂ ≤ -(M : ℤ)} := by
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hg : ∀ v, 0 ≤ g v := fun v => log_natCast_nonneg _
  set A := good_reduction_set (6 * p) j₁
  set B := bounded_valuation_set (6 * p) M j₁
  set S₁ : Set (HeightOneSpectrum (𝓞 F)) := {v | valuation_log_at v (6 * p : F) = 0 ∧
    -(M : ℤ) < valuation_log_at v j₁ ∧ -(M : ℤ) < valuation_log_at v j₂ ∧ (good_reduction_or_nondivisibility v j₁ ∨ good_reduction_or_nondivisibility v j₂)}
  set S₂ : Set (HeightOneSpectrum (𝓞 F)) := {v | valuation_log_at v j₂ ≤ -(M : ℤ)} with h_s2_def
  have hS₂ : S₂.Finite := (nonzero_valuation_finite_valuation_height_bounds_5 j₂).subset fun v boolean_component_weight => by
    simp only [h_s2_def, Set.mem_ofPred_eq] at boolean_component_weight ⊢
    omega
  have hS₁ : S₁.Finite := by
    refine (((nonzero_valuation_finite_valuation_height_bounds_5 j₁).union (nonzero_valuation_finite_valuation_height_bounds_5 (j₁ - 1728))).union
      ((nonzero_valuation_finite_valuation_height_bounds_5 j₂).union (nonzero_valuation_finite_valuation_height_bounds_5 (j₂ - 1728)))).subset fun v boolean_component_weight => ?_
    rcases boolean_component_weight.2.2.2 with h | h
    · exact Or.inl (j_or_j_minus_1728_nonzero_valuation h)
    · exact Or.inr (j_or_j_minus_1728_nonzero_valuation h)
  have hprime : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      valuation_log_at v (6 * p : F) = 0 := fun v h => by
    have h1 := valuation_of_divisor v h
    push_cast at h1
    exact h1
  have hsplit : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      -(M : ℤ) < valuation_log_at v j₁ → good_reduction_or_nondivisibility v j₁ → v ∈ S₁ ∪ S₂ := fun v hn hlt homogeneous_submodule_as_span => by
    by_cases h₂ : -(M : ℤ) < valuation_log_at v j₂
    · exact Or.inl ⟨hprime v hn, hlt, h₂, Or.inl homogeneous_submodule_as_span⟩
    · exact Or.inr (show valuation_log_at v j₂ ≤ -(M : ℤ) by omega)
  have h_deficiency_nonneg : ∀ v ∈ A, 0 ≤ valuation_log_at v j₁ := fun v boolean_component_weight => by
    rcases boolean_component_weight.2 with h | h | h
    · omega
    · omega
    · exact nonneg_at_j_from_j_minus_1728 v (by omega)
  have hsub : A ∪ B ⊆ S₁ ∪ S₂ := by
    rintro v (boolean_component_weight | boolean_component_weight)
    · refine hsplit v boolean_component_weight.1 (by have := h_deficiency_nonneg v boolean_component_weight; omega) ?_
      rcases boolean_component_weight.2 with h | h | h
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [h]; decide⟩)
    · obtain ⟨hn, h0, hlt⟩ := boolean_component_weight
      exact hsplit v hn (by omega) (Or.inl (by omega))
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro v h_exists_poly h_mu_prop_2
    have := h_deficiency_nonneg v h_exists_poly
    have := h_mu_prop_2.2.1
    omega
  have hfin : (S₁ ∪ S₂).Finite := hS₁.union hS₂
  have hA : A.Finite := hfin.subset (Set.subset_union_left.trans hsub)
  have hB : B.Finite := hfin.subset (Set.subset_union_right.trans hsub)
  unfold sum_abs_norms_div_degree restricted_height_sum_two_j
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change (∑ᶠ v ∈ A, g v) + ∑ᶠ v ∈ B, g v ≤ (∑ᶠ v ∈ S₁, g v) + ∑ᶠ v ∈ S₂, g v
  rw [← finsum_mem_union hdisj hA hB, ← finsum_mem_union_inter hS₁ hS₂]
  refine (finsum_subset_monotone g hg hfin hsub).trans (le_add_of_nonneg_right ?_)
  exact finsum_nonneg fun v => finsum_nonneg fun _ => hg v

theorem symmetric_valuation_height_bounds_5 (M p : ℕ) (j₁ j₂ : F) :
    restricted_height_sum_two_j M p j₁ j₂ = restricted_height_sum_two_j M p j₂ j₁ := by
  unfold restricted_height_sum_two_j
  congr 1
  refine finsum_congr fun v => ?_
  have h : (valuation_log_at v (6 * p : F) = 0 ∧ -(M : ℤ) < valuation_log_at v j₁ ∧ -(M : ℤ) < valuation_log_at v j₂ ∧
      (good_reduction_or_nondivisibility v j₁ ∨ good_reduction_or_nondivisibility v j₂)) ↔ (valuation_log_at v (6 * p : F) = 0 ∧
      -(M : ℤ) < valuation_log_at v j₂ ∧ -(M : ℤ) < valuation_log_at v j₁ ∧ (good_reduction_or_nondivisibility v j₂ ∨ good_reduction_or_nondivisibility v j₁)) := by
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨a, c, b, d.symm⟩
  rw [h]

end valuation_height_bounds_3
