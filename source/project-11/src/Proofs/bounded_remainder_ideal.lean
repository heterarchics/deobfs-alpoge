import Proofs.weighted_normal_form

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma coeff_support_decomposition_weighted_degree_support_2 {c d : Polynomial (MvPolynomial σ K)} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma weight_bound_additive_weighted_degree_support {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : nested_poly_weight_bounded w u F y) (hF' : nested_poly_weight_bounded w u F' y) : nested_poly_weight_bounded w u (F + F') y := by
  classical
  intro β i m hm
  have bound_add_diophantine_approximation_bounds_7 : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [bound_add_diophantine_approximation_bounds_7] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma weight_bound_negation {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : nested_poly_weight_bounded w u F y) : nested_poly_weight_bounded w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma weight_bound_monomial {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    nested_poly_weight_bounded w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def bounded_remainder_modulo_ideal (w : σ → ℕ) (u a : φ → ℕ) (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ nested_poly_weight_bounded w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma zero_has_bounded_remainder : bounded_remainder_modulo_ideal w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma bounded_remainder_modulo_ideal.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : bounded_remainder_modulo_ideal w u a G y F) (hF' : bounded_remainder_modulo_ideal w u a G y F') : bounded_remainder_modulo_ideal w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, h_ring_2, r_eq_aeval_ratio⟩ := hF
  obtain ⟨R', hR', h_prime_ring_exists, h_r'_prop⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, weight_bound_additive_weighted_degree_support r_eq_aeval_ratio h_r'_prop⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem h_ring_2 h_prime_ring_exists

private lemma bounded_remainder_modulo_ideal.tag_negate {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : bounded_remainder_modulo_ideal w u a G y F) : bounded_remainder_modulo_ideal w u a G y (-F) := by
  obtain ⟨R, hR, h_ring_2, r_eq_aeval_ratio⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, weight_bound_negation r_eq_aeval_ratio⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem h_ring_2

private lemma bounded_remainder_modulo_ideal.predicate_mod_ideal {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : bounded_remainder_modulo_ideal w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) : bounded_remainder_modulo_ideal w u a G y F := by
  obtain ⟨R, hR, h_ring_2, r_eq_aeval_ratio⟩ := hF'
  refine ⟨R, hR, ?_, r_eq_aeval_ratio⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h h_ring_2

private lemma predicate_sum {ι : Type} (s : Finset ι) (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, bounded_remainder_modulo_ideal w u a G y (F i)) : bounded_remainder_modulo_ideal w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => bounded_remainder_modulo_ideal.add) zero_has_bounded_remainder hF

private lemma predicate_monomial {g : ℕ} (hG : regular_sequence_weight_condition u a g G) (h_thousand_le : ∀ v, nested_poly_weight_bounded w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) → bounded_remainder_modulo_ideal w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c beta_prime_bound hc
  by_cases height_product_bound_height_invariance_and_dependence : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, weight_bound_monomial hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact height_product_bound_height_invariance_and_dependence
  push Not at height_product_bound_height_invariance_and_dependence
  obtain ⟨v, boolean_component_weight⟩ := height_product_bound_height_invariance_and_dependence
  obtain ⟨hav, ideal_restriction_norm_bound⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) := (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr boolean_component_weight)).symm
  have weight_diff_eq_g : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : bounded_remainder_modulo_ideal w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine predicate_sum _ _ fun γ hγ => ?_
    have h_n := ideal_restriction_norm_bound γ hγ
    have kernel_nonzero : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at h_n
      exact lt_irrefl _ h_n
    have coeff_equality : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, kernel_nonzero]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← beta_prime_bound, map_add, weight_diff_eq_g]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := coeff_support_decomposition_weighted_degree_support_2 hm
    have h₁ := hc j m₁ hm₁
    have h₂ := h_thousand_le v γ k m₂ (coeff_equality ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.tag_negate.predicate_mod_ideal ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem weighted_normal_form_preservation_instance : weighted_normal_form_preservation := by
  intro σ φ K _ _ w u a g y G F hG h_thousand_le hF
  classical
  rw [as_sum F]
  exact predicate_sum _ _ fun β _ => predicate_monomial hG h_thousand_le _ β _ rfl fun i m hm => hF β i m hm

end bounded_height_framework.weighted_degree_support
