import Proofs.witt_vector_valuation_filtration
import Proofs.filtered_submodule_aeval

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] (x : η → WittVector p S)

private theorem esymm_aeval_in_approximation_set {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ witt_vector_weight_submodule p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with h_b_le_n | h_b_le_n
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (hcard ▸ h_b_le_n)]
    simp
  have H_product_rule : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
    rw [hs, Multiset.map_map]; rfl
  have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
  rw [H_product_rule, hcard, Nat.sub_sub_self h_b_le_n] at hc
  obtain ⟨l, hl⟩ := he (N - b) (by omega)
  have quadratic_form_bound_by_rank : s.esymm b = (((-1) ^ b : ℤ) : S) * (x l).coeff 0 := by
    rw [← hl, hc, ← mul_assoc, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add,
      Even.neg_one_pow ⟨b, rfl⟩, one_mul]
  rw [quadratic_form_bound_by_rank]
  exact int_mul_mem_valuation _ (by simpa [monomial_weight] using coeff_in_finite_support_ideal K x ⟨(l, 0), hn⟩)

private theorem power_sum_in_approximation_set {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ witt_vector_weight_submodule p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  suffices key : MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      witt_vector_weight_submodule p K n x (a * ((p : ℝ) / p ^ n)) by
    simpa [MvPolynomial.psum] using key
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [MvPolynomial.psum] using int_mul_mem_valuation (N : ℤ) (one_mem_valuation p K n x)
  rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
  simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
  · have h := int_mul_mem_valuation ((-1) ^ (a + 1) * a) (esymm_aeval_in_approximation_set (K := K) x e hn he ha)
    push_cast at h
    refine valuation_monotone_witt_vector_valuation_filtration_2 p K n x ?_ h
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  · obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := Finset.mem_filter.1 hc
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
    have h_c_sq_bound_2 : 0 < c.1 ∧ c.1 < a := by simpa using norm_inv_two_complex_le_one
    have h := int_mul_mem_valuation ((-1) ^ c.1)
      (mul_mem_valuation (esymm_aeval_in_approximation_set (K := K) x e hn he h_c_sq_bound_2.1) (ih c.2 (by omega)))
    push_cast at h
    rw [← mul_assoc] at h
    refine valuation_monotone_witt_vector_valuation_filtration_2 p K n x ?_ h
    have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]

variable (K n) in
private def graded_span_submodule {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ witt_vector_weight_submodule p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

private theorem graded_submodule_monotone_valuation_filtration_witt_vectors {N : ℕ} (e : Fin N → S) : Monotone (graded_span_submodule K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, valuation_monotone_witt_vector_valuation_filtration_2 p K n x (by linarith) hs, rfl⟩

private theorem graded_submodule_contains_one {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ graded_span_submodule K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using one_mem_valuation p K n x, by funext i; simp⟩

private theorem graded_submodule_mul_valuation_filtration_witt_vectors {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ graded_span_submodule K n x e a) (hg : g ∈ graded_span_submodule K n x e b) :
    f * g ∈ graded_span_submodule K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [graded_span_submodule, graded_span_submodule, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t, valuation_monotone_witt_vector_valuation_filtration_2 p K n x (le_of_eq ?_)
    (mul_mem_valuation hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

private theorem graded_submodule_sum_in_witt_vector_set {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ graded_span_submodule K n x e γ) : ∑ i, f i ∈ witt_vector_weight_submodule p K n x γ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, s, hs, rfl⟩ := hf
    have h := mul_mem_valuation (power_sum_in_approximation_set x e hn he a) hs
    rw [add_sub_cancel, Finset.sum_mul] at h
    exact h
  | zero => simp
  | add f g _ _ hf hg => simpa [Finset.sum_add_distrib] using add_mem hf hg
  | smul c f _ hf => simpa [Finset.smul_sum] using Submodule.smul_mem _ c hf

end Roots

theorem witt_vector_transfer_valuation_filtration_witt_vectors {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n N : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) {k : ℝ}
    (hn : 0 < n) (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {y : Fin N → S}
    (hy : y ∈ witt_vector_weight_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k) :
    ∑ i, y i ∈ witt_vector_weight_submodule p K n x k := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine graded_submodule_sum_in_witt_vector_set x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine aeval_weighted_filtration.aeval_in_filtered_submodule_aeval_weighted_filtration (graded_span_submodule K n x e) (graded_submodule_monotone_valuation_filtration_witt_vectors x e)
    (graded_submodule_contains_one x e) (fun _ _ _ _ => graded_submodule_mul_valuation_filtration_witt_vectors x e)
    (fun v => (1 : Option η → ℝ) v.1.1 * monomial_weight p v) _ ?_ Q k fun m hm => mem_closed_sublevel_iff.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, valuation_monotone_witt_vector_valuation_filtration_2 p K n x (le_of_eq (by simp [monomial_weight]))
        (one_mem_valuation p K n x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by simpa [monomial_weight] using coeff_in_finite_support_ideal K x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors
