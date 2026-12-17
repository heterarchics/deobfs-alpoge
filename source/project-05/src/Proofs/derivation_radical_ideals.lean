module
public import Proofs.derivation_height_basis
public import Proofs.transcendence_degree_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.polynomial_derivations_and_radical_ideals
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def derivation_from_polynomials (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
  ∑ l, h l • pderiv l

theorem derivation_from_polynomials_apply (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (y : MvPolynomial (Fin (r + 1)) k) :
    derivation_from_polynomials h y = ∑ l, h l * pderiv l y := by
  rw [derivation_from_polynomials, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp [Derivation.coeFn_coe, Derivation.smul_apply]

theorem aeval_commutes_with_derivation (D : Derivation k K K) {x : Fin (r + 1) → K}
    {h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} (hh : ∀ l, aeval x (h l) = D (x l))
    (y : MvPolynomial (Fin (r + 1)) k) : aeval x (derivation_from_polynomials h y) = D (aeval x y) := by
  rw [derivation_from_polynomials_apply, derivation_extension_and_kernel_structure.module_end_int_poly_commute, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, hh, smul_eq_mul, mul_comm]

theorem ring_hom_factorization_derivation_valuation_restriction_tools_dup (Φ : ω.good_basis_structure_derivation_height_main o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) :
    ∃ h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ i l,
      aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b) := by
  have := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at this
  choose h hh using this
  exact ⟨h, hh⟩

theorem ratios_generate_full_field (Φ : ω.good_basis_structure_derivation_height_main o ξ) {b : Fin (r + 1)} (tail_in_ball : ξ b ≠ 0) :
    IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b) = ⊤ := by
  refine eq_top_iff.2 (Φ.adjoin ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨l, rfl⟩
  have hl : ξ l = (ξ l / ξ b) / (ξ o / ξ b) := by
    rw [Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1]
    field_simp
  rw [hl]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)

theorem radical_ideal_element_existence {S : Type} [CommRing S] [IsNoetherianRing S] {J p : Ideal S}
    (delta_bound_hypothesis : J.IsRadical) (hp : p ∈ J.minimalPrimes) : ∃ c, c ∉ p ∧ ∀ y ∈ p, c * y ∈ J := by
  classical
  haveI : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  have hc : ∃ c, c ∉ p ∧ ∀ q ∈ J.minimalPrimes, q ≠ p → c ∈ q := by
    by_contra hno
    push_neg at hno
    have hle : (hfin.toFinset.erase p).inf id ≤ p := fun c preservation => by
      by_contra hcp
      obtain ⟨q, hq, hqp, cq_ne_zero⟩ := hno c hcp
      exact cq_ne_zero ((Finset.inf_le (Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩) : _ ≤ id q) preservation)
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' ‹p.IsPrime›).1 hle
    obtain ⟨h_q_ne_zero_2, hqm⟩ := Finset.mem_erase.1 hq
    have mem_to_finset := hfin.mem_toFinset.1 hqm
    exact h_q_ne_zero_2 (le_antisymm hqp (hp.2 mem_to_finset.1 hqp))
  obtain ⟨c, hcp, cq_ne_zero⟩ := hc
  refine ⟨c, hcp, fun y hy => ?_⟩
  have e : J = sInf J.minimalPrimes := by rw [Ideal.sInf_minimalPrimes, delta_bound_hypothesis.radical]
  rw [e, Submodule.mem_sInf]
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_mem_left _ _ hy
  · exact Ideal.mul_mem_right _ _ (cq_ne_zero q hq hqp)

private theorem derivation_mod_prime_lemma {S : Type} [CommRing S] [Algebra k S] (δ : Derivation k S S) {p : Ideal S}
    [p.IsPrime] {c y : S} (hc : c ∉ p) (hy : y ∈ p) (h : δ (c * y) ∈ p) : δ y ∈ p := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have h3 := sub_mem h (Ideal.mul_mem_right (δ c) _ hy)
  rw [add_sub_cancel_right] at h3
  exact (‹p.IsPrime›.mem_or_mem h3).resolve_left hc

theorem derivation_preserves_minimal_primes {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {J p : Ideal S} (left_kernel_of_one_minus_eps : ∀ y ∈ J, δ y ∈ J) (delta_bound_hypothesis : J.IsRadical)
    (hp : p ∈ J.minimalPrimes) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  obtain ⟨c, hcp, hc⟩ := radical_ideal_element_existence delta_bound_hypothesis hp
  exact fun y hy => derivation_mod_prime_lemma δ hcp hy (hp.1.2 (left_kernel_of_one_minus_eps _ (hc y hy)))

theorem derivation_preserves_minimal_primes_extended {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {P p : Ideal S} {s : S} (hP : ∀ y ∈ P, δ y ∈ P) (delta_bound_hypothesis : (P ⊔ Ideal.span {s}).IsRadical)
    (hp : p ∈ (P ⊔ Ideal.span {s}).minimalPrimes) (hs : δ s ∈ p) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  have h_not_le_2 : P ⊔ Ideal.span {s} ≤ p := hp.1.2
  obtain ⟨c, hcp, hc⟩ := radical_ideal_element_existence delta_bound_hypothesis hp
  intro y hy
  obtain ⟨a, ha, t', ht', hat⟩ := Submodule.mem_sup.1 (hc y hy)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht'
  have homogeneous_submodule_as_span : s ∈ p := h_not_le_2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  refine derivation_mod_prime_lemma δ hcp hy ?_
  rw [← hat, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact add_mem (h_not_le_2 (Ideal.mem_sup_left (hP a ha)))
    (add_mem (Ideal.mul_mem_left _ _ hs) (Ideal.mul_mem_right _ _ homogeneous_submodule_as_span))

theorem trdeg_lower_bound_with_specialization [CharZero k] (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (tail_in_ball : ξ b ≠ 0) {h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hh : ∀ i l, aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b))
    {s : MvPolynomial (Fin (r + 1)) k} (hs : aeval (fun l => ξ l / ξ b) s ≠ 0)
    (delta_bound_hypothesis : (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical)
    (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L) (hx : def_specialization k (fun l => ξ l / ξ b) x)
    (hs0 : aeval x s = 0) (h_delta_nonneg : ∀ i, aeval x (derivation_from_polynomials (h i) s) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n := by
  classical
  have hδ : ∀ i y, aeval (fun l => ξ l / ξ b) (derivation_from_polynomials (h i) y) =
      Φ.D i (aeval (fun l => ξ l / ξ b) y) := fun i y => aeval_commutes_with_derivation (Φ.D i) (hh i) y
  have h_ker_aeval : ∀ i, ∀ y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K),
      derivation_from_polynomials (h i) y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := by
    intro i y hy
    rw [RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  haveI : (RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L)).IsPrime := RingHom.ker_isPrime _
  have hbound_2 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s} ≤
      RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L) :=
    sup_le (fun y hy => RingHom.mem_ker.2 (hx y (RingHom.mem_ker.1 hy)))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hs0))
  obtain ⟨p, hp, hpQ⟩ := Ideal.exists_minimalPrimes_le hbound_2
  haveI : p.IsPrime := hp.1.1
  have h_ker_le : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ p := le_sup_left.trans hp.1.2
  have homogeneous_submodule_as_span : s ∈ p := hp.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  have h_not_in_ker : s ∉ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := fun h' => hs (RingHom.mem_ker.1 h')
  have hnot : ¬ ∀ i, derivation_from_polynomials (h i) s ∈ p := by
    intro cubic_diophantine_bound_for_helper_fn
    have hst : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
      rw [← derivation_from_polynomials_apply]
      exact derivation_preserves_minimal_primes_extended (derivation_from_polynomials (h i)) (h_ker_aeval i) delta_bound_hypothesis hp (cubic_diophantine_bound_for_helper_fn i) y hy
    exact h_not_in_ker (transcendence_degree_linear_independence.prime_ideal_kernel_equality hρ Φ hb tail_in_ball (fun i l => (hh i l).symm) p h_ker_le hst homogeneous_submodule_as_span)
  have h1 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (transcendence_degree_linear_independence.variables_in_fraction_ring p))) := by
    by_contra hle
    push_neg at hle
    apply hnot
    intro i
    have e := tensor_product_transcendence_degree.transcendence_degree_polynomial_vanishing_transfer (transcendence_degree_linear_independence.variables_in_fraction_ring p) x
      (fun q hq => RingHom.mem_ker.1 (hpQ ((transcendence_degree_linear_independence.aeval_vanishes_iff_in_ideal p q).1 hq))) hle _ (h_delta_nonneg i)
    exact (transcendence_degree_linear_independence.aeval_vanishes_iff_in_ideal p _).1 e
  have h2 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range (transcendence_degree_linear_independence.variables_in_fraction_ring p))) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) := by
    by_contra hle
    push_neg at hle
    exact h_not_in_ker (RingHom.mem_ker.2 (tensor_product_transcendence_degree.transcendence_degree_polynomial_vanishing_transfer (fun l => ξ l / ξ b)
      (transcendence_degree_linear_independence.variables_in_fraction_ring p)
      (fun q hq => (transcendence_degree_linear_independence.aeval_vanishes_iff_in_ideal p q).2 (h_ker_le (RingHom.mem_ker.2 hq))) hle s
      ((transcendence_degree_linear_independence.aeval_vanishes_iff_in_ideal p s).2 homogeneous_submodule_as_span)))
  have h3 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) = Φ.n := by
    obtain ⟨t, y', hy'⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := K) Φ.adjoin
    obtain ⟨b', -⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (K := K) hy'
    have alternative_bound_from_bundle_holds : t = Φ.n := by
      have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis Φ.D)
      simpa using this
    rw [ratios_generate_full_field Φ tail_in_ball, IntermediateField.topEquiv.trdeg_eq, ← hy'.cardinalMk_eq_trdeg, Cardinal.mk_fin,
      alternative_bound_from_bundle_holds]
  rw [h3] at h2
  obtain ⟨B, hB⟩ := Cardinal.lt_aleph0.1 (h2.trans Cardinal.natCast_lt_aleph0)
  obtain ⟨A, hA⟩ := Cardinal.lt_aleph0.1 (h1.trans (h2.trans Cardinal.natCast_lt_aleph0))
  rw [hB] at h1 h2
  rw [hA] at h1 ⊢
  have h_coeff_eq_11 : A < B := by exact_mod_cast h1
  have h2' : B < Φ.n := by exact_mod_cast h2
  exact_mod_cast (show A + 2 ≤ Φ.n by omega)

end valuation_height_bounds_4.derivation_height_main.polynomial_derivations_and_radical_ideals
