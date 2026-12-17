module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

private theorem weight_of_wt_eq_linear_combination (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, bounded_height_framework.diophantine_approximation_bounds_2.wt]

private theorem map_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_4 {w : Fin 2 → ℕ} {d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous w Ψ d) : (reduce_phi_mod_p p Ψ).IsWeightedHomogeneous w d := by
  intro m hm
  rw [reduce_phi_mod_p, coeff_map] at hm
  exact hΨ fun h0 => hm (by rw [h0, map_zero])

private theorem weighted_homogeneous_partial_derivative {w : Fin 2 → ℕ} {φ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem const_mul_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_2 {w : Fin 2 → ℕ} {φ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {n : ℕ} (c : base_ring_p p)
    (h : φ.IsWeightedHomogeneous w n) : (C c * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

private theorem Euler_relation_weighted_homogeneous {a b δ : ℕ} {f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) δ) :
    C (a : base_ring_p p) * (X 0 * pderiv 0 f) + C (b : base_ring_p p) * (X 1 * pderiv 1 f) = C (δ : base_ring_p p) * f := by
  have h := hf.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, bounded_height_framework.diophantine_approximation_bounds_2.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  simp only [map_natCast]
  linear_combination h

private theorem nat_cast_ne_zero_mod_p_weighted_homogeneity_frobenius_approximation {n : ℕ} (h0 : 0 < n) (h : n < p) : (n : base_ring_p p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (base_ring_p p) p]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

private theorem prime_divides_cancel_const {c : base_ring_p p} (hc : c ≠ 0) {π f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} (h : π ∣ C c * f) : π ∣ f := by
  have e : f = C c⁻¹ * (C c * f) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [e]
  exact dvd_mul_of_dvd_right h _

private theorem X0_is_prime : Prime (X 0 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (base_ring_p p))
  rw [← finSuccEquiv_X_zero (R := base_ring_p p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (base_ring_p p) 1).toMulEquiv).mp h

private theorem no_common_prime_implies_rel_prime {x y : mv_poly_ring_weighted_homogeneity_frobenius_approximation p}
    (h : ∀ π : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, Prime π → π ∣ x → π ∣ y → False) : IsRelPrime x y := by
  intro d hdx hdy
  by_contra hd
  by_cases moller_character_formula : d = 0
  · subst moller_character_formula
    exact h _ X0_is_prime (by rw [zero_dvd_iff.1 hdx]; exact dvd_zero _)
      (by rw [zero_dvd_iff.1 hdy]; exact dvd_zero _)
  · obtain ⟨π, hπ, pi_pderiv_commute⟩ := WfDvdMonoid.exists_irreducible_factor hd moller_character_formula
    exact h π (UniqueFactorizationMonoid.irreducible_iff_prime.1 hπ) (pi_pderiv_commute.trans hdx) (pi_pderiv_commute.trans hdy)

private theorem prime_divides_pderiv_implies_zero {q : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} (i : Fin 2) (h : q ∣ pderiv i q) : pderiv i q = 0 := by
  by_contra moller_character_formula
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    exact moller_character_formula (by simp)
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact moller_character_formula hr
  obtain ⟨m, hm⟩ := ne_zero_iff.1 moller_character_formula
  have hm1 : m i + 1 ≤ degreeOf i q := by
    rw [coeff_pderiv] at hm
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    exact h3
  have hi : 0 < degreeOf i q := by omega
  have hlt : degreeOf i (pderiv i q) < degreeOf i q := by
    rw [degreeOf_lt_iff hi]
    intro m' h_m_lt_z
    have h1 : (pderiv i q).coeff m' ≠ 0 := mem_support_iff.mp h_m_lt_z
    rw [coeff_pderiv] at h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h1))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  have h1 := degreeOf_mul_eq (n := i) zero_character_bounded_denominator hr0
  rw [← hr] at h1
  omega

private theorem squarefree_contradiction_with_prime_divisors {f π : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} (hf : Squarefree f) (hlt : ∀ m ∈ f.support, ∀ i, m i < p)
    (hπ : Prime π) (h : π ∣ f) (cubic_diophantine_bound_for_helper_fn : ∀ i, π ∣ pderiv i f) : False := by
  obtain ⟨g, rfl⟩ := h
  have hg : ¬ π ∣ g := fun hg => hπ.not_unit (hf π (mul_dvd_mul_left π hg))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (mul_zero π)
  have pi_ne_zero_2 := hπ.ne_zero
  have hd : ∀ i, pderiv i π = 0 := by
    intro i
    apply prime_divides_pderiv_implies_zero i
    have hi := cubic_diophantine_bound_for_helper_fn i
    simp only [Derivation.leibniz, smul_eq_mul] at hi
    have : π ∣ g * pderiv i π := (dvd_add_right (dvd_mul_right π _)).1 hi
    exact (hπ.dvd_or_dvd this).resolve_left hg
  have exp_nilpotent_intertiner : ∀ n ∈ π.support, ∀ i, n i = 0 := by
    intro n hn i
    by_contra hni
    have hle : n i ≤ degreeOf i π := monomial_le_degreeOf i hn
    have total_coeff_degree : degreeOf i (π * g) = degreeOf i π + degreeOf i g := degreeOf_mul_eq pi_ne_zero_2 hg0
    have h_degree_lt : degreeOf i (π * g) < p :=
      (degreeOf_lt_iff (Fact.out : p.Prime).pos).2 fun m hm => hlt m hm i
    have hc : (pderiv i π).coeff (n - Finsupp.single i 1) = 0 := by rw [hd i]; simp
    have hn' : n - Finsupp.single i 1 + Finsupp.single i 1 = n := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    rw [coeff_pderiv, hn'] at hc
    rcases mul_eq_zero.1 hc with h2 | h2
    · exact mem_support_iff.1 hn h2
    · have e : (n - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = n i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have h3 : ((n i : ℕ) : base_ring_p p) = 0 := by
        rw [← e]
        push_cast
        exact h2
      rw [CharP.cast_eq_zero_iff (base_ring_p p) p] at h3
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hni) h3
      omega
  have hc : π = C (π.coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · by_contra hc
      apply hm
      ext j
      show (0 : ℕ) = m j
      exact (exp_nilpotent_intertiner m (mem_support_iff.2 hc) j).symm
  have h0 : π.coeff 0 ≠ 0 := fun h0 => pi_ne_zero_2 (by rw [hc, h0, map_zero])
  apply hπ.not_unit
  rw [hc]
  exact (Ne.isUnit h0).map C

private theorem linear_factor_divides {ℓ f π : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} (hℓ : ℓ ≠ 0)
    (total_coeff_degree : ℓ.totalDegree ≤ 1) (hπ : Prime π) (h_pi_dvd_l : π ∣ ℓ) (mem_sup_witness : π ∣ f) : ℓ ∣ f := by
  obtain ⟨u, hu⟩ := h_pi_dvd_l
  obtain ⟨g, hg⟩ := mem_sup_witness
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hℓ hu
  have h_deriv_degree_le := totalDegree_mul_of_isDomain hπ.ne_zero hu0
  rw [← hu] at h_deriv_degree_le
  have pi_pderiv_commute : π.totalDegree ≠ 0 := by
    intro h0
    have hc := totalDegree_eq_zero_iff_eq_C.1 h0
    have hc0 : π.coeff 0 ≠ 0 := fun h => hπ.ne_zero (by rw [hc, h, map_zero])
    apply hπ.not_unit
    rw [hc]
    exact (Ne.isUnit hc0).map C
  have hc := totalDegree_eq_zero_iff_eq_C.1 (show u.totalDegree = 0 by omega)
  have hc0 : u.coeff 0 ≠ 0 := fun h => hu0 (by rw [hc, h, map_zero])
  obtain ⟨c, hc', hcu⟩ : ∃ c, c ≠ 0 ∧ u = C c := ⟨_, hc0, hc⟩
  subst hcu
  refine ⟨C c⁻¹ * g, ?_⟩
  rw [hg, hu, mul_assoc, ← mul_assoc (C c), ← C_mul, mul_inv_cancel₀ hc', C_1, one_mul]

private theorem weighted_homogeneous_degenerates_to_univariate {f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {δ : ℕ} (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt 1 1) δ)
    (rational_in_zmultiples_implies_zero : f ≠ 0) : ∃ g : Polynomial (base_ring_p p), g ≠ 0 ∧ g.natDegree ≤ δ ∧ ∀ s, g.eval s = eval ![1, s] f := by
  refine ⟨∑ m ∈ f.support, Polynomial.C (f.coeff m) * Polynomial.X ^ (m 1), ?_, ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := ne_zero_iff.1 rational_in_zmultiples_implies_zero
    intro hg
    have h := congrArg (fun g => Polynomial.coeff g (m₀ 1)) hg
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single m₀] at h
    · simp at h
      exact hm₀ h
    · intro m hm kernel_nonzero
      rw [if_neg, mul_zero]
      intro h1
      apply kernel_nonzero
      have e1 := hf (mem_support_iff.1 hm)
      have e2 := hf hm₀
      rw [weight_of_wt_eq_linear_combination] at e1 e2
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)
    · intro h
      exact absurd (mem_support_iff.2 hm₀) h
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have e := hf (mem_support_iff.1 hm)
    rw [weight_of_wt_eq_linear_combination] at e
    omega
  · intro s
    rw [eval_eq', Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [Fin.prod_univ_two]

end

theorem main_theorem_placeholder_weighted_homogeneity_frobenius_approximation (h_frobenius_approx_2 : product_divides_delta_weighted_homogeneity_frobenius_approximation_3) : two_relatively_prime_linear_forms_exist := by
  intro p _ a b δ Φ hD hG hp
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have h_det_norm_lower_bound := hD.sigma_tendsto_at_top
  have hiso : (reduce_phi_mod_p p Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) δ := map_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_4 hD.iso
  have hsq : Squarefree (reduce_phi_mod_p p Φ) := hG.1
  have hF0 : reduce_phi_mod_p p Φ ≠ 0 := hsq.ne_zero
  have hlt : ∀ m ∈ (reduce_phi_mod_p p Φ).support, ∀ i, m i < p := by
    intro m hm
    have h := hiso (mem_support_iff.1 hm)
    rw [weight_of_wt_eq_linear_combination] at h
    have h0 : m 0 ≤ m 0 * a := le_mul_of_one_le_right (Nat.zero_le _) ha
    have h1 : m 1 ≤ m 1 * b := le_mul_of_one_le_right (Nat.zero_le _) hb
    exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have hδ : (δ : base_ring_p p) ≠ 0 := nat_cast_ne_zero_mod_p_weighted_homogeneity_frobenius_approximation (by omega) (by omega)
  have hE := Euler_relation_weighted_homogeneous (p := p) hiso
  have hM : ∀ π : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, Prime π → π ∣ pderiv 0 (reduce_phi_mod_p p Φ) → π ∣ pderiv 1 (reduce_phi_mod_p p Φ) → False := by
    intro π hπ h0 h1
    have hF : π ∣ reduce_phi_mod_p p Φ := prime_divides_cancel_const hδ (by
      rw [← hE]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
    exact squarefree_contradiction_with_prime_divisors hsq hlt hπ hF (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  by_cases hab : a = b
  ·
    have imaginary_part_inequality : a = 1 := by
      have h := hD.frobenius_composition
      rw [← hab, Nat.coprime_self] at h
      exact h
    subst imaginary_part_inequality
    subst hab
    have fourier_parity := hE
    simp only [Nat.cast_one, map_one, one_mul] at fourier_parity
    have hw : ∀ l m : ZMod p, (computably_presentable_predicate_closure p l m Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt 1 1) (δ - 1) := by
      intro l m
      have h0 : (pderiv 0 (reduce_phi_mod_p p Φ)).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt 1 1) (δ - 1) :=
        weighted_homogeneous_partial_derivative hiso 0
      have h1 : (pderiv 1 (reduce_phi_mod_p p Φ)).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt 1 1) (δ - 1) :=
        weighted_homogeneous_partial_derivative hiso 1
      unfold computably_presentable_predicate_closure
      exact (const_mul_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_2 _ h0).add (const_mul_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_2 _ h1)
    have cone_satisfaction_2 : ∀ t : ZMod p, eval ![1, algebraMap (ZMod p) (base_ring_p p) t] (reduce_phi_mod_p p Φ) ≠ 0 →
        ∀ π : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, Prime π → π ∣ computably_presentable_predicate_closure p 1 t Φ → π ∣ reduce_phi_mod_p p Φ → False := by
      intro t homogeneous_form_eval_diophantine_approximation_main_2 π hπ hg hF
      obtain ⟨s, hs⟩ : ∃ s, algebraMap (ZMod p) (base_ring_p p) t = s := ⟨_, rfl⟩
      rw [hs] at homogeneous_form_eval_diophantine_approximation_main_2
      have hg' : computably_presentable_predicate_closure p 1 t Φ = pderiv 0 (reduce_phi_mod_p p Φ) + C s * pderiv 1 (reduce_phi_mod_p p Φ) := by
        simp only [computably_presentable_predicate_closure, map_one, one_mul, hs]
      rw [hg'] at hg
      have e : (C s * X 0 - X 1) * pderiv 1 (reduce_phi_mod_p p Φ) =
          X 0 * (pderiv 0 (reduce_phi_mod_p p Φ) + C s * pderiv 1 (reduce_phi_mod_p p Φ)) - C (δ : base_ring_p p) * reduce_phi_mod_p p Φ := by
        linear_combination (-1 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * fourier_parity
      have h' : π ∣ (C s * X 0 - X 1) * pderiv 1 (reduce_phi_mod_p p Φ) := by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hF _)
      rcases hπ.dvd_or_dvd h' with hl | h1
      · have nonneg_l : (C s * X 0 - X 1 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ≠ 0 := fun h => by
          simpa using congrArg (eval ![0, 1]) h
        have h_has_deriv_at : (C s * X 0 - X 1 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
        obtain ⟨G, hG'⟩ := linear_factor_divides nonneg_l h_has_deriv_at hπ hl hF
        apply homogeneous_form_eval_diophantine_approximation_main_2
        rw [hG']
        simp
      · have h0 : π ∣ pderiv 0 (reduce_phi_mod_p p Φ) := by
          have := dvd_sub hg (dvd_mul_of_dvd_right h1 (C s))
          simpa using this
        exact hM π hπ h0 h1
    obtain ⟨g, hg0, h_nat_degree_le_p, h_ev_recombine⟩ := weighted_homogeneous_degenerates_to_univariate hiso hF0
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    classical
    let good : ZMod p → Prop := fun t => ∀ π : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, Prime π → π ∣ computably_presentable_predicate_closure p 1 t Φ → π ∣ reduce_phi_mod_p p Φ → False
    have ht_result : (Finset.univ.filter fun t => ¬ good t).card ≤ δ := by
      have hsub : (Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (base_ring_p p)) ⊆
          g.roots.toFinset := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
        have ht' : ¬ good t := (Finset.mem_filter.1 ht).2
        have hz : eval ![1, algebraMap (ZMod p) (base_ring_p p) t] (reduce_phi_mod_p p Φ) = 0 := by
          by_contra h
          exact ht' (cone_satisfaction_2 t h)
        refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hg0).2 ?_)
        show g.eval _ = 0
        rw [h_ev_recombine]
        exact hz
      calc _ = ((Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (base_ring_p p))).card :=
            (Finset.card_image_of_injective _ (algebraMap (ZMod p) (base_ring_p p)).injective).symm
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ ≤ δ := h_nat_degree_le_p
    have hcard : 1 < (Finset.univ \ Finset.univ.filter fun t => ¬ good t).card := by
      rw [Finset.card_univ_diff, ZMod.card]
      omega
    have hmem : ∀ t ∈ (Finset.univ \ Finset.univ.filter fun t => ¬ good t), good t := by
      intro t ht
      by_contra h
      exact (Finset.mem_sdiff.1 ht).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨t₁, ht₁, t₂, ht₂, kernel_nonzero⟩ := Finset.one_lt_card.1 hcard
    refine ⟨1, t₁, 1, t₂, δ - 1, δ - 1, by omega, by omega, no_common_prime_implies_rel_prime (hmem t₁ ht₁),
      Or.inl rfl, hw 1 t₁, no_common_prime_implies_rel_prime (hmem t₂ ht₂), Or.inl rfl, hw 1 t₂,
      no_common_prime_implies_rel_prime fun π hπ h₁ h₂ => ?_⟩
    have h_cast_nonneg_4 : ∀ t : ZMod p, computably_presentable_predicate_closure p 1 t Φ =
        pderiv 0 (reduce_phi_mod_p p Φ) + C (algebraMap (ZMod p) (base_ring_p p) t) * pderiv 1 (reduce_phi_mod_p p Φ) := by
      intro t
      simp only [computably_presentable_predicate_closure, map_one, one_mul]
    rw [h_cast_nonneg_4] at h₁ h₂
    have hd : algebraMap (ZMod p) (base_ring_p p) t₁ - algebraMap (ZMod p) (base_ring_p p) t₂ ≠ 0 :=
      sub_ne_zero.2 fun h => kernel_nonzero ((algebraMap (ZMod p) (base_ring_p p)).injective h)
    have h1 : π ∣ pderiv 1 (reduce_phi_mod_p p Φ) := prime_divides_cancel_const hd (by
      have := dvd_sub h₁ h₂
      rw [map_sub, sub_mul]
      convert this using 1
      ring)
    have h0 : π ∣ pderiv 0 (reduce_phi_mod_p p Φ) := by
      have := dvd_sub h₁ (dvd_mul_of_dvd_right h1 (C (algebraMap (ZMod p) (base_ring_p p) t₁)))
      simpa using this
    exact hM π hπ h0 h1
  ·
    have hnot : ¬ (a = 1 ∧ b = 1) := fun h => hab (h.1.trans h.2.symm)
    obtain ⟨h_log_height_nonneg_4, hX1⟩ := hG.2.resolve_left hnot
    have haK : (a : base_ring_p p) ≠ 0 := nat_cast_ne_zero_mod_p_weighted_homogeneity_frobenius_approximation ha (by omega)
    have h_derivative_bound_4 : (b : base_ring_p p) ≠ 0 := nat_cast_ne_zero_mod_p_weighted_homogeneity_frobenius_approximation hb (by omega)
    have h_rel_bound_3 : IsRelPrime (pderiv 0 (reduce_phi_mod_p p Φ)) (reduce_phi_mod_p p Φ) := by
      refine no_common_prime_implies_rel_prime fun π hπ h0 hF => ?_
      have e : C (b : base_ring_p p) * (X 1 * pderiv 1 (reduce_phi_mod_p p Φ)) =
          C (δ : base_ring_p p) * reduce_phi_mod_p p Φ - C (a : base_ring_p p) * (X 0 * pderiv 0 (reduce_phi_mod_p p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 1 * pderiv 1 (reduce_phi_mod_p p Φ) := prime_divides_cancel_const h_derivative_bound_4 (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine hX1 (linear_factor_divides (fun h => ?_) (totalDegree_X 1).le hπ hx hF)
        simpa using congrArg (eval ![0, 1]) h
      · exact hM π hπ h0 hx
    have homogeneous_eval : IsRelPrime (pderiv 1 (reduce_phi_mod_p p Φ)) (reduce_phi_mod_p p Φ) := by
      refine no_common_prime_implies_rel_prime fun π hπ h1 hF => ?_
      have e : C (a : base_ring_p p) * (X 0 * pderiv 0 (reduce_phi_mod_p p Φ)) =
          C (δ : base_ring_p p) * reduce_phi_mod_p p Φ - C (b : base_ring_p p) * (X 1 * pderiv 1 (reduce_phi_mod_p p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 0 * pderiv 0 (reduce_phi_mod_p p Φ) := prime_divides_cancel_const haK (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine h_log_height_nonneg_4 (linear_factor_divides (fun h => ?_) (totalDegree_X 0).le hπ hx hF)
        simpa using congrArg (eval ![1, 0]) h
      · exact hM π hπ hx h1
    have h_pderiv_eq : computably_presentable_predicate_closure p 1 0 Φ = pderiv 0 (reduce_phi_mod_p p Φ) := by
      simp only [computably_presentable_predicate_closure, map_one, map_zero, one_mul, zero_mul, add_zero]
    have h_pderiv_eq_2 : computably_presentable_predicate_closure p 0 1 Φ = pderiv 1 (reduce_phi_mod_p p Φ) := by
      simp only [computably_presentable_predicate_closure, map_one, map_zero, one_mul, zero_mul, zero_add]
    refine ⟨1, 0, 0, 1, δ - a, δ - b, by omega, by omega, ?_, Or.inr (by simp), ?_, ?_, Or.inr (by simp),
      ?_, ?_⟩
    · rw [h_pderiv_eq]; exact h_rel_bound_3
    · rw [h_pderiv_eq]; exact weighted_homogeneous_partial_derivative hiso 0
    · rw [h_pderiv_eq_2]; exact homogeneous_eval
    · rw [h_pderiv_eq_2]; exact weighted_homogeneous_partial_derivative hiso 1
    · rw [h_pderiv_eq, h_pderiv_eq_2]
      exact no_common_prime_implies_rel_prime hM

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
