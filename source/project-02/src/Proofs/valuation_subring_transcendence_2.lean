import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_subring_transcendental_adjoin
open Polynomial IntermediateField Module
open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem adjunction_of_inverse_eq_adjunction (u : K) : k⟮u⁻¹⟯ = k⟮u⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k u)
  · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self k u⁻¹)

theorem aeval_fin_bot_in_adjoin (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (frame_derivative_formula : v ∈ Q) (p : k[X]) : aeval v p ∈ Q := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hQ c) (pow_mem frame_derivative_formula n)

theorem val_algebraMap_eq_id (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {c : k}
    (hc : c ≠ 0) : Q.valuation (algebraMap k K c) = 1 := by
  have h1 := (Q.valuation_le_one_iff _).2 (hQ c⁻¹)
  have h0 : Q.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h1
  exact le_antisymm ((Q.valuation_le_one_iff _).2 (hQ c)) ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h1)

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (frame_derivative_formula : Q.valuation v < 1) (q : k[X]) (hq : q.coeff 0 ≠ 0) : Q.valuation (aeval v q) = 1 := by
  have h_zmod2 : v ∈ Q := (Q.valuation_le_one_iff _).1 frame_derivative_formula.le
  conv_lhs => rw [← divX_mul_X_add q]
  rw [map_add, map_mul, aeval_X, aeval_C, Valuation.map_add_eq_of_lt_right, val_algebraMap_eq_id Q hQ hq]
  rw [val_algebraMap_eq_id Q hQ hq, map_mul]
  calc _ ≤ 1 * Q.valuation v := by
        rw [one_mul]
        exact mul_le_of_le_one_left' ((Q.valuation_le_one_iff _).2 (aeval_fin_bot_in_adjoin Q hQ h_zmod2 _))
    _ < 1 := by rw [one_mul]; exact frame_derivative_formula

theorem mem_R_iff_zero (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (cons_le_sum_pairs : v ≠ 0) (frame_derivative_formula : Q.valuation v < 1) (a b : ℕ) (r s : k[X]) (hr : r.coeff 0 ≠ 0)
    (hs : s.coeff 0 ≠ 0) : v ^ a * aeval v r / (v ^ b * aeval v s) ∈ Q ↔ b ≤ a := by
  rw [← Q.valuation_le_one_iff, map_div₀, map_mul, map_mul, map_pow, map_pow,
    valuation_commutes_with_aeval_algebraic_independence_derivations_2 Q hQ frame_derivative_formula r hr, valuation_commutes_with_aeval_algebraic_independence_derivations_2 Q hQ frame_derivative_formula s hs, mul_one, mul_one]
  have h0 : 0 < Q.valuation v := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 cons_le_sum_pairs)
  rw [div_le_one₀ (pow_pos h0 _), pow_le_pow_iff_right_of_lt_one₀ h0 frame_derivative_formula]

theorem polynomial_factor_X_power (p : k[X]) (hp : p ≠ 0) :
    ∃ (a : ℕ) (q : k[X]), p = (Polynomial.X : k[X]) ^ a * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  exact ⟨_, q, by simpa using h, fun h0 => hn (by simpa using X_dvd_iff.2 h0)⟩

theorem comap_membership_equivalence {v : K} (hK : k⟮v⟯ = ⊤) (Q P : ValuationSubring K)
    (hQ : ∀ a : k, algebraMap k K a ∈ Q) (hP : ∀ a : k, algebraMap k K a ∈ P) (cons_le_sum_pairs : v ≠ 0)
    (h_zmod2 : Q.valuation v < 1) (neg_j_matrix_linear_form : P.valuation v < 1) (y : K) (hy : y ∈ Q) : y ∈ P := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k y).1 (by rw [hK]; exact mem_top)
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨a, r', rfl, hr'⟩ := polynomial_factor_X_power r hr
  obtain ⟨b, s', rfl, hs'⟩ := polynomial_factor_X_power s hs
  simp only [map_mul, map_pow, aeval_X] at hy ⊢
  exact (mem_R_iff_zero P hP cons_le_sum_pairs neg_j_matrix_linear_form a b r' s' hr' hs').2 ((mem_R_iff_zero Q hQ cons_le_sum_pairs h_zmod2 a b r' s' hr' hs').1 hy)


theorem inverse_valuation_lt_one_outside (Q : ValuationSubring K) {u : K} (hu : u ∉ Q) : Q.valuation u⁻¹ < 1 := by
  have h1 : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  refine lt_of_le_of_ne ((Q.valuation_le_one_iff _).2 h1) fun h => hu ?_
  rw [← Q.valuation_le_one_iff, ← inv_inv u, map_inv₀, h, inv_one]

theorem constant_map_order_zero (j : K →ₐ[k] k⸨X⸩) (c : k) : (j (algebraMap k K c)).order = 0 := by
  rw [j.commutes, LaurentSeries.algebraMap_apply]; exact HahnSeries.order_C

theorem valuation_order_inv (j : K →ₐ[k] k⸨X⸩) {y : K} (hy : y ≠ 0) : (j y⁻¹).order = -(j y).order := by
  have h1 : j y ≠ 0 := (map_ne_zero j).2 hy
  have h2 : j y⁻¹ ≠ 0 := (map_ne_zero j).2 (inv_ne_zero hy)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hy, map_one, HahnSeries.order_one] at this
  omega

theorem negative_order_implies_specialization (h_weighted_homog_sum : discrete_valuation_rings_and_embeddings) (j : K →ₐ[k] k⸨X⸩) {u : K} (hu : k⟮u⟯ = ⊤)
    (ho : (j u).order < 0) : height_bound_conjectures_2.Field.field_membership_via_valuation_subring j u := by
  obtain ⟨good_pair_structure_good_pair_approximation, -, h_coset_prop⟩ := (h_weighted_homog_sum k K).2 j
  have h_good_pair_approximation : ∀ a : k, algebraMap k K a ∈ good_pair_structure_good_pair_approximation := fun a => (h_coset_prop _).1 (by rw [constant_map_order_zero])
  have hu0 : u ≠ 0 := by rintro rfl; simp at ho
  have h_not_good : u ∉ good_pair_structure_good_pair_approximation := fun h => absurd ((h_coset_prop u).2 h) (not_le.2 ho)
  rintro P hP ⟨y, h_y_exists_8, hy⟩
  by_contra hu'
  have := comap_membership_equivalence (by rw [adjunction_of_inverse_eq_adjunction]; exact hu) P good_pair_structure_good_pair_approximation hP h_good_pair_approximation (inv_ne_zero hu0)
    (inverse_valuation_lt_one_outside P hu') (inverse_valuation_lt_one_outside good_pair_structure_good_pair_approximation h_not_good) y h_y_exists_8
  exact absurd ((h_coset_prop y).2 this) (not_le.2 hy)

theorem adjoin_singleton_integral_eq {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    convex_closure k u = Algebra.adjoin k {u} := by
  let R := Algebra.adjoin k {u}
  let e : k[X] ≃ₐ[k] R := (AlgEquiv.ofInjective (aeval u) (transcendental_iff_injective.1 ht)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k u).symm)
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff k z).1 (by rw [hu]; exact mem_top)
    exact ⟨⟨_, aeval_mem_adjoin_singleton k u⟩, ⟨_, aeval_mem_adjoin_singleton k u⟩, h⟩
  have hb := IsIntegrallyClosed.integralClosure_eq_bot R K
  ext x
  change x ∈ integralClosure R K ↔ x ∈ R
  rw [hb, Algebra.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem inverse_of_transcendental_is_transcendental_valuation_subring_transcendental_adjoin {u : K} (ht : Transcendental k u) : Transcendental k u⁻¹ :=
  fun h => ht (IsAlgebraic.inv_iff.1 h)

theorem inverse_power_times_aeval_in_adjoin_span {u : K} (hu0 : u ≠ 0) (n : ℕ) (p : k[X]) :
    u⁻¹ ^ n * aeval u p ∈
      (Algebra.adjoin k {u}).toSubmodule ⊔ (Algebra.adjoin k {u⁻¹}).toSubmodule := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add]; exact add_mem hp hq
  | monomial i c =>
    rw [aeval_monomial]
    rcases le_total n i with h | h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      apply Submodule.mem_sup_left
      have : u⁻¹ ^ n * (algebraMap k K c * u ^ (n + m)) = algebraMap k K c * u ^ m := by
        rw [pow_add, inv_pow]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k u) m)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      apply Submodule.mem_sup_right
      have : u⁻¹ ^ (i + m) * (algebraMap k K c * u ^ i) = algebraMap k K c * u⁻¹ ^ m := by
        rw [pow_add, inv_pow, inv_pow]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k u⁻¹) m)

theorem transcendental_adic_tower_top {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    purely_transcendental k K := by
  refine ⟨⟨u, ht, Module.finite_of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.2 hu]; omega)⟩,
    fun x hx => ?_⟩
  have hi : IsIntegral (Algebra.adjoin k {u}) x := hx.isIntegral.tower_top
  have hx' : x ∈ Algebra.adjoin k {u} := by
    rw [← adjoin_singleton_integral_eq ht hu]; exact hi
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  by_cases hp : p.natDegree = 0
  · exact ⟨p.coeff 0, by rw [eq_C_of_natDegree_eq_zero hp]; simp⟩
  · have hp0 : p ≠ 0 := fun h => hp (by simp [h])
    exact absurd (IsAlgebraic.of_aeval p hp
      (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 hp0)) hx) ht

theorem alg_equiv_transfer_property_g [PerfectField k] (hB : extended_structure_field_extension_valuation) {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    height_bound_conjectures_2.transcendental_growth_condition k K 0 := by
  have hF := transcendental_adic_tower_top ht hu
  have hu0 : u ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have h_intro_22 := hB.transcendental_valuation k K hF.1 u ht
  obtain ⟨-, hH⟩ := (hB.field_valuation_2 k K).2 hF
  obtain ⟨-, hr⟩ := hH _ _ h_intro_22.1
  refine ((hB.field_valuation_2 k K).1 0).2 ⟨hF, ?_⟩
  rw [← hr]
  have : Subsingleton (H (convex_closure k u) (convex_closure k u⁻¹)) := by
    apply Submodule.Quotient.subsingleton_iff.2
    apply Submodule.comap_subtype_eq_top.2
    intro x hx
    obtain ⟨n, hn⟩ := (h_intro_22.2.2.1 x).1 hx
    rw [adjoin_singleton_integral_eq ht hu, Algebra.adjoin_singleton_eq_range_aeval] at hn
    obtain ⟨p, hp⟩ := hn
    have hx' : x = u⁻¹ ^ n * aeval u p := by
      have hp' : aeval u p = u ^ n * x := hp
      rw [hp', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul]
    rw [hx', adjoin_singleton_integral_eq ht hu, adjoin_singleton_integral_eq (inverse_of_transcendental_is_transcendental_valuation_subring_transcendental_adjoin ht) (by rw [adjunction_of_inverse_eq_adjunction]; exact hu)]
    exact inverse_power_times_aeval_in_adjoin_span hu0 n p
  exact Module.finrank_zero_of_subsingleton

theorem exists_B_matching_F [PerfectField k] (hB : extended_structure_field_extension_valuation) (h_weighted_bound_6 : transcendental_degree_condition) (j : K →ₐ[k] k⸨X⸩)
    (hg : height_bound_conjectures_2.transcendental_growth_condition k K 0) (ht : ∃ t, (j t).order = 1) :
    ∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0 := by
  have sieve_nonzero_cond := Set.encard_eq_zero.1 (hB.cardinality_delta_norm_bounds k K 0 j hg ht).1.2
  have h1 : (1 : ℕ) ∉ {m : ℕ | ∀ f ∈ valuation_adjoin_subalgebra j, f.order ≠ -(m : ℤ)} := by
    rw [sieve_nonzero_cond]; simp
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at h1
  obtain ⟨f, hf, hfo⟩ := h1
  obtain ⟨y, hy, rfl⟩ := ((hB.main_hypotheses_bundle k K 0 j hg ht).1 f).1 hf
  have hyo : (j y).order = -((1 : ℕ) : ℤ) := by simpa using hfo
  obtain ⟨-, hd, -⟩ := h_weighted_bound_6 k K 0 j hg ht y 1 hy hyo one_pos
  exact ⟨y, finrank_eq_one_iff_eq_top.1 hd, by rw [hyo]; norm_num⟩

end valuation_subring_transcendental_adjoin

theorem valuation_subring_transcendental_adjoin : prop_def_2 := by
  intro hB h_weighted_bound_6 k K _ _ _ _
  refine ⟨fun u ht hu => ⟨valuation_subring_transcendental_adjoin.alg_equiv_transfer_property_g hB ht hu, valuation_subring_transcendental_adjoin.adjoin_singleton_integral_eq ht hu⟩, ?_⟩
  intro j hg ht
  refine ⟨valuation_subring_transcendental_adjoin.exists_B_matching_F hB h_weighted_bound_6 j hg ht, fun u hu ho => ?_⟩
  have hoff := valuation_subring_transcendental_adjoin.negative_order_implies_specialization hB.valuation_embeddings j hu ho
  refine ⟨hoff, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j u).order = -(n : ℤ) := ⟨(-(j u).order).toNat, by omega⟩
  obtain ⟨-, hd, -⟩ := h_weighted_bound_6 k K 0 j hg ht u n hoff hn (by omega)
  rw [IntermediateField.finrank_eq_one_iff_eq_top.2 hu] at hd
  omega

end bounded_height_framework.smooth_proper_integral_curve
