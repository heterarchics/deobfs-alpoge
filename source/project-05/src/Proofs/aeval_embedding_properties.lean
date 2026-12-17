module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace aeval_embedding_properties

theorem algebraMap_comp_aeval_eq_aeval (f : lie_adjoint_and_bilinear_forms) :
    (algebraMap lie_adjoint_and_bilinear_forms E).comp (aeval (R := ℚ) f).toRingHom = (aeval (ι f)).toRingHom := by
  refine Polynomial.ringHom_ext (fun a => ?_) (by simp [ι])
  exact RingHom.congr_fun (Subsingleton.elim
    (((algebraMap lie_adjoint_and_bilinear_forms E).comp (aeval (R := ℚ) f).toRingHom).comp C)
    ((aeval (ι f)).toRingHom.comp C)) a

theorem aeval_commutes_with_aeval_embedding_properties (f : lie_adjoint_and_bilinear_forms) (q : ℚ[X]) : ι (aeval f q) = aeval (ι f) q :=
  RingHom.congr_fun (algebraMap_comp_aeval_eq_aeval f) q

theorem eval_vanishing_implies_pointwise_vanishing {f g R : lie_adjoint_and_bilinear_forms} (h : R.eval₂ (aeval f).toRingHom g = 0) (z : ℚ × ℚ) :
    R.evalEval (ev f z) (ev g z) = 0 := by
  have key := congrArg (evalEvalRingHom z.1 z.2) h
  rw [hom_eval₂, map_zero] at key
  have hc : (evalEvalRingHom z.1 z.2).comp (aeval f).toRingHom = evalRingHom (ev f z) := by
    ext a
    · simp
    · simp [ev]
  rw [hc, eval₂_evalRingHom] at key
  exact key

theorem field_element_is_quotient_of_aeval {f : lie_adjoint_and_bilinear_forms} {c : E} (hc : c ∈ ℚ⟮ι f⟯) :
    ∃ a b : ℚ[X], aeval (ι f) b ≠ 0 ∧ c = aeval (ι f) a / aeval (ι f) b := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hc
  by_cases hs : aeval (ι f) s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, rfl⟩

theorem algebraic_element_satisfies_monic_poly {f : lie_adjoint_and_bilinear_forms} {z : E} (hz : IsAlgebraic ℚ⟮ι f⟯ z) :
    ∃ p : ℚ[X], aeval (ι f) p ≠ 0 ∧ ∃ M : lie_adjoint_and_bilinear_forms, M.Monic ∧
      M.eval₂ (aeval (ι f)).toRingHom (aeval (ι f) p * z) = 0 := by
  classical
  set φ : ℚ[X] →+* E := (aeval (ι f)).toRingHom
  set Q := (minpoly ℚ⟮ι f⟯ z).map (algebraMap ℚ⟮ι f⟯ E) with q_zero_eq
  have hQ : Q.Monic := (minpoly.monic hz.isIntegral).map _
  have hQz : Q.eval₂ (RingHom.id E) z = 0 := by
    rw [q_zero_eq, eval₂_map, RingHom.id_comp]
    exact minpoly.aeval _ _
  have hmem (i : ℕ) : Q.coeff i ∈ ℚ⟮ι f⟯ := by
    rw [q_zero_eq, coeff_map]
    exact SetLike.coe_mem _
  choose a b hb hab using fun i => field_element_is_quotient_of_aeval (hmem i)
  set n := Q.natDegree
  set p := ∏ i ∈ Finset.range n, b i
  have hp : φ p ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hb i
  have ideal_restriction_norm_bound (i : ℕ) (hi : i < n) :
      Q.coeff i * φ p = φ (a i * ∏ j ∈ (Finset.range n).erase i, b j) := by
    change _ * φ (∏ i ∈ Finset.range n, b i) = _
    rw [hab i, ← Finset.mul_prod_erase (Finset.range n) b (Finset.mem_range.2 hi)]
    simp only [map_mul, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp [hb i]
  have hlifts : scaleRoots Q (φ p) ∈ lifts φ := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_scaleRoots]
    rcases lt_or_ge k n with hk | hk
    · obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      rw [hm, pow_succ', ← mul_assoc, ideal_restriction_norm_bound k hk, ← map_pow, ← map_mul]
      exact Set.mem_range_self _
    · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
      rcases hk.eq_or_lt with rfl | hk
      · rw [hQ.coeff_natDegree]
        exact ⟨1, map_one φ⟩
      · rw [coeff_eq_zero_of_natDegree_lt hk]
        exact ⟨0, map_zero φ⟩
  obtain ⟨M, m_q_transpose_inv, -, hM⟩ := lifts_and_natDegree_eq_and_monic hlifts ((monic_scaleRoots_iff _).2 hQ)
  refine ⟨p, hp, M, hM, ?_⟩
  rw [← eval_map, m_q_transpose_inv]
  exact scaleRoots_eval₂_eq_zero (RingHom.id E) hQz

theorem ghost_is_polynomial_aeval {f M : lie_adjoint_and_bilinear_forms} {w : E} (hM : M.Monic) (hw : M.eval₂ (aeval (ι f)).toRingHom w = 0) :
    ∃ g : lie_adjoint_and_bilinear_forms, ι g = w ∧ M.eval₂ (aeval f).toRingHom g = 0 := by
  have hφ := (algebraMap_comp_aeval_eq_aeval f).symm
  have hint : IsIntegral lie_adjoint_and_bilinear_forms w :=
    ⟨M.map (aeval (R := ℚ) f).toRingHom, hM.map _, by rw [eval₂_map, ← hφ]; exact hw⟩
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨g, hg, IsFractionRing.injective lie_adjoint_and_bilinear_forms E ?_⟩
  rw [hom_eval₂, ← hφ, map_zero, hg]
  exact hw

theorem monic_root_implies_polynomial_representation (h_poly_identity : infinite_nonvanishing_rational_set) {f g : lie_adjoint_and_bilinear_forms} (hf : Function.Surjective (ev f))
    (h : ∃ M : lie_adjoint_and_bilinear_forms, M.Monic ∧ M.eval₂ (aeval f).toRingHom g = 0) : ∃ q : ℚ[X], g = aeval f q := by
  classical
  have hex : ∃ d, ∃ M : lie_adjoint_and_bilinear_forms, M.Monic ∧ M.eval₂ (aeval f).toRingHom g = 0 ∧ M.natDegree = d :=
    let ⟨M, h1, h2⟩ := h
    ⟨_, M, h1, h2, rfl⟩
  obtain ⟨R, hR, r_nonneg, total_coeff_degree⟩ := Nat.find_spec hex
  have bounded_integral_power_and_root : ∃ q : ℚ[X], R.eval q = 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨s, hs⟩ := (h_poly_identity R hR hno).nonempty
    obtain ⟨z, rfl⟩ := hf s
    exact hs (ev g z) (eval_vanishing_implies_pointwise_vanishing r_nonneg z)
  obtain ⟨q, hq⟩ := bounded_integral_power_and_root
  have hfac : (X - C q) * (R /ₘ (X - C q)) = R := mul_divByMonic_eq_iff_isRoot.2 hq
  have hR' : (R /ₘ (X - C q)).Monic := (monic_X_sub_C q).of_mul_monic_left (by rw [hfac]; exact hR)
  have h_deriv_degree_le : (R /ₘ (X - C q)).natDegree < R.natDegree := by
    conv_rhs => rw [← hfac]
    rw [(monic_X_sub_C q).natDegree_mul hR', natDegree_X_sub_C]
    omega
  rw [← hfac, eval₂_mul] at r_nonneg
  rcases mul_eq_zero.1 r_nonneg with h1 | h1
  · refine ⟨q, sub_eq_zero.1 ?_⟩
    simpa using h1
  · exact absurd ⟨_, hR', h1, rfl⟩ (Nat.find_min hex (total_coeff_degree ▸ h_deriv_degree_le))

end aeval_embedding_properties

theorem main_result_23 : aeval_embedding_properties := by
  intro h_poly_identity f hf z hz
  obtain ⟨p, hp, M, hM, omega1_relation⟩ := aeval_embedding_properties.algebraic_element_satisfies_monic_poly hz
  obtain ⟨g, hg, hMg⟩ := aeval_embedding_properties.ghost_is_polynomial_aeval hM omega1_relation
  obtain ⟨q, rfl⟩ := aeval_embedding_properties.monic_root_implies_polynomial_representation h_poly_identity hf ⟨M, hM, hMg⟩
  rw [mem_adjoin_simple_iff]
  refine ⟨q, p, ?_⟩
  rw [eq_div_iff hp, mul_comm, ← hg]
  exact aeval_embedding_properties.aeval_commutes_with_aeval_embedding_properties f q

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
