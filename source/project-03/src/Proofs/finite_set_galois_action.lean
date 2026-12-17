import Proofs.period_matrix_divisibility

namespace kz_exponential_property.product_ideal_membership_ideal_membership_bounds

open NumberField galois_stabilizer_arithmetic
variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K]

theorem finite_set_small_norm_embeddings {c : algebraic_closure_Q_galois_stabilizer_arithmetic} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : rule_entry K | ∃ E : padic_data w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic, (x : algebraic_closure_Q_galois_stabilizer_arithmetic) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := exists_place_over_prime (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.divisibility_iff_dvd, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff, ← padic_norm_roots_of_unity.norm_int_cast_eq_padic,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) algebraic_closure_Q_galois_stabilizer_arithmetic), ← eq_intCast (algebraMap ℤ (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE (padic_norm_roots_of_unity.norm_embedding_le_one E.e d)

theorem finite_set_nontrivial_galois_action (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : {w : rule_entry K | ∃ g, galois_ramification_condition w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : algebraic_closure_Q_galois_stabilizer_arithmetic | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite algebraic_closure_Q_galois_stabilizer_arithmetic).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    finite_set_small_norm_embeddings (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).toIntAlgHom, ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (padic_norm_roots_of_unity.norm_of_integral_le_one (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem finite_set_outside_subgroup {N : Subgroup (stabilizer_of_intermediate_field K)} (ho : finitely_generated_stabilizer N) :
    {w : rule_entry K | ∃ g, galois_ramification_condition w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => finite_set_nontrivial_galois_action (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end kz_exponential_property.product_ideal_membership_ideal_membership_bounds
