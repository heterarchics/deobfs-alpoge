module
public import Proofs.galois_surjectivity_bound

@[expose] public section

namespace valuation_height_bounds_4

open NumberField Polynomial

namespace cyclotomic_irreducibility

section Cyclotomic

variable {F : Type} [Field F] [NumberField F]

theorem prime_ideal_not_square (p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr F) :
    ∃ P : Ideal (𝓞 F), P.IsPrime ∧ (p : 𝓞 F) ∈ P ∧ (p : 𝓞 F) ∉ P ^ 2 := by
  have prime_int_p : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime prime_int_p.ne_zero).mpr prime_int_p).isMaximal (by simpa using prime_int_p.ne_zero)
  obtain ⟨P, prime_annihilator_max, h_lies_over_2⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have hmem : (p : 𝓞 F) ∈ P := by
    have h1 : (p : ℤ) ∈ P.under ℤ := h_lies_over_2.over ▸ Ideal.mem_span_singleton_self _
    rw [Ideal.mem_under] at h1
    simpa using h1
  have hunr : Algebra.IsUnramifiedAt ℤ P :=
    (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) prime_int_p).mp hd P prime_annihilator_max.isPrime (by simpa using hmem)
  have he : (Ideal.span {(p : ℤ)}).ramificationIdx' P = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _
      (by simpa [Ideal.span_singleton_eq_bot] using prime_int_p.ne_zero)]
    exact P.ramificationIdx_eq_one ℤ
  refine ⟨P, prime_annihilator_max.isPrime, hmem, fun hsq => ?_⟩
  have height_invariance_under_field_embedding : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≤ P ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    simpa using hsq
  exact (Ideal.ramificationIdx'_ne_one_iff (height_invariance_under_field_embedding.trans (Ideal.pow_le_self two_ne_zero))).mpr height_invariance_under_field_embedding he

theorem cyclotomic_shift_irreducible (p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr F) :
    Irreducible ((cyclotomic p F).comp (X + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP, hmem, hsq⟩ := prime_ideal_not_square p hp hd
  have cyclotomic_comp_monic : ((cyclotomic p ℤ).comp (X + 1)).Monic :=
    (cyclotomic.monic p ℤ).comp (monic_X_add_C 1) (by simp)
  set f : (𝓞 F)[X] := ((cyclotomic p ℤ).comp (X + 1)).map (Int.castRingHom (𝓞 F)) with hf
  have hmonic : f.Monic := cyclotomic_comp_monic.map _
  have hE := cyclotomic_comp_X_add_one_isEisensteinAt p
  have total_coeff_degree : f.natDegree = ((cyclotomic p ℤ).comp (X + 1)).natDegree := cyclotomic_comp_monic.natDegree_map _
  have hirr : Irreducible f := by
    refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hmonic.isPrimitive
    · rw [hmonic.leadingCoeff]
      exact fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    · intro n hn
      rw [Polynomial.coe_lt_degree, total_coeff_degree] at hn
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hE.mem hn)
      rw [hf, coeff_map, hc, map_mul]
      simpa using P.mul_mem_right _ hmem
    · rw [← natDegree_pos_iff_degree_pos, total_coeff_degree, natDegree_comp, natDegree_cyclotomic,
        Nat.totient_prime hp]
      have := hp.two_le
      rw [show (X + 1 : ℤ[X]).natDegree = 1 by simp]
      omega
    · rw [hf, coeff_map, coeff_zero_eq_eval_zero, eval_comp]
      simpa [eval_one_cyclotomic_prime] using hsq
  have h_irreducible_6 := (hmonic.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hirr
  convert h_irreducible_6 using 1
  rw [hf, Polynomial.map_map, Polynomial.map_comp]
  simp [map_cyclotomic]

theorem cyclotomic_galois_extension (p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr F)
    {ζ : AlgebraicClosure F} (hζ : IsPrimitiveRoot ζ p) {t : ℕ} (ht : t.Coprime p) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ ^ t := by
  have hirr := cyclotomic_shift_irreducible (F := F) p hp hd
  have hmonic : ((cyclotomic p F).comp (X + 1)).Monic :=
    (cyclotomic.monic p F).comp (monic_X_add_C 1) (by simp)
  have bounded_integral_power_and_root : ∀ y : AlgebraicClosure F, IsPrimitiveRoot y p →
      minpoly F (y - 1) = (cyclotomic p F).comp (X + 1) := by
    intro y hy
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmonic).symm
    rw [aeval_comp]
    simp only [map_add, aeval_X, map_one, sub_add_cancel]
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hy.isRoot_cyclotomic hp.pos)
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (AlgebraicClosure F)).mp
    ((bounded_integral_power_and_root _ (hζ.pow_of_coprime t ht)).trans (bounded_integral_power_and_root ζ hζ).symm)
  refine ⟨σ, ?_⟩
  have h : σ (ζ - 1) = ζ ^ t - 1 := hσ
  rw [map_sub, map_one] at h
  exact sub_left_injective h

end Cyclotomic

end cyclotomic_irreducibility
end valuation_height_bounds_4
