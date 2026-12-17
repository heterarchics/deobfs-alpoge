import Proofs.galois_discriminant_main
import Proofs.padic_valuation_integrality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.B
open NumberField Module E.ultrametric_frobenius_embedding Polynomial
open E (vector_field_and_frame_conditions)
variable {l : ℕ} [hl : Fact l.Prime]
theorem lift_zmod_equidistribution_approximation {R : Type} [CommRing R] (Q : Ideal R) [Q.IsPrime] (h : (l : R) ∈ Q) {a : R} (e : a - a ^ l ∈ Q) : ∃ r : ℤ, a - r ∈ Q := by
  simp only [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_pow, map_natCast, map_intCast, sub_eq_zero] at *
  have := (CharP.charP_iff_prime_eq_zero hl.out).2 h
  exact ((mem_bot_iff_intCast l _).1 ((Subfield.mem_bot_iff_pow_eq_self _ l).2 e.symm)).imp fun _ => Eq.symm
theorem normed_field_ideal_divisibility {Ω K : Type} [NormedField Ω] [IsUltrametricDist Ω] [Field K] (f : K →+* Ω) {Q : Ideal (𝓞 K)}
    (h : ∀ a : 𝓞 K, ‖f a‖ < 1 ↔ a ∈ Q) {z : K} {a s : 𝓞 K} (n : s ∉ Q) :
    (z * s = a → (‖f z‖ < 1 ↔ a ∈ Q)) ∧ (z * a = s → ¬ ‖f z‖ < 1) := by
  have i : ∀ a : 𝓞 K, ‖f a‖ ≤ 1 := fun a => le_of_gen_le (map_isIntegral_int f a.isIntegral_coe)
  have o : ‖f s‖ = 1 := (i s).antisymm (not_lt.1 (mt (h s).1 n))
  exact ⟨fun e => by rw [← h, ← e, map_mul, norm_mul, o, mul_one], fun e c => by
    rw [← e, map_mul, norm_mul] at o; exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) c (i a)).ne o⟩
theorem pair_shift {K : Type} [Field K] [NumberField K] (ν : AbsoluteValue K ℝ) (le_add_dup : IsNonarchimedean ν) (h : ν l < 1) :
    ∃ ι : K →+* PadicAlgCl l, ∀ z, ‖ι z‖ < 1 ↔ ν z < 1 := by
  let := ν.toNormedField
  have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm le_add_dup
  have i : ∀ a, ‖algebraMap (𝓞 K) K a‖ ≤ 1 := fun a => le_of_gen_le a.isIntegral_coe
  have m : (l : 𝓞 K) ∈ lower_tail_sup _ i := show ν _ < 1 by rwa [map_natCast]
  have o : lower_tail_sup _ i ≠ ⊥ := fun e => Nat.cast_ne_zero.2 hl.out.ne_zero (e.le m)
  obtain ⟨ι, e⟩ := bundle_T_nonzero_surjective (Ω := PadicAlgCl l) hl.out (by simpa using (padic_integer_norm_divisibility l l).2 dvd_rfl) ((unit_ball_ideal_is_prime _ i).isMaximal o) m
  refine ⟨ι, fun z => ?_⟩
  obtain ⟨a, s, c⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq ⟨_, unit_ball_ideal_is_prime _ i, o⟩ z
  have p := normed_field_ideal_divisibility ι.toRingHom e (z := z) (a := a) s.2
  have q := normed_field_ideal_divisibility (.id K) (fun _ => Iff.rfl) (z := z) (a := a) s.2
  exact c.elim (fun c => (p.1 c).trans (q.1 c).symm) fun c => iff_of_false (p.2 c) (q.2 c)
theorem galois_conjugate_roots_of_unity {m : ℕ} (o : 0 < m) {x y : PadicAlgCl l} (a : x ^ m = l) (b : y ^ m = l) : ∃ g : Gal(PadicAlgCl l/ℚ_[l]), g x = y := by
  have monomial_to_poly := monic_X_pow_sub_C (l : ℤ_[l]) o.ne'
  have p := (Ideal.span_singleton_prime PadicInt.prime_p.ne_zero).2 (PadicInt.prime_p (p := l))
  have i := (monomial_to_poly.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[l])).1 ((monomial_to_poly.isEisensteinAt_of_mem_of_notMem p.ne_top (fun {n} h => by
    rw [natDegree_X_pow_sub_C] at h
    rw [coeff_sub, coeff_X_pow, ite_eq_right h.ne, zero_sub, coeff_C]
    split_ifs <;> simp [Ideal.mem_span_singleton_self]) (by
    rw [coeff_sub, coeff_X_pow, ite_eq_right o.ne, zero_sub, coeff_C_zero, neg_mem_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two]
    exact fun d => PadicInt.prime_p.not_unit (PadicInt.prime_p.squarefree _ d))).irreducible p monomial_to_poly.isPrimitive (by rwa [natDegree_X_pow_sub_C]))
  have t : ∀ x : PadicAlgCl l, x ^ m = l → _ = minpoly ℚ_[l] x := fun x a => minpoly.eq_of_irreducible_of_monic i (by simp [a]) (monomial_to_poly.map _)
  exact IsConjRoot.exists_algEquiv ((t y b).symm.trans (t x a))
theorem directional_derivative_via_chart_jacobian_chart_auxiliary : local_root_existence_valuation_integrality_spectral := fun l hl w F _ => by
  obtain ⟨F', _, f1, f2⟩ : ∃ (F' : vector_field_and_frame_conditions) (_ : FiniteDimensional ℚ F'), F ≤ F' ∧ ∀ z ∈ F, w.σ z ∈ F' :=
    have := (F.equivMap w.σ.toRingHom.toRatAlgHom).toLinearEquiv.finiteDimensional
    ⟨F ⊔ F.map w.σ.toRingHom.toRatAlgHom, inferInstance, le_sup_left, fun z m => le_sup_right (a := F) ⟨z, m, rfl⟩⟩
  have : NumberField F' := ⟨⟩
  have := number_field_is_countable_valuation_integrality_spectral_3 F'
  obtain ⟨ι, e⟩ := pair_shift (l := l) (w.ν.comp (algebraMap F' ℂ).injective) (fun a b => w.le_add_dup a.1 b.1) (show w.ν (algebraMap F' ℂ l) < 1 by
    rw [map_natCast, w.hp.2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.out.one_lt))
  obtain ⟨j, h⟩ := alg_closed_field_extension (K := ℂ) (Cardinal.aleph0_lt_continuum.trans_eq Cardinal.mk_complex.symm)
    ((complex_padic_algcl_ring_equiv l).elim fun j => Cardinal.mk_congr j.toEquiv) ι
  replace e : ∀ z ∈ F', ‖j z‖ < 1 ↔ w.ν z < 1 := fun z m => by rw [show j z = _ from h ⟨z, m⟩]; exact e _
  refine ⟨weight_decomposition_proximity.contraction_like_map.filter_add_step j, (weight_decomposition_proximity.contraction_like_map.filter_add_step j).matrix_conjugate w.σ F inferInstance fun z m => (e _ (f2 z m)).trans (by rw [(w.fr z).1]; exact (e z (f1 m)).symm),
    fun s d => ⟨fun z m => (weight_decomposition_proximity.contraction_like_map.filter_add_step j).fix z fun τ c => j.injective (AlgHom.congr_fun (ring_hom_unique_if_close
      (ι := ((τ.trans j).toRingHom.comp (algebraMap F ℂ)).toRatAlgHom) (ι' := (j.toRingHom.comp (algebraMap F ℂ)).toRatAlgHom)
      (fun a => ?_) (mt (padic_integer_norm_divisibility l _).1 d)) ⟨z, m⟩), fun m u ζ _ o a b => ?_⟩⟩
  · let f := j.toRingHom.comp (algebraMap (𝓞 F) ℂ)
    have i : ∀ a, ‖f a‖ ≤ 1 := fun a => le_of_gen_le (map_isIntegral_int f (Algebra.IsIntegral.isIntegral a))
    have := unit_ball_ideal_is_prime f i
    obtain ⟨r, t : ‖j _‖ < 1⟩ := lift_zmod_equidistribution_approximation (l := l) (lower_tail_sup f i) (show ‖f _‖ < 1 by simpa using (padic_integer_norm_divisibility l l).2 dvd_rfl) (a := a)
      ((e _ (f1 (a - a ^ l).1.2)).2 (by
        have := (w.fr a.1.1).2 (weight_decomposition_proximity.contraction_like_map.valuation_extension_formula_galois_valuation_ramification ⟨w.ν, w.le_add_dup⟩ (map_isIntegral_int (algebraMap F ℂ) a.isIntegral_coe))
        rwa [show w.σ a.1.1 = a.1.1 from (mem_fixingSubgroup_iff fixed_weight_structure).1 s _ a.1.2] at this))
    have t' : ‖j (τ _)‖ < 1 := ((weight_decomposition_proximity.contraction_like_map.filter_add_step j).iso τ c _).trans_lt t
    simp only [map_sub, map_intCast] at t t'
    exact three_way_shifted_sum t' t
  · obtain ⟨g, f⟩ := galois_conjugate_roots_of_unity (x := j u) (y := j (ζ * u)) o (by rw [← map_pow, a, map_natCast])
      (by rw [← map_pow, mul_pow, a, b, one_mul, map_natCast])
    exact ⟨j.trans (g.toRingEquiv.trans j.symm), fun a => congrArg j.symm ((congrArg g (j.apply_symm_apply _)).trans (g.commutes a)),
      j.symm_apply_eq.2 f⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral.B
