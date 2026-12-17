import Mathlib.RepresentationTheory.Basic
import Proofs.galois_automorphism_descent
import Proofs.padic_root_of_unity

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K]

theorem nonempty_extension_etale_derivations_galois_spectrum (w : valuation_subring_data_reduced_basis_valuation K) : Nonempty (height_one_prime_structure w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, h_submodule_pow_le, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  let e : alg_closure_Q →+* PadicAlgCl p :=
    (IsAlgClosed.lift : alg_closure_Q →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 alg_closure_Q) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K)
      (𝓞 alg_closure_Q))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 alg_closure_Q), R.IsPrime → (p : 𝓞 alg_closure_Q) ∈ R → ∀ n : ℤ,
      (n : 𝓞 alg_closure_Q) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 reduction_coordinate_height_dichotomy n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using reduction_coordinate_height_dichotomy))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 alg_closure_Q) ∈ valuation_subring_data_reduced_basis_valuation.valuation_ideal_padic_norm_valuation_ideals e := by
    change ‖e ((p : 𝓞 alg_closure_Q) : alg_closure_Q)‖ < 1
    rw [show ((p : 𝓞 alg_closure_Q) : alg_closure_Q) = p from map_natCast
      (algebraMap (𝓞 alg_closure_Q) alg_closure_Q) p, map_natCast,
      padic_norm_bounds.padic_algcl_nat_norm_lt_one_iff_dvd]
  have double_poly_map : (p : 𝓞 alg_closure_Q) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at h_submodule_pow_le
  obtain ⟨g, hg⟩ := prime_ideals_same_under_galois_equivalence ℚ (valuation_subring_data_reduced_basis_valuation.valuation_ideal_padic_norm_valuation_ideals e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime double_poly_map])
  exact ⟨⟨p, e.comp (g : alg_closure_Q →+* alg_closure_Q), fun z => by
    rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem height_one_prime_structure.divisibility_iff_associated {w : valuation_subring_data_reduced_basis_valuation K} (E : height_one_prime_structure w) (n : ℤ) :
    mem_ideal_of_int w n ↔ (E.p : ℤ) ∣ n := by
  rw [mem_ideal_of_int, E.above, show (((n : 𝓞 K) : K) : alg_closure_Q) = n from map_intCast
    (algebraMap (𝓞 K) alg_closure_Q) n,
    map_intCast, valuation_subring_data_reduced_basis_valuation.padic_algcl_norm_eq_rat, Padic.norm_intCast_lt_one_iff]

theorem finite_set_product_bound_etale_derivations_galois_spectrum {n : ℕ} (hn : n ≠ 0) :
    ∃ S : Finset (valuation_subring_data_reduced_basis_valuation K), (∀ w, w ∈ S ↔ mem_ideal_of_int w n) ∧
    ∏ w ∈ S, residue_field_cardinality_etale_derivations_galois_spectrum w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : valuation_subring_data_reduced_basis_valuation K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, mem_ideal_of_int, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K]

theorem small_value_places_finite {c : alg_closure_Q} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : valuation_subring_data_reduced_basis_valuation K | ∃ E : height_one_prime_structure w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 alg_closure_Q, (x : alg_closure_Q) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := finite_set_product_bound_etale_derivations_galois_spectrum (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.divisibility_iff_associated, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff,
    ← valuation_subring_data_reduced_basis_valuation.padic_algcl_norm_eq_rat,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 alg_closure_Q) alg_closure_Q),
      ← eq_intCast (algebraMap ℤ (𝓞 alg_closure_Q)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE
    (valuation_subring_data_reduced_basis_valuation.norm_integer_embedding_le_one E.e d)

theorem nonfixed_places_finite (z : alg_closure_Q) :
    {w : valuation_subring_data_reduced_basis_valuation K | ∃ g, galois_orbit_condition w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ alg_closure_Q).2
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : alg_closure_Q | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite alg_closure_Q).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    small_value_places_finite (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : alg_closure_Q →+* alg_closure_Q).toIntAlgHom,
    ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (valuation_subring_data_reduced_basis_valuation.norm_integral_element_le_one (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : alg_closure_Q →+* alg_closure_Q).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem nonmember_places_finite {N : Subgroup (field_fixing_subgroup K)} (ho : finitely_determined_subgroup N) :
    {w : valuation_subring_data_reduced_basis_valuation K | ∃ g, galois_orbit_condition w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => nonfixed_places_finite (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M']
  [Group Γ] {ρ : Representation R (field_fixing_subgroup K) M} {ρ' : Representation R (field_fixing_subgroup K) M'}
  {e : M →+ M' →+ Additive alg_closure_Qˣ} {i : Γ →* field_fixing_subgroup K}
variable [NumberField K] [Finite M] {w : valuation_subring_data_reduced_basis_valuation K} {E : height_one_prime_structure w}

theorem nonmember_places_finite_variant {N : Subgroup (field_fixing_subgroup K)} (ho : finitely_determined_subgroup N) :
    {w : valuation_subring_data_reduced_basis_valuation K | ∃ g, galois_orbit_condition w g ∧ g ∉ N}.Finite :=
  nonmember_places_finite ho

end

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure}
variable [NumberField K] {w : valuation_subring_data_reduced_basis_valuation K}

theorem automorphism_power_action (E : height_one_prime_structure w) {N q : ℕ} (hw : ¬ mem_ideal_of_int w N)
    {g : RingAut alg_closure_Q} (hg : near_identity_mod_p E.e q g)
    {z : alg_closure_Q} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.divisibility_iff_associated, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (valuation_subring_data_reduced_basis_valuation.root_of_unity_norm_one_padic_norm_valuation_ideals hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (valuation_subring_data_reduced_basis_valuation.distinct_roots_of_unity_separated_padic_norm_valuation_ideals hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] {w : valuation_subring_data_reduced_basis_valuation K}

theorem automorphism_fixes_roots (E : height_one_prime_structure w) {N : ℕ} (hw : ¬ mem_ideal_of_int w N)
    {g : field_fixing_subgroup K} (hg : E.g_fixes_elliptic_point g) {z : alg_closure_Q}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using automorphism_power_action E hw hg hz

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField IsDedekindDomain WithZero
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] {w : valuation_subring_data_reduced_basis_valuation K}

theorem extension_composition_recovers_place (E : height_one_prime_structure w) :
    valuation_subring_data_reduced_basis_valuation.height_one_spectrum_ideal_padic_norm_valuation_ideals (E.e.comp (algebraMap K alg_closure_Q)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem valuation_norm_equivalence_etale_derivations_galois_spectrum (E : height_one_prime_structure w) {a : K} :
    w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := valuation_subring_data_reduced_basis_valuation.valuation_le_one_iff_norm_le_one_padic_norm_valuation_ideals (E.e.comp (algebraMap K alg_closure_Q)) (z := a)
  rwa [extension_composition_recovers_place] at this

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end
