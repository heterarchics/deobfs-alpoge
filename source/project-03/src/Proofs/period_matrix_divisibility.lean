import Proofs.norm_lt_one_prime_ideal
import Proofs.galois_ring_integers
import Proofs.additive_spec_hom

set_option linter.unusedSectionVars false
namespace kz_exponential_property

open NumberField galois_stabilizer_arithmetic
variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K]

theorem nonempty_kz_exponential_property (w : rule_entry K) : Nonempty (padic_data w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, h_submodule_pow_le, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic), R.IsPrime → (p : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ R → ∀ n : ℤ,
      (n : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 reduction_coordinate_height_dichotomy n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using reduction_coordinate_height_dichotomy))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ norm_lt_one_prime_ideal.sigma_tendsto_at_top e := by
    change ‖e ((p : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) : algebraic_closure_Q_galois_stabilizer_arithmetic)‖ < 1
    rw [show ((p : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) : algebraic_closure_Q_galois_stabilizer_arithmetic) = p from map_natCast (algebraMap (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) algebraic_closure_Q_galois_stabilizer_arithmetic) p, map_natCast,
      padic_norm_roots_of_unity.norm_nat_lt_one_iff_dvd]
  have double_poly_map : (p : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at h_submodule_pow_le
  obtain ⟨g, hg⟩ := galois_ring_of_integers.exists_equiv_of_measurable ℚ (norm_lt_one_prime_ideal.sigma_tendsto_at_top e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime double_poly_map])
  exact ⟨⟨p, e.comp (g : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic), fun z => by rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem padic_data.divisibility_iff_dvd {w : rule_entry K} (E : padic_data w) (n : ℤ) : derivation_structure_standard_etale_charts w n ↔ (E.p : ℤ) ∣ n := by
  rw [derivation_structure_standard_etale_charts, E.above, show (((n : 𝓞 K) : K) : algebraic_closure_Q_galois_stabilizer_arithmetic) = n from map_intCast (algebraMap (𝓞 K) algebraic_closure_Q_galois_stabilizer_arithmetic) n,
    map_intCast, padic_norm_roots_of_unity.norm_int_cast_eq_padic, Padic.norm_intCast_lt_one_iff]

theorem exists_place_over_prime {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset (rule_entry K), (∀ w, w ∈ S ↔ derivation_structure_standard_etale_charts w n) ∧
    ∏ w ∈ S, index_shift_fn w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : rule_entry K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, derivation_structure_standard_etale_charts, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end kz_exponential_property
