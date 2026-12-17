module
public import Proofs.height_bound_definitions
public import Proofs.rational_place_multiplicity
public import Proofs.finite_place_padic_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

private lemma rational_finite_place_prime_characterization (v : FinitePlace ℚ) :
    ∃ p : ℕ, p.Prime ∧ ∀ k : ℤ, v (k : ℚ) = 1 ↔ ¬ (p : ℤ) ∣ k := by
  obtain ⟨e, he⟩ := bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection.main_result_finite_places_bijection
  refine ⟨e v, (e v).2, fun k => ?_⟩
  have := Fact.mk (e v).2
  rw [(he v).2]
  simp only [bounded_height_framework.V.adelic_transcendence_setup.weighted_norm_adelic_transcendence_setup, Option.elim_some]
  rw [← Rat.cast_one (α := ℝ), Rat.cast_inj, padicNorm.int_eq_one_iff]

private lemma coprime_tuple_unit_valuation {n : ℕ} (v : FinitePlace ℚ) (a : Fin (n + 1) → ℤ)
    (hg : Finset.univ.gcd a = 1) : finite_place_sup_norm v (fun i => (a i : ℚ)) = 1 := by
  obtain ⟨p, hp, boolean_component_weight⟩ := rational_finite_place_prime_characterization v
  obtain ⟨i₀, hi₀⟩ : ∃ i, v (a i : ℚ) = 1 := by
    by_contra h
    simp only [not_exists] at h
    have hdvd : (p : ℤ) ∣ Finset.univ.gcd a :=
      Finset.dvd_gcd fun i _ => not_not.1 fun hn => h i ((boolean_component_weight _).2 hn)
    rw [hg] at hdvd
    have h1 : p ∣ 1 := by exact_mod_cast hdvd
    exact hp.not_dvd_one h1
  apply le_antisymm
  · exact ciSup_le fun i => finite_place_of_rat_bounded_by_one v (a i)
  · have h := le_ciSup (Set.finite_range fun i => v (a i : ℚ)).bddAbove i₀
    rw [hi₀] at h
    exact h

private lemma finite_place_product_formula_height_and_lattice_definitions_2 (m : ℕ) (hm0 : m ≠ 0) :
    ∃ T : Finset (FinitePlace ℚ), product_abs_norms_finite_places T = (radical_height_and_lattice_definitions m : ℝ) ∧
      ∀ v : FinitePlace ℚ, v ∉ T → ∀ k : ℤ,
        (∀ p : ℕ, p.Prime → p ∣ k.natAbs → p ∣ m) → v (k : ℚ) = 1 := by
  obtain ⟨e, he⟩ := bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection.main_result_finite_places_bijection
  let f : {p // p ∈ m.primeFactors} ↪ FinitePlace ℚ :=
    ⟨fun p => e.symm ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩,
      fun p q h => Subtype.ext (congrArg (fun r : Nat.Primes => (r : ℕ)) (e.symm.injective h))⟩
  refine ⟨m.primeFactors.attach.map f, ?_, ?_⟩
  · unfold product_abs_norms_finite_places radical_height_and_lattice_definitions
    rw [Finset.prod_map, Nat.cast_prod, ← Finset.prod_attach m.primeFactors]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [(he _).1]
    exact congrArg (fun r : Nat.Primes => ((r : ℕ) : ℝ)) (e.apply_symm_apply _)
  · intro v boolean_component_weight k log_height_division_bound
    have hp : (e v : ℕ).Prime := (e v).2
    have := Fact.mk hp
    rw [(he v).2]
    simp only [bounded_height_framework.V.adelic_transcendence_setup.weighted_norm_adelic_transcendence_setup, Option.elim_some]
    have hnd : ¬ ((e v : ℕ) : ℤ) ∣ k := by
      intro h
      apply boolean_component_weight
      have hn : (e v : ℕ) ∣ m := log_height_division_bound _ hp (Int.natCast_dvd.1 h)
      exact Finset.mem_map.2 ⟨⟨e v, Nat.mem_primeFactors.2 ⟨hp, hn, hm0⟩⟩,
        Finset.mem_attach _ _, e.symm_apply_eq.2 rfl⟩
    rw [(padicNorm.int_eq_one_iff k).2 hnd]
    simp

private lemma log_abs_norm_nonneg_height_and_lattice_definitions (v : FinitePlace ℚ) :
    0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)

theorem integer_coprime_height_bound_instance : integer_coprime_height_bound := by
  intro n a hg ha0
  have hm0 : (∏ j, (a j).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Int.natAbs_ne_zero.2 (ha0 j)
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · have hw : ∀ w : InfinitePlace ℚ, infinite_place_sup_norm_height_and_lattice_definitions w (fun i => (a i : ℚ)) ^ w.mult = sup_norm_integer_vector a := fun w => by
      rw [infinite_place_of_rat_multiplicity_one, pow_one, infinite_place_product_formula_equals_abs]
    unfold degree_weight_finsupp height_product_height_and_lattice_definitions
    rw [finprod_congr fun v => coprime_tuple_unit_valuation v a hg, finprod_one, mul_one,
      Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
      card_infinite_places_of_rat_eq_one, pow_one, Module.finrank_self, Nat.cast_one, div_one]
  · obtain ⟨T, hT, hout⟩ := finite_place_product_formula_height_and_lattice_definitions_2 _ hm0
    have house_one_le_one_house_function_and_theta_polynomials : ∀ v : FinitePlace ℚ, v ∉ T → ∀ j, v (a j : ℚ) = 1 := fun v boolean_component_weight j =>
      hout v boolean_component_weight (a j) fun p _ h =>
        h.trans (Finset.dvd_prod_of_mem (fun j => (a j).natAbs) (Finset.mem_univ j))
    have hsupp : Function.support (fun v : FinitePlace ℚ =>
        if ∃ i j, v (a i : ℚ) ≠ v (a j : ℚ) then
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ⊆ ↑T := by
      intro v boolean_component_weight
      by_contra h_intro_68
      apply boolean_component_weight
      refine ite_eq_right_iff.2 fun h => absurd h ?_
      simp only [not_exists, not_not]
      intro i j
      rw [house_one_le_one_house_function_and_theta_polynomials v h_intro_68 i, house_one_le_one_house_function_and_theta_polynomials v h_intro_68 j]
    unfold normalized_place_height
    rw [Module.finrank_self, Nat.cast_one, div_one, finsum_eq_sum_of_support_subset _ hsupp]
    calc _ ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ => by
            split_ifs
            exacts [le_rfl, log_abs_norm_nonneg_height_and_lattice_definitions v]
      _ = Real.log (product_abs_norms_finite_places T) := by
          unfold product_abs_norms_finite_places
          rw [Real.log_prod]
          intro v _
          exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne'
      _ = Real.log (radical_height_and_lattice_definitions (∏ j, (a j).natAbs)) := by rw [hT]
  · have h : 0 < radical_height_and_lattice_definitions (∏ j, (a j).natAbs) :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast h
  · exact le_ciSup (Finite.bddAbove_range fun i => |(a i : ℝ)|) i

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
