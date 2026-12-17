import Mathlib
import Proofs.place_valuation_weight
import Proofs.discriminant_embedding_prime
import Proofs.discriminant_local_ring_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework
open NumberField Module

namespace P

theorem final_result_finite_place_valuation_bounds_2 : height_comparison_framework.compatible_valuation_family_structure.ts_bounded_diophantine := fun K _ _ => ts_bounded_diophantine K

theorem finite_place_nat_le_one_finite_place_valuation_bounds_2 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℕ) :
    w (n : L) ≤ 1 := by
  simpa using height_comparison_framework.P.le_one_of_ring_of_integers w (n : 𝓞 L)

theorem finite_place_int_le_one_finite_place_valuation_bounds_2 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℤ) :
    w (n : L) ≤ 1 := by
  simpa using height_comparison_framework.P.le_one_of_ring_of_integers w (n : 𝓞 L)

theorem finite_place_unique_prime_below_one {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hwp : w (p : L) < 1) (hwq : w (q : L) < 1) : p = q := by
  by_contra kernel_nonzero
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr kernel_nonzero
  have h1 : ((Nat.gcd p q : ℕ) : ℤ) = p * Nat.gcdA p q + q * Nat.gcdB p q := Nat.gcd_eq_gcd_ab p q
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at h1
  have h2 : (1 : L) = (p : L) * (Nat.gcdA p q : L) + (q : L) * (Nat.gcdB p q : L) := by
    have h3 := congrArg (fun z : ℤ => (z : L)) h1
    push_cast at h3
    exact h3
  have h4 : w (1 : L) ≤ max (w ((p : L) * (Nat.gcdA p q : L))) (w ((q : L) * (Nat.gcdB p q : L))) := by
    rw [h2]; exact FinitePlace.add_le w _ _
  rw [map_one, map_mul, map_mul] at h4
  have ha := finite_place_int_le_one_finite_place_valuation_bounds_2 w (Nat.gcdA p q)
  have hb := finite_place_int_le_one_finite_place_valuation_bounds_2 w (Nat.gcdB p q)
  have ha' := mul_le_of_le_one_right (apply_nonneg w (p : L)) ha
  have hb' := mul_le_of_le_one_right (apply_nonneg w (q : L)) hb
  rcases le_max_iff.mp h4 with h | h <;> linarith

theorem finite_places_below_one_finite_set {L : Type} [Field L] [NumberField L] (p : ℕ) :
    ∃ T : Finset (FinitePlace L), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : L) < 1 := by
  classical
  by_cases hp : p = 0
  · exact ⟨∅, fun w => by simp [hp]⟩
  · have hp' : (p : L) ≠ 0 := by exact_mod_cast hp
    have hfin : (Function.mulSupport fun w : FinitePlace L => w (p : L)).Finite :=
      FinitePlace.hasFiniteMulSupport hp'
    refine ⟨hfin.toFinset, fun w => ?_⟩
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    exact ⟨fun h => ⟨hp, lt_of_le_of_ne (finite_place_nat_le_one_finite_place_valuation_bounds_2 w p) h⟩, fun h => h.2.ne⟩

theorem sum_log_norm_prime_equals_degree {L : Type} [Field L] [NumberField L] (p : ℕ) (hp : p.Prime)
    (T : Finset (FinitePlace L)) (hT : ∀ w, w ∈ T ↔ w (p : L) < 1) :
    ∑ w ∈ T, -Real.log (w (p : L)) = (finrank ℚ L : ℝ) * Real.log p := by
  have hp0 : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have H_product_rule := FinitePlace.prod_eq_inv_abs_norm hp0
  have hsub : Function.mulSupport (fun w : FinitePlace L => w (p : L)) ⊆ (T : Set (FinitePlace L)) := by
    intro w hw
    rw [Function.mem_mulSupport] at hw
    rw [Finset.mem_coe, hT]
    exact lt_of_le_of_ne (finite_place_nat_le_one_finite_place_valuation_bounds_2 w p) hw
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at H_product_rule
  have hnorm : Algebra.norm ℚ (p : L) = (p : ℚ) ^ finrank ℚ L := by
    have h1 : (p : L) = algebraMap ℚ L (p : ℚ) := by simp
    rw [h1, Algebra.norm_algebraMap]
  rw [hnorm] at H_product_rule
  have hpos : ∀ w : FinitePlace L, 0 < w (p : L) := fun w => by
    rcases (apply_nonneg w (p : L)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ∏ w ∈ T, w (p : L) = 0 := by
        by_cases hw : w ∈ T
        · exact Finset.prod_eq_zero hw h.symm
        · exfalso
          rw [hT] at hw
          rw [← h] at hw
          exact hw (by norm_num)
      rw [h0] at H_product_rule
      have kernel_nonzero : ((p : ℚ) ^ finrank ℚ L : ℚ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have : (|(((p : ℚ) ^ finrank ℚ L : ℚ) : ℝ)|)⁻¹ ≠ 0 := by
        refine inv_ne_zero ?_
        rw [abs_ne_zero]; exact_mod_cast kernel_nonzero
      exact this (by exact_mod_cast H_product_rule.symm)
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), H_product_rule]
  push_cast
  rw [Real.log_inv, neg_neg, abs_pow, Real.log_pow, Nat.abs_cast]

theorem sum_log_primes_bounded_finite_place_valuation_bounds_2 (p₀ : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ p₀) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤ 2 * p₀ := by
  classical
  have hsub : S ⊆ (Finset.range (p₀ + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hS p hp).2, (hS p hp).1⟩
  have h1 : ∑ p ∈ S, Real.log (p : ℝ) ≤ ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  have h2 : ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log ((primorial p₀ : ℕ) : ℝ) := by
    rw [primorial, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  have h3 : Real.log ((primorial p₀ : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ p₀) := by
    apply Real.log_le_log
    · exact_mod_cast primorial_pos p₀
    · exact_mod_cast primorial_le_four_pow p₀
  have h4 : Real.log ((4 : ℝ) ^ p₀) ≤ 2 * p₀ := by
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    have hp0 : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg p₀
    push_cast
    nlinarith
  linarith

theorem discriminant_bound_from_embedding_hypotheses (h5 : height_comparison_framework.compatible_valuation_family_structure.almost_finite_zeros) (h7 : height_comparison_framework.compatible_valuation_family_structure.ts_bounded_diophantine) : height_comparison_framework.compatible_valuation_family_structure.discriminant_log_bound_with_theta := by
  intro K _ _ p₀ θ hθ volume_real_thin_eq
  classical
  have hY : ∀ q : (K →+* algebraic_closure_Q_ideal_saturation_main_theorems) × (K →+* algebraic_closure_Q_ideal_saturation_main_theorems), ∃ Y : Finset algebraic_closure_Q_ideal_saturation_main_theorems, q.1 ≠ q.2 →
      ¬ (∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* algebraic_closure_Q_ideal_saturation_main_theorems) (s s' : K →+* L),
        j.comp s = q.1 ∧ j.comp s' = q.2 ∧ (∀ y ∈ Y, y ∈ j.range) ∧
          ∃ Λ : approximation_data_height_comparison_framework s s' p₀, θ * finrank ℚ L ≤ Λ.wt) := by
    intro q
    by_cases hq : q.1 ≠ q.2
    · obtain ⟨Y, hY⟩ := not_forall.mp (volume_real_thin_eq q.1 q.2 hq)
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨∅, fun h => absurd h hq⟩
  choose bool_independent_t finite_set_x using hY
  let b := Module.finBasis ℚ K
  let T : Finset algebraic_closure_Q_ideal_saturation_main_theorems := Finset.univ.biUnion bool_independent_t ∪
    Finset.univ.biUnion (fun σ : K →+* algebraic_closure_Q_ideal_saturation_main_theorems => Finset.univ.image fun i => σ (b i))
  let F : IntermediateField ℚ algebraic_closure_Q_ideal_saturation_main_theorems := IntermediateField.adjoin ℚ (T : Set algebraic_closure_Q_ideal_saturation_main_theorems)
  haveI : Algebra.IsAlgebraic ℚ algebraic_closure_Q_ideal_saturation_main_theorems := by
    convert (AlgebraicClosure.isAlgebraic ℚ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ))
    all_goals rfl
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral)
  haveI : NumberField F := ⟨⟩
  have h_algebra_map_in_e : ∀ y ∈ T, y ∈ F := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have sigma_2 : ∀ (σ : K →+* algebraic_closure_Q_ideal_saturation_main_theorems) (x : K), σ x ∈ F := by
    intro σ x
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine F.smul_mem (h_algebra_map_in_e _ ?_)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  let j : F →+* algebraic_closure_Q_ideal_saturation_main_theorems := algebraMap F algebraic_closure_Q_ideal_saturation_main_theorems
  let extend_scalars_submodule_theta_series_lie_algebra : (K →+* algebraic_closure_Q_ideal_saturation_main_theorems) → (K →+* F) := fun σ => σ.codRestrict F (sigma_2 σ)
  have hj : ∀ σ, j.comp (extend_scalars_submodule_theta_series_lie_algebra σ) = σ := fun σ => RingHom.ext fun x => rfl
  have h_ring_hom_inj : ∀ s s' : K →+* F, j.comp s = j.comp s' → s = s' := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : ∀ σ : K →+* algebraic_closure_Q_ideal_saturation_main_theorems, ∃ s : K →+* F, j.comp s = σ := fun σ => ⟨extend_scalars_submodule_theta_series_lie_algebra σ, hj σ⟩
  have hwt : ∀ q : (K →+* algebraic_closure_Q_ideal_saturation_main_theorems) × (K →+* algebraic_closure_Q_ideal_saturation_main_theorems), q.1 ≠ q.2 → ∀ s s' : K →+* F, j.comp s = q.1 →
      j.comp s' = q.2 → ∀ Λ : approximation_data_height_comparison_framework s s' p₀, Λ.wt < θ * finrank ℚ F := by
    intro q hq s s' h1 h2 Λ
    by_contra independent_on_Z
    push Not at independent_on_Z
    exact finite_set_x q hq ⟨F, inferInstance, inferInstance, j, s, s', h1, h2, fun y hy =>
      RingHom.mem_range.mpr ⟨⟨y, h_algebra_map_in_e y (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_univ _, hy⟩))⟩, rfl⟩, Λ, independent_on_Z⟩
  set d := finrank ℚ K with hd
  let large_prime_factors : Finset ℕ := (discr K).natAbs.primeFactors.filter (fun p => p₀ < p)
  have hPprime : ∀ p ∈ large_prime_factors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have div_discr : ∀ p ∈ large_prime_factors, (p : ℤ) ∣ discr K := fun p hp =>
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  have p_lt_p : ∀ p ∈ large_prime_factors, p₀ < p := fun p hp => (Finset.mem_filter.mp hp).2
  have hWp : ∀ p : ℕ, ∃ T : Finset (FinitePlace F), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : F) < 1 :=
    fun p => finite_places_below_one_finite_set p
  choose dirichlet_finite_generation_span_products hWp using hWp
  let W : Finset (FinitePlace F) := large_prime_factors.biUnion dirichlet_finite_generation_span_products
  have prod_pow_in_set : ∀ w ∈ W, ∃ p ∈ large_prime_factors, w (p : F) < 1 := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.mp hw
    exact ⟨p, hp, ((hWp p w).mp hwp).2⟩
  let pf : FinitePlace F → ℕ := fun w =>
    if h : ∃ p ∈ large_prime_factors, w (p : F) < 1 then h.choose else 0
  have hpf : ∀ w, ∀ p ∈ large_prime_factors, w (p : F) < 1 → pf w = p := by
    intro w p hp hw
    have h : ∃ p ∈ large_prime_factors, w (p : F) < 1 := ⟨p, hp, hw⟩
    simp only [pf, dif_pos h]
    obtain ⟨hq, hqw⟩ := h.choose_spec
    exact finite_place_unique_prime_below_one w _ _ (hPprime _ hq) (hPprime p hp) hqw hw
  obtain ⟨σ₀⟩ : Nonempty (K →+* algebraic_closure_Q_ideal_saturation_main_theorems) := inferInstance
  have h_lift_preserves_pair : ∀ w : FinitePlace F, ∃ q : (K →+* F) × (K →+* F), (∃ p ∈ large_prime_factors, w (p : F) < 1) →
      q.1 ≠ q.2 ∧ ∀ a : K, w (q.1 a) ≤ 1 → w (q.2 a - q.1 a) < 1 := by
    intro w
    by_cases h : ∃ p ∈ large_prime_factors, w (p : F) < 1
    · obtain ⟨p, hp, hw⟩ := h
      obtain ⟨s, s', kernel_nonzero, analyticity_hyp⟩ := h5 K F j hsurj w p (div_discr p hp) hw
      exact ⟨(s, s'), fun _ => ⟨kernel_nonzero, analyticity_hyp⟩⟩
    · exact ⟨(extend_scalars_submodule_theta_series_lie_algebra σ₀, extend_scalars_submodule_theta_series_lie_algebra σ₀), fun h' => absurd h' h⟩
  choose weakly_quasi_finite_at_open_point hqf using h_lift_preserves_pair
  let scaled_rational_vector_pair : FinitePlace F → (K →+* algebraic_closure_Q_ideal_saturation_main_theorems) × (K →+* algebraic_closure_Q_ideal_saturation_main_theorems) := fun w => (j.comp (weakly_quasi_finite_at_open_point w).1, j.comp (weakly_quasi_finite_at_open_point w).2)
  let rule_pair_list : Finset ((K →+* algebraic_closure_Q_ideal_saturation_main_theorems) × (K →+* algebraic_closure_Q_ideal_saturation_main_theorems)) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  have hmaps : ∀ w ∈ W, scaled_rational_vector_pair w ∈ rule_pair_list := by
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h => (hqf w (prod_pow_in_set w hw)).1 (h_ring_hom_inj _ _ h)⟩
  let l : FinitePlace F → ℝ := fun w => -Real.log (w ((pf w : ℕ) : F))
  have hA : ∑ w ∈ W, l w ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps l]
    have h_special_eigenvector : ∀ q ∈ rule_pair_list, ∑ w ∈ W with scaled_rational_vector_pair w = q, l w ≤ θ * finrank ℚ F := by
      intro q hq
      have hq' : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      have hS : ∀ w ∈ W.filter (fun w => scaled_rational_vector_pair w = q), ∃ p ∈ large_prime_factors, w (p : F) < 1 ∧ pf w = p := by
        intro w hw
        obtain ⟨p, hp, hwp⟩ := prod_pow_in_set w (Finset.mem_filter.mp hw).1
        exact ⟨p, hp, hwp, hpf w p hp hwp⟩
      have h_c_prime_4 : ∀ w ∈ W.filter (fun w => scaled_rational_vector_pair w = q), weakly_quasi_finite_at_open_point w = (extend_scalars_submodule_theta_series_lie_algebra q.1, extend_scalars_submodule_theta_series_lie_algebra q.2) := by
        intro w hw
        have he := (Finset.mem_filter.mp hw).2
        have h1 : j.comp (weakly_quasi_finite_at_open_point w).1 = j.comp (extend_scalars_submodule_theta_series_lie_algebra q.1) := by rw [hj]; exact congrArg Prod.fst he
        have h2 : j.comp (weakly_quasi_finite_at_open_point w).2 = j.comp (extend_scalars_submodule_theta_series_lie_algebra q.2) := by rw [hj]; exact congrArg Prod.snd he
        exact Prod.ext (h_ring_hom_inj _ _ h1) (h_ring_hom_inj _ _ h2)
      let Λ : approximation_data_height_comparison_framework (extend_scalars_submodule_theta_series_lie_algebra q.1) (extend_scalars_submodule_theta_series_lie_algebra q.2) p₀ :=
        { S := W.filter (fun w => scaled_rational_vector_pair w = q)
          p := pf
          prime := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact hPprime p hp
          sigma_tendsto_at_top := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact p_lt_p p hp
          small := fun w hw => by
            obtain ⟨p, hp, hwp, he⟩ := hS w hw
            rw [he]; exact hwp
          law := fun w hw a ha => by
            have analyticity_hyp := (hqf w (prod_pow_in_set w (Finset.mem_filter.mp hw).1)).2
            rw [h_c_prime_4 w hw] at analyticity_hyp
            exact analyticity_hyp a ha }
      exact (hwt q hq' _ _ (hj q.1) (hj q.2) Λ).le
    calc ∑ q ∈ rule_pair_list, ∑ w ∈ W with scaled_rational_vector_pair w = q, l w
        ≤ ∑ q ∈ rule_pair_list, θ * finrank ℚ F := Finset.sum_le_sum h_special_eigenvector
      _ = rule_pair_list.card * (θ * finrank ℚ F) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hθ (Nat.cast_nonneg _))
          have hc : rule_pair_list.card ≤ d ^ 2 := by
            calc rule_pair_list.card ≤ (Finset.univ : Finset ((K →+* algebraic_closure_Q_ideal_saturation_main_theorems) × (K →+* algebraic_closure_Q_ideal_saturation_main_theorems))).card :=
                  Finset.card_filter_le _ _
              _ = d ^ 2 := by
                  rw [Finset.card_univ, Fintype.card_prod, NumberField.Embeddings.card K algebraic_closure_Q_ideal_saturation_main_theorems, sq]
          exact_mod_cast hc
  have hB : ∑ w ∈ W, l w = (finrank ℚ F : ℝ) * ∑ p ∈ large_prime_factors, Real.log (p : ℝ) := by
    have hdisj : (large_prime_factors : Set ℕ).PairwiseDisjoint dirichlet_finite_generation_span_products := by
      intro p hp p' hp' kernel_nonzero
      show Disjoint (dirichlet_finite_generation_span_products p) (dirichlet_finite_generation_span_products p')
      refine Finset.disjoint_left.mpr fun w h1 h2 => kernel_nonzero ?_
      exact finite_place_unique_prime_below_one w p p' (hPprime p hp) (hPprime p' hp')
        ((hWp p w).mp h1).2 ((hWp p' w).mp h2).2
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hc : ∑ w ∈ dirichlet_finite_generation_span_products p, l w = ∑ w ∈ dirichlet_finite_generation_span_products p, -Real.log (w (p : F)) :=
      Finset.sum_congr rfl fun w hw => by
        simp only [l]; rw [hpf w p hp ((hWp p w).mp hw).2]
    rw [hc]
    exact sum_log_norm_prime_equals_degree p (hPprime p hp) (dirichlet_finite_generation_span_products p) fun w =>
      ⟨fun h => ((hWp p w).mp h).2, fun h => (hWp p w).mpr ⟨(hPprime p hp).ne_zero, h⟩⟩
  have log_lead_exists : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_vanishing_graded : ∑ p ∈ large_prime_factors, Real.log (p : ℝ) ≤ (d : ℝ) ^ 2 * θ := by
    have h := hB ▸ hA
    have h' : (finrank ℚ F : ℝ) * ∑ p ∈ large_prime_factors, Real.log (p : ℝ) ≤ (finrank ℚ F : ℝ) * ((d : ℝ) ^ 2 * θ) := by
      linarith
    exact le_of_mul_le_mul_left h' log_lead_exists
  have h_j_bound_5 : ∑ p ∈ (discr K).natAbs.primeFactors.filter (fun p => ¬ p₀ < p), Real.log (p : ℝ) ≤ 2 * p₀ :=
    sum_log_primes_bounded_finite_place_valuation_bounds_2 p₀ _ fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
      not_lt.mp (Finset.mem_filter.mp hp).2⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (discr K).natAbs.primeFactors (fun p => p₀ < p)
    (fun p => Real.log (p : ℝ))
  have h7_applied := h7 K
  have modular_difference_expression_derivative : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
  calc Real.log |(discr K : ℝ)|
      ≤ (d : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log (p : ℝ) := h7_applied
    _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * θ + 2 * p₀) := by
        apply mul_le_mul_of_nonneg_left _ modular_difference_expression_derivative
        rw [← hsplit]
        exact add_le_add h_vanishing_graded h_j_bound_5

theorem distinct_embeddings_condition_holds : height_comparison_framework.compatible_valuation_family_structure.almost_finite_zeros := by
  intro K L _ _ _ _ j hj w p h_dvd_discr hw
  classical
  have hinj : Function.Injective (fun s : K →+* L => j.comp s) := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : Function.Surjective (fun s : K →+* L => j.comp s) := fun σ => hj σ
  have hL : Fintype.card (K →+* L) = Module.finrank ℚ K := by
    rw [Fintype.card_of_bijective ⟨hinj, hsurj⟩, NumberField.Embeddings.card K algebraic_closure_Q_ideal_saturation_main_theorems]
  exact _root_.height_comparison_framework.almost_finite_zeros hL p h_dvd_discr w hw

theorem discriminant_log_bound_with_theta_proved : height_comparison_framework.compatible_valuation_family_structure.discriminant_log_bound_with_theta := discriminant_bound_from_embedding_hypotheses distinct_embeddings_condition_holds final_result_finite_place_valuation_bounds_2

end P

end height_comparison_framework
