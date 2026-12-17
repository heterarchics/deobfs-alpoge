import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant NumberField

section Count
variable {F : Type} [Field F] [NumberField F]

private def lead_from_matrix (B : Finset (Pair F)) (P : Nat.Primes) : Finset (𝓞 F →+* witt_vector_over_Zp P) :=
  B.preimage (fun τ : 𝓞 F →+* witt_vector_over_Zp P => (⟨P, τ⟩ : Pair F)) fun _ _ _ _ h => by simpa using h

omit [NumberField F] in
private theorem primes_fiber_membership_iff {B : Finset (Pair F)} {P : Nat.Primes} {τ : 𝓞 F →+* witt_vector_over_Zp P} :
    τ ∈ lead_from_matrix B P ↔ (⟨P, τ⟩ : Pair F) ∈ B :=
  Finset.mem_preimage

omit [NumberField F] in
private theorem primes_fiber_cardinality (B : Finset (Pair F)) (P : Nat.Primes) :
    (lead_from_matrix B P).card = (B.filter fun x => x.1 = P).card := by
  classical
  refine (Finset.card_preimage _ _ _).trans
    (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
  constructor
  · rintro ⟨τ, rfl⟩
    rfl
  · obtain ⟨Q, τ⟩ := x
    rintro (rfl : Q = P)
    exact ⟨τ, rfl⟩

omit [NumberField F] in
private theorem pair_counting_height_inequality (B : Finset (Pair F)) (w : Nat.Primes → ℝ)
    (hw : ∀ P, ((lead_from_matrix B P).card : ℝ) ≤ w P) :
    (B.card : ℝ) * (1 / 2) ≤ ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_image Sigma.fst B, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [← primes_fiber_cardinality]
  have nonvanishing_log_representation := entropy_decomposition_determinant.measure_minkowski_constructions.prime_log_partition_bounds.log_prime_at_least_half_prime_log_partition_bounds_2 P.2
  calc ((lead_from_matrix B P).card : ℝ) * (1 / 2) ≤ (lead_from_matrix B P).card * Real.log (P : ℕ) :=
        mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)
    _ ≤ w P * Real.log (P : ℕ) := mul_le_mul_of_nonneg_right (hw P) (by linarith)

private theorem log_nat_abs_eq {m : ℤ} (hm : m ≠ 0) : bounded_height_framework_2.iterate_F_R m = Real.log (m.natAbs : ℝ) := by
  rw [bounded_height_framework_2.iterate_F_R, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

private theorem p_adic_val_pow {m : ℤ} (hm : m ≠ 0) (G : ℕ) : bounded_height_framework_2.iterate_F_R (m ^ G) = G * bounded_height_framework_2.iterate_F_R m := by
  rw [log_nat_abs_eq (pow_ne_zero G hm), log_nat_abs_eq hm, Int.natAbs_pow, Nat.cast_pow,
    Real.log_pow]

private theorem padic_val_of_power (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]

private def primes_to_nat_embedding_sieve_bilinear_intersection_axioms : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩

private theorem padic_val_log_bound_sieve_bilinear_intersection_axioms_2 {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ bounded_height_framework_2.iterate_F_R m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [log_nat_abs_eq hm]
  calc ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ)
        = ∑ p ∈ s.map primes_to_nat_embedding_sieve_bilinear_intersection_axioms, h p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun P _ => ?_
        change _ = (m.natAbs.factorization (P : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ)
        rw [Nat.factorization_def _ P.2]
        rfl
    _ = ∑ p ∈ (s.map primes_to_nat_embedding_sieve_bilinear_intersection_axioms).filter (· ∈ m.natAbs.primeFactors), h p := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro h0
        exact hp (by simp [h_def, h0])
    _ ≤ ∑ p ∈ m.natAbs.primeFactors, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          fun p _ _ => hnn p
    _ = Real.log (m.natAbs : ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private theorem norm_padic_val_summable (a : 𝓞 F) (ha : a ≠ 0) :
    is_admissible_log_weight (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (mean_log_abs_norm a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) /
            Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ bounded_height_framework_2.iterate_F_R (Algebra.norm ℤ a) / Module.finrank ℚ F :=
        div_le_div_of_nonneg_right (padic_val_log_bound_sieve_bilinear_intersection_axioms_2 hN s) (Nat.cast_nonneg _)
    _ = mean_log_abs_norm a := rfl

end Count

section Window
variable {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n)

private theorem masking_structure_dim_positive (A : masking_structure) : 0 < A.dim := zero_lt_one.trans_le A.dim_ge_one

private theorem card_bound_via_weighted_sum (B : Finset A.homogeneous_prime_annihilator) (w : Nat.Primes → ℝ) {X : ℝ} (hX : is_admissible_log_weight w X)
    (hw : ∀ P, ((lead_from_matrix B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := pair_counting_height_inequality B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) =
      A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (masking_structure_dim_positive A).le]

private theorem siege_monotone {m m' : ℝ} {q q' : A.homogeneous_prime_annihilator → Prop} (h : S.almost_every_def m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.almost_every_def m' q' := by
  obtain ⟨B, hB, h_choose_property⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (masking_structure_dim_positive A).le),
    fun P hP theta_in_nonunits => hq P hP (h_choose_property P hP theta_in_nonunits)⟩

private theorem siegel_from_summable {f : A.homogeneous_prime_annihilator → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.equiv_structure f g)
    (hg : is_admissible_log_weight g X) (hε : 0 < ε) : S.almost_every_def (2 * X / ε) fun P => f P ≤ ε := by
  classical
  refine ⟨S.W.filter fun P => ε < f P, ?_,
    fun P hP theta_in_nonunits => not_lt.1 fun h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  have hX : is_admissible_log_weight (fun P => g P / ε) (X / ε) := by
    refine ⟨fun P => div_nonneg (hg.1 P) hε.le, fun s => ?_⟩
    calc ∑ P ∈ s, g P / ε * Real.log (P : ℕ) = (∑ P ∈ s, g P * Real.log (P : ℕ)) / ε := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      _ ≤ X / ε := div_le_div_of_nonneg_right (hg.2 s) hε.le
  have hw : ∀ P, ((lead_from_matrix (S.W.filter fun P => ε < f P) P).card : ℝ) ≤ A.dim * (g P / ε) := by
    intro P
    rw [mul_div_assoc', le_div_iff₀ hε]
    calc _ = (lead_from_matrix (S.W.filter fun P => ε < f P) P).card • ε := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ τ ∈ lead_from_matrix (S.W.filter fun P => ε < f P) P, f ⟨P, τ⟩ :=
          Finset.card_nsmul_le_sum _ _ _ fun τ hτ => (Finset.mem_filter.1 (primes_fiber_membership_iff.1 hτ)).2.le
      _ ≤ A.dim * g P := hf.2 P _
  exact (card_bound_via_weighted_sum _ _ hX hw).trans_eq (by ring)

private theorem siegel_from_summable_prime_pair (pc : prime_splitting_finiteness) {g : Nat.Primes → ℝ} {X ε : ℝ} (hg : is_admissible_log_weight g X)
    (hε : 0 < ε) :
    S.almost_every_def (2 * X / ε) fun P => g P.1 ≤ ε := by
  refine siegel_from_summable S (f := fun P => g P.1) ⟨fun P => hg.1 P.1, fun P s => ?_⟩ hg hε
  change ∑ alg_hom_2 ∈ s, g P ≤ A.dim * g P
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (s.card : ℝ) ≤ A.dim := by
    unfold masking_structure.dim
    exact_mod_cast (pc A.F).1 P s
  exact mul_le_mul_of_nonneg_right hs (hg.1 P)

end Window

theorem main_result_prop_implication : embedding_bounds_implies_sieve := by
  intro pc A n S
  classical
  refine
    { mono := fun h hm hq => siege_monotone S h hm hq
      and := fun {m m' q q'} h h' => ?_
      all := fun {ι} s m r h => ?_
      sieve_bilinear_field := fun {m q} h hm => ?_
      of_forall := fun {q} h => ⟨∅, by simp, fun P hP _ => h P hP⟩
      ae_bound_2 := fun hf hg hε => siegel_from_summable S hf hg hε
      of_prime := fun hg hε => siegel_from_summable_prime_pair S pc hg hε
      unit := fun u X hu hX => ?_
      ne := fun q => ?_
      depth := fun M X hM hX => ?_ }
  · obtain ⟨B, hB, hq⟩ := h
    obtain ⟨B', hB', hq'⟩ := h'
    refine ⟨B ∪ B', ?_, fun P hP theta_in_nonunits => ?_⟩
    · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
        exact_mod_cast Finset.card_union_le B B'
      linarith
    · rw [Finset.mem_union, not_or] at theta_in_nonunits
      exact ⟨hq P hP theta_in_nonunits.1, hq' P hP theta_in_nonunits.2⟩
  · have h' : ∀ i ∈ s, ∃ B : Finset A.homogeneous_prime_annihilator, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
    choose! B hB hr using h'
    refine ⟨s.biUnion B, ?_, fun P hP theta_in_nonunits i hi =>
      hr i hi P hP fun hPi => theta_in_nonunits (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
    calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ s, m * A.dim := Finset.sum_le_sum hB
      _ = s.card * m * A.dim := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · obtain ⟨B, hB, hq⟩ := h
    have hm' : m * A.dim < S.W.card := by
      have h1 := hm
      unfold algebraic_cocycle_data.card at h1
      rwa [lt_div_iff₀ (masking_structure_dim_positive A)] at h1
    have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm'
    obtain ⟨P, h_meromorphic_entries, theta_in_nonunits⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨P, h_meromorphic_entries, hq P h_meromorphic_entries theta_in_nonunits⟩
  · refine ⟨S.W.filter fun P => ¬ IsUnit (P.2 u), ?_,
      fun P hP theta_in_nonunits => not_not.1 fun h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)⟩
    have hw : ∀ P, ((lead_from_matrix (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
        A.dim * ((padicValInt P (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F) := by
      intro P
      have hc : ((lead_from_matrix (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
          (padicValInt P (Algebra.norm ℤ u) : ℝ) := by
        exact_mod_cast (pc A.F).2.2 P u _ hu fun τ hτ => (Finset.mem_filter.1 (primes_fiber_membership_iff.1 hτ)).2
      refine hc.trans_eq ?_
      have hd : (Module.finrank ℚ A.F : ℝ) ≠ 0 := (masking_structure_dim_positive A).ne'
      unfold masking_structure.dim
      field_simp
    have hL := norm_padic_val_summable u hu
    exact card_bound_via_weighted_sum _ _ ⟨hL.1, fun s => (hL.2 s).trans hX⟩ hw
  · have hc : ((S.W.filter fun P => P.1 = q).card : ℝ) ≤ A.dim := by
      have e := primes_fiber_cardinality (S.W.filter fun P => P.1 = q) q
      rw [Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.1 hx).2] at e
      rw [← e]
      unfold masking_structure.dim
      exact_mod_cast (pc A.F).1 q _
    exact ⟨S.W.filter fun P => P.1 = q, by rwa [one_mul],
      fun P hP theta_in_nonunits h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  · have hL := norm_padic_val_summable M hM
    have hNM : Algebra.norm ℤ M ≠ 0 := Algebra.norm_ne_zero_iff.2 hM
    refine siege_monotone S (siegel_from_summable_prime_pair S pc hL one_pos) (by rw [div_one]; linarith)
      fun P hP hg u G hu => ?_
    have := Fact.mk P.1.2
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hM (zero_dvd_iff.1 hu)
    have h_nu_in_lattice : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
    have house_pow_le_pow_house : mean_log_abs_norm (u ^ G) = G * mean_log_abs_norm u := by
      simp only [mean_log_abs_norm, map_pow, p_adic_val_pow h_nu_in_lattice]
      ring
    refine ⟨house_pow_le_pow_house, ?_⟩
    have ratio_le_sum_cross : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) :=
      ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := masking_structure_dim_positive A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast ratio_le_sum_cross) hd.le).trans hg
    have nonvanishing_log_representation : Real.log (P.1 : ℕ) ≤ S.linear_poly_t := (S.hP P hP).2
    have h_log_nonneg_19 : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) ≤ S.linear_poly_t :=
      (mul_le_of_le_one_left h_log_nonneg_19 hle).trans nonvanishing_log_representation
    rw [adjusted_log_norm, house_pow_le_pow_house, map_pow, padic_val_of_power]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
          Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
