import Proofs.sieve_embedding_height_aliases
import Proofs.int_sieve_bilinear_axioms
import Proofs.axiom_conjunction_holds

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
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

private theorem log_abs_of_nonzero_int {m : ℤ} (hm : m ≠ 0) : bounded_height_framework.negation_vector m = Real.log (m.natAbs : ℝ) := by
  rw [bounded_height_framework.negation_vector, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

private theorem log_abs_of_power {m : ℤ} (hm : m ≠ 0) (G : ℕ) : bounded_height_framework.negation_vector (m ^ G) = G * bounded_height_framework.negation_vector m := by
  rw [log_abs_of_nonzero_int (pow_ne_zero G hm), log_abs_of_nonzero_int hm, Int.natAbs_pow, Nat.cast_pow,
    Real.log_pow]

private theorem padic_val_of_power (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]

private def primes_to_nat_embedding_sieve_bilinear_intersection_axioms : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩

private theorem padic_val_log_bound_sieve_bilinear_intersection_axioms_2 {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ bounded_height_framework.negation_vector m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [log_abs_of_nonzero_int hm]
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
    is_admissible_log_weight (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (normalized_norm a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) /
            Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ bounded_height_framework.negation_vector (Algebra.norm ℤ a) / Module.finrank ℚ F :=
        div_le_div_of_nonneg_right (padic_val_log_bound_sieve_bilinear_intersection_axioms_2 hN s) (Nat.cast_nonneg _)
    _ = normalized_norm a := rfl

end Count

section Window
variable {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n)

private theorem masking_structure_dim_positive (A : masking_structure) : 0 < A.dim := zero_lt_one.trans_le A.dim_ge_one

private theorem card_bound_via_weighted_sum (B : Finset A.pair_type_of_A_F) (w : Nat.Primes → ℝ) {X : ℝ} (hX : is_admissible_log_weight w X)
    (hw : ∀ P, ((lead_from_matrix B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := pair_counting_height_inequality B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) =
      A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (masking_structure_dim_positive A).le]

private theorem siege_monotone {m m' : ℝ} {q q' : A.pair_type_of_A_F → Prop} (h : S.almost_every_def m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.almost_every_def m' q' := by
  obtain ⟨B, hB, h_choose_property⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (masking_structure_dim_positive A).le),
    fun P hP theta_in_nonunits => hq P hP (h_choose_property P hP theta_in_nonunits)⟩

private theorem siegel_from_summable {f : A.pair_type_of_A_F → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.equiv_structure f g)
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
  change ∑ alg_hom ∈ s, g P ≤ A.dim * g P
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
  · have h' : ∀ i ∈ s, ∃ B : Finset A.pair_type_of_A_F, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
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
    have house_pow_le_pow_house : normalized_norm (u ^ G) = G * normalized_norm u := by
      simp only [normalized_norm, map_pow, log_abs_of_power h_nu_in_lattice]
      ring
    refine ⟨house_pow_le_pow_house, ?_⟩
    have boolean_component_weight : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) :=
      ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := masking_structure_dim_positive A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast boolean_component_weight) hd.le).trans hg
    have nonvanishing_log_representation : Real.log (P.1 : ℕ) ≤ S.linear_poly_t := (S.hP P hP).2
    have h_log_nonneg_6 : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) ≤ S.linear_poly_t :=
      (mul_le_of_le_one_left h_log_nonneg_6 hle).trans nonvanishing_log_representation
    rw [adjusted_log_norm, house_pow_le_pow_house, map_pow, padic_val_of_power]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
          Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

private theorem linear_map_matrix_factorization {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : surjective_pair_condition φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have boolean_component_weight : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [boolean_component_weight]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem weight_transfer_via_matrix {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : compatible_weight_pair φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [submodule_x, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem rank_one_factor_left {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (witt_vector_over_Zp p)) (N : Matrix 𝒜 𝒜' (witt_vector_over_Zp p)) (h : matrix_submodule_retraction (M * N)) : matrix_submodule_retraction M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold matrix_submodule_retraction at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem matrix_inverse_preserved_under_cast {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have is_unit_preserved_under_ring_map := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at is_unit_preserved_under_ring_map
  rw [← is_unit_preserved_under_ring_map, h]
  simp

private def matrix_mod_hom (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem matrix_mod_hom_surjective (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (matrix_mod_hom q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, matrix_inverse_preserved_under_cast h, Matrix.one_mulVec]

private theorem matrix_mod_commutes_with_reduction (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    matrix_mod_hom q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [matrix_mod_hom, Matrix.mulVec, dotProduct]

private theorem matrix_mod_hom_expanded (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : matrix_mod_hom q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [matrix_mod_hom, Matrix.mulVec, dotProduct]

private theorem weight_matrix_factorization_in_algebra {A : masking_structure} (P : A.pair_type_of_A_F) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.computable_with_exp_bound} {w' : σ → 𝒜' → A.computable_with_exp_bound} (h : compatible_weight_pair φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → witt_vector_over_Zp P.1) := by
  ext α l'
  simp [Matrix.mul_apply, weight_transfer_via_matrix h hL α l', map_sum]

theorem approximation_data_implies_structure_sieve_bilinear_intersection_axioms_2 : approximation_implies_structure_alias := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_fiber_component, -, -, -, -, -, -, eval_linear_fiber_at_infinity, h_eval_property, h_homogeneous_in_ideal, -, -, h_remaining_7,
    h_axioms_conj, -, h_approx_monotone, -, -, -, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have h_main_bound_2 : ∀ (g : exists_renaming_subgroup) (x : A.M.F), A.fiber_map_x P (g • x) = g • A.fiber_map_x P x :=
    fun g x => masking_structure.equivariant_under_to P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (h_approx_monotone _ Z E p' p hE hp')
    have h2 : dist (A.fiber_map_x P y') (A.fiber_map_x P y) ≤ dist y' y := by
      simpa using (masking_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y' y
    linarith [dist_triangle (A.fiber_map_x P y') (A.fiber_map_x P y) (S.scaled_y0 w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.fiber_map_x P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.fiber_map_x P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [masking_structure.proj_smul_x, hc.construct_jacket_instance.smul _ _ _ _ hE.1 hF, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.fiber_map_x P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.fiber_map_x P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.fiber_map_x P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.construct_jacket_instance.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := shift_isometry (A.fiber_map_x P y) (A.fiber_map_x P y') u v
    linarith [dist_triangle (A.fiber_map_x P (y ⊞₂ y')) (A.fiber_map_x P y ⊞₂ A.fiber_map_x P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' morphism_evaluation_at_points hoff pullback_pos_def_instance
    obtain ⟨L, R, factorization_eq, hL⟩ := linear_map_matrix_factorization pullback_pos_def_instance.1
    have hW := weight_matrix_factorization_in_algebra P pullback_pos_def_instance hL
    have hF' : polynomial_vanishes_on_weight_matrix P w' := by
      refine rank_one_factor_left _ (R.map (Int.cast : ℤ → witt_vector_over_Zp P.1)) ?_
      rw [hW, Matrix.mul_assoc, matrix_inverse_preserved_under_cast factorization_eq, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' h_k_exists => ?_⟩
    have hq : ∀ ω, matrix_mod_hom _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (canonical_choice φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [matrix_mod_commutes_with_reduction]
      ext β
      simp [canonical_choice, hL]
    have h1 := h_homogeneous_in_ideal _ Z' E' (p - p') (canonical_choice φ Z') (matrix_mod_hom _ L) h_k_exists (matrix_mod_hom_surjective _ factorization_eq) hq
    have h2 := eval_linear_fiber_at_infinity _ _ _ _ _ _ h1 (h_axioms_conj _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := h_eval_property _ _ _ _ h2 (fun α => (morphism_evaluation_at_points α).loc_rename g) g⁻¹
    have h_transform_inv_cancel : transformed_process g⁻¹ (transformed_process g Z) = Z := by
      rw [← h_fiber_component, inv_mul_cancel]
      rfl
    rw [h_transform_inv_cancel] at h3
    have h4 : dist (A.fiber_map_x P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => matrix_mod_hom _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact matrix_mod_hom_expanded _ L _ α
    have h_rk_apply : (fun α => probabilistic_independence_bounds.loc_rename g (probabilistic_independence_bounds.loc_rename g⁻¹
        (fun ω => matrix_mod_hom ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => matrix_mod_hom _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => matrix_mod_hom ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : probabilistic_independence_bounds.uniform_random_variable fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [matrix_mod_hom_expanded] using h1.1
    change dist (A.fiber_map_x P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.construct_jacket_instance.pull E' L _ a h_k_exists.1 hU hF, ← hΦ, ← h_rk_apply, ← hc.construct_jacket_instance.r_equivariance_under_sl2z _ _ a g h3.1 hF,
      h_main_bound_2, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' morphism_evaluation_at_points ⟨E₀, h_disjoint_surj_2⟩ hoff pullback_pos_def_instance hs
    obtain ⟨L, R, factorization_eq, hL⟩ := linear_map_matrix_factorization pullback_pos_def_instance.1
    have hW := weight_matrix_factorization_in_algebra P pullback_pos_def_instance hL
    have hF' : polynomial_vanishes_on_weight_matrix P w' := rank_one_factor_left _ (L.map (Int.cast : ℤ → witt_vector_over_Zp P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' h_k_exists => ?_⟩
    have hq : ∀ ω, matrix_mod_hom _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (canonical_choice φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [matrix_mod_commutes_with_reduction]
      ext β
      simp [canonical_choice, hL]
    have h1 := h_homogeneous_in_ideal _ Z E₀ p (canonical_choice φ Z) (matrix_mod_hom _ L) h_disjoint_surj_2 (matrix_mod_hom_surjective _ factorization_eq) hq
    have h2 := h_eval_property _ _ _ _ h1 (fun β => (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points).comp fun v => φ v β) g
    have h3 := eval_linear_fiber_at_infinity _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => matrix_mod_hom _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact matrix_mod_hom_expanded _ L _ α
    have hU : probabilistic_independence_bounds.uniform_random_variable fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [matrix_mod_hom_expanded] using h1.1
    have first_map_eq : dist (A.fiber_map_x P (g • y))
        (S.ξ P.1 (fun α => probabilistic_independence_bounds.loc_rename g fun ω => matrix_mod_hom _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.construct_jacket_instance.r_equivariance_under_sl2z _ _ a g h1.1 hF', hΦ, hc.construct_jacket_instance.pull E₀ L _ a h_disjoint_surj_2.1 hU hF', ← hW, h_main_bound_2,
        _root_.dist_smul]
      exact hR E₀ h_disjoint_surj_2
    have infimum_related_value := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 h_k_exists.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg h_k_exists.2
    have nonvanishing_log_representation : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.linear_poly_t := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(probabilistic_independence_bounds.H fun ω =>
        probabilistic_independence_bounds.loc_rename g (fun ω => matrix_mod_hom _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.linear_poly_t)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := h_remaining_7 _ Z' _ E' (p + p') p'' h3 h_k_exists hs α
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left nonvanishing_log_representation (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have h_second_in_k0 := infimum_related_value.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.fiber_map_x P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add first_map_eq h_second_in_k0
      _ = _ := by
        rw [algebraic_cocycle_data.entropy_bound_expression]
        ring

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end
