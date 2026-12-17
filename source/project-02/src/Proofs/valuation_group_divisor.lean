import Proofs.valuation_divisor_equivalence

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def residue_field_eval (V : ValuationSubring K) (m : zeta_function_structure K →₀ ℤ) : V.ValueGroup := m.prod fun S k => S.1.sup V.valuation ^ k

theorem sup_valuation_nonzero (V : ValuationSubring K) (S : zeta_function_structure K) : S.1.sup V.valuation ≠ 0 := by
  obtain ⟨s, hs, h0⟩ := S.2
  intro h
  have := Finset.le_sup (f := V.valuation) hs
  rw [h] at this
  exact h0 (by simpa using this)

theorem value_group_element_nonzero (V : ValuationSubring K) (m : zeta_function_structure K →₀ ℤ) : residue_field_eval V m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun S _ => zpow_ne_zero _ (sup_valuation_nonzero V S)

theorem valuation_map_add_valuation_module_main_theorems (V : ValuationSubring K) (m m' : zeta_function_structure K →₀ ℤ) : residue_field_eval V (m + m') = residue_field_eval V m * residue_field_eval V m' :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) fun S _ _ => zpow_add₀ (sup_valuation_nonzero V S) _ _

theorem valuation_map_nsmul (V : ValuationSubring K) (n : ℕ) (m : zeta_function_structure K →₀ ℤ) : residue_field_eval V (n • m) = residue_field_eval V m ^ n := by
  induction n with
  | zero => simp [residue_field_eval]
  | succ n ih => rw [succ_nsmul, valuation_map_add_valuation_module_main_theorems, ih, pow_succ]

theorem value_group_pow_injective {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b :=
  (pow_left_inj₀ zero_le zero_le hn).mp h

theorem value_group_pow_le_iff {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) : a ^ n ≤ b ^ n ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le hn

theorem divisor_equiv_mul {D D' : lattice_integral_closure K} {V : ValuationSubring K} {u u' : K} (h : good_element_structure_derivation_valuation_approximation D V u) (h' : good_element_structure_derivation_valuation_approximation D' V u') :
    good_element_structure_derivation_valuation_approximation (D + D') V (u * u') := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  refine ⟨n * n', n' • m + n • m', Nat.mul_pos hn hn', fun S => by simp [hm, hm']; ring, ?_⟩
  change _ = residue_field_eval V _
  change _ = residue_field_eval V _ at hu hu'
  rw [valuation_map_add_valuation_module_main_theorems, valuation_map_nsmul, valuation_map_nsmul, ← hu, ← hu', map_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm n' n]

theorem divisor_equiv_valuation_eq {D : lattice_integral_closure K} {V : ValuationSubring K} {u u' : K} (h : good_element_structure_derivation_valuation_approximation D V u) (h' : good_element_structure_derivation_valuation_approximation D V u') :
    V.valuation u = V.valuation u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  change _ = residue_field_eval V _ at hu hu'
  have e : n' • m = n • m' := by
    ext S
    have : ((n' • m) S : ℚ) = (n • m') S := by simp [hm, hm']; ring
    exact_mod_cast this
  apply value_group_pow_injective (Nat.mul_pos hn hn').ne'
  rw [pow_mul, hu, mul_comm n n', pow_mul, hu', ← valuation_map_nsmul, ← valuation_map_nsmul, e]

theorem divisor_equiv_valuation_converse {D : lattice_integral_closure K} {V : ValuationSubring K} {u u' : K} (h : good_element_structure_derivation_valuation_approximation D V u)
    (e : V.valuation u' = V.valuation u) : good_element_structure_derivation_valuation_approximation D V u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  exact ⟨n, m, hn, hm, e ▸ hu⟩

theorem divisor_equiv_nonzero {D : lattice_integral_closure K} {V : ValuationSubring K} {u : K} (h : good_element_structure_derivation_valuation_approximation D V u) : u ≠ 0 := by
  obtain ⟨n, m, hn, -, hu⟩ := h
  rintro rfl
  exact value_group_element_nonzero V m (by rw [residue_field_eval, ← hu]; simp [hn.ne'])

variable [IsAlgClosed K]

theorem divisor_equiv_exists (D : lattice_integral_closure K) (V : ValuationSubring K) : ∃ u, good_element_structure_derivation_valuation_approximation D V u := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, 1, 0, one_pos, by simp, by simp⟩
  | add D D' h h' => exact ⟨_, divisor_equiv_mul h.choose_spec h'.choose_spec⟩
  | single S q =>
    obtain ⟨a, ha⟩ := V.valuation_surjective (residue_field_eval V (Finsupp.single S q.num))
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a q.pos
    refine ⟨u, q.den, Finsupp.single S q.num, q.pos, fun T => ?_, by rw [← map_pow, hu, ha]; rfl⟩
    by_cases h : S = T
    · subst h; simp [Rat.den_mul_eq_num]
    · simp [h]

theorem divisor_equiv_iff_valuation_eq {D : lattice_integral_closure K} {V : ValuationSubring K} {u : K} : good_element_structure_derivation_valuation_approximation D V u ↔ V.valuation u = weight_function_sieve_bilinear_intersection_axioms D V :=
  ⟨fun h => divisor_equiv_valuation_eq h (Classical.epsilon_spec (divisor_equiv_exists D V)),
    divisor_equiv_valuation_converse (Classical.epsilon_spec (divisor_equiv_exists D V))⟩

theorem divisor_valuation_exists_nonzero (D : lattice_integral_closure K) (V : ValuationSubring K) : ∃ u : K, u ≠ 0 ∧ V.valuation u = weight_function_sieve_bilinear_intersection_axioms D V :=
  let ⟨u, h⟩ := divisor_equiv_exists D V
  ⟨u, divisor_equiv_nonzero h, divisor_equiv_iff_valuation_eq.mp h⟩

theorem divisor_valuation_ne_zero (D : lattice_integral_closure K) (V : ValuationSubring K) : weight_function_sieve_bilinear_intersection_axioms D V ≠ 0 := by
  obtain ⟨u, h0, h⟩ := divisor_valuation_exists_nonzero D V
  rw [← h]; simpa using h0

theorem divisor_valuation_pos (D : lattice_integral_closure K) (V : ValuationSubring K) : 0 < weight_function_sieve_bilinear_intersection_axioms D V := zero_lt_iff.mpr (divisor_valuation_ne_zero D V)

theorem S_bound_add_le_shift (D D' : lattice_integral_closure K) (V : ValuationSubring K) : weight_function_sieve_bilinear_intersection_axioms (D + D') V = weight_function_sieve_bilinear_intersection_axioms D V * weight_function_sieve_bilinear_intersection_axioms D' V := by
  obtain ⟨u, h⟩ := divisor_equiv_exists D V
  obtain ⟨u', h'⟩ := divisor_equiv_exists D' V
  rw [← divisor_equiv_iff_valuation_eq.mp (divisor_equiv_mul h h'), map_mul, divisor_equiv_iff_valuation_eq.mp h, divisor_equiv_iff_valuation_eq.mp h']

theorem divisor_valuation_zero (V : ValuationSubring K) : weight_function_sieve_bilinear_intersection_axioms (0 : lattice_integral_closure K) V = 1 := by
  have := S_bound_add_le_shift (0 : lattice_integral_closure K) 0 V
  rw [add_zero] at this
  exact (mul_eq_left₀ (divisor_valuation_ne_zero _ V)).mp this.symm

theorem divisor_valuation_neg (D : lattice_integral_closure K) (V : ValuationSubring K) : weight_function_sieve_bilinear_intersection_axioms (-D) V = (weight_function_sieve_bilinear_intersection_axioms D V)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← S_bound_add_le_shift, neg_add_cancel, divisor_valuation_zero])

theorem valuation_sub_div (D D' : lattice_integral_closure K) (V : ValuationSubring K) : weight_function_sieve_bilinear_intersection_axioms (D - D') V = weight_function_sieve_bilinear_intersection_axioms D V / weight_function_sieve_bilinear_intersection_axioms D' V := by
  rw [sub_eq_add_neg, S_bound_add_le_shift, divisor_valuation_neg, div_eq_mul_inv]

theorem valuation_nsmul_divisor (n : ℕ) (D : lattice_integral_closure K) (V : ValuationSubring K) : weight_function_sieve_bilinear_intersection_axioms ((n : ℚ) • D) V = weight_function_sieve_bilinear_intersection_axioms D V ^ n := by
  induction n with
  | zero => simp [divisor_valuation_zero]
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, S_bound_add_le_shift, ih, pow_succ]

theorem valuation_finset_sum_divisor {ι : Type} (s : Finset ι) (D : ι → lattice_integral_closure K) (V : ValuationSubring K) :
    weight_function_sieve_bilinear_intersection_axioms (∑ i ∈ s, D i) V = ∏ i ∈ s, weight_function_sieve_bilinear_intersection_axioms (D i) V := by
  induction s using Finset.induction_on with
  | empty => simp [divisor_valuation_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, S_bound_add_le_shift, ih]

theorem valuation_mono_divisor {σ : Type} [Fintype σ] (M : σ → lattice_integral_closure K) (α : σ →₀ ℕ) (V : ValuationSubring K) :
    weight_function_sieve_bilinear_intersection_axioms (mono M α) V = ∏ i, weight_function_sieve_bilinear_intersection_axioms (M i) V ^ α i := by
  simp only [mono, valuation_finset_sum_divisor, valuation_nsmul_divisor]

theorem valuation_single_divisor (S : zeta_function_structure K) (V : ValuationSubring K) : weight_function_sieve_bilinear_intersection_axioms (Finsupp.single S 1) V = S.1.sup V.valuation := by
  obtain ⟨a, ha⟩ := V.valuation_surjective (S.1.sup V.valuation)
  rw [← ha]
  refine (divisor_equiv_iff_valuation_eq.mp ⟨1, Finsupp.single S 1, one_pos, fun T => ?_, by simp [ha]⟩).symm
  by_cases h : S = T
  · subst h; simp
  · simp [h]

omit [IsAlgClosed K] in
theorem as_finsupp_single {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) :
    ∃ S : zeta_function_structure K, S.1 = Finset.univ.image s ∧ mk_word s = Finsupp.single S 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, by simp, hi⟩
  exact ⟨⟨_, this⟩, rfl, dif_pos this⟩

theorem valuation_of_support_divisor {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) (V : ValuationSubring K) :
    weight_function_sieve_bilinear_intersection_axioms (mk_word s) V = Finset.univ.sup fun i => V.valuation (s i) := by
  obtain ⟨S, h1, h2⟩ := as_finsupp_single h
  rw [h2, valuation_single_divisor, h1, Finset.sup_image]; rfl

theorem bounded_iff_exists_valuation_bound {D : lattice_integral_closure K} : algebraic_independence_bounding L Ω D ↔ ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → V.valuation s ≤ weight_function_sieve_bilinear_intersection_axioms D V := by
  refine exists_congr fun s => and_congr_right fun _ => forall₂_congr fun V _ => ⟨fun h => ?_, fun h u hu => ?_⟩
  · obtain ⟨u, hu⟩ := divisor_equiv_exists D V
    have := (V.valuation_le_one_iff _).mpr (h u hu)
    rwa [map_div₀, divisor_equiv_iff_valuation_eq.mp hu, div_le_one₀ (divisor_valuation_pos D V)] at this
  · rwa [← V.valuation_le_one_iff, map_div₀, divisor_equiv_iff_valuation_eq.mp hu, div_le_one₀ (divisor_valuation_pos D V)]

theorem zero_divisor_bounded_at_origin : algebraic_independence_bounding L Ω (0 : lattice_integral_closure K) := bounded_iff_exists_valuation_bound.mpr ⟨1, one_ne_zero, fun V _ => by simp [divisor_valuation_zero]⟩

theorem bounded_add_valuation_module_main_theorems {D D' : lattice_integral_closure K} (h : algebraic_independence_bounding L Ω D) (h' : algebraic_independence_bounding L Ω D') : algebraic_independence_bounding L Ω (D + D') := by
  obtain ⟨s, h0, hs⟩ := bounded_iff_exists_valuation_bound.mp h
  obtain ⟨s', k_nonneg, hs'⟩ := bounded_iff_exists_valuation_bound.mp h'
  exact bounded_iff_exists_valuation_bound.mpr ⟨s * s', mul_ne_zero h0 k_nonneg, fun V hV => by
    rw [map_mul, S_bound_add_le_shift]; exact mul_le_mul' (hs V hV) (hs' V hV)⟩

theorem bounded_nsmul_valuation_module_main_theorems {q : ℚ} (hq : 0 ≤ q) {D : lattice_integral_closure K} (h : algebraic_independence_bounding L Ω D) : algebraic_independence_bounding L Ω (q • D) := by
  obtain ⟨s, h0, hs⟩ := bounded_iff_exists_valuation_bound.mp h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.pos
  refine bounded_iff_exists_valuation_bound.mpr ⟨u, ?_, fun V hV => ?_⟩
  · rintro rfl
    exact pow_ne_zero _ h0 (by rw [← hu]; simp [q.den_nz])
  · have e : (q.den : ℚ) • q • D = (q.num.toNat : ℚ) • D := by
      rw [smul_smul, Rat.den_mul_eq_num]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
    rw [← value_group_pow_le_iff q.den_nz, ← map_pow, hu, ← valuation_nsmul_divisor, e, valuation_nsmul_divisor, map_pow]
    exact pow_le_pow_left' (hs V hV) _

omit [IsAlgClosed K] in
theorem equivalent_characters.valuation_eventually_max {D D' : lattice_integral_closure K} (h : equivalent_characters L Ω D D') : linear_constraints L Ω D D' := ⟨1, one_ne_zero, fun V hV => by simp [h V hV]⟩

omit [IsAlgClosed K] in
theorem linear_constraints.rfl {D : lattice_integral_closure K} : linear_constraints L Ω D D := equivalent_characters.valuation_eventually_max fun _ _ => Eq.refl _

omit [IsAlgClosed K] in
theorem linear_constraints.symm {D D' : lattice_integral_closure K} (h : linear_constraints L Ω D D') : linear_constraints L Ω D' D := by
  obtain ⟨s, h0, hs⟩ := h
  refine ⟨s⁻¹, inv_ne_zero h0, fun V hV => ?_⟩
  rw [hs V hV, map_inv₀, inv_mul_cancel_left₀ (by simpa using h0)]

omit [IsAlgClosed K] in
theorem linear_constraints.trans {D D' D'' : lattice_integral_closure K} (h : linear_constraints L Ω D D') (h' : linear_constraints L Ω D' D'') : linear_constraints L Ω D D'' := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', k_nonneg, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 k_nonneg, fun V hV => by rw [hs V hV, hs' V hV, map_mul, mul_assoc]⟩

theorem linear_constraints.add {D D' E E' : lattice_integral_closure K} (h : linear_constraints L Ω D D') (h' : linear_constraints L Ω E E') : linear_constraints L Ω (D + E) (D' + E') := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', k_nonneg, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 k_nonneg, fun V hV => by
    rw [S_bound_add_le_shift, S_bound_add_le_shift, hs V hV, hs' V hV, map_mul, mul_mul_mul_comm]⟩

theorem linear_constraints.neg_mem_2 {D D' : lattice_integral_closure K} (h : linear_constraints L Ω D D') : linear_constraints L Ω (-D) (-D') := by
  have := h.symm.add (linear_constraints.rfl (D := -D - D'))
  convert this using 1 <;> abel

theorem linear_constraints.sub_2 {D D' E E' : lattice_integral_closure K} (h : linear_constraints L Ω D D') (h' : linear_constraints L Ω E E') : linear_constraints L Ω (D - E) (D' - E') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg_mem_2

theorem linear_constraints.growth_bound_finset_sum {ι : Type} (s : Finset ι) {D D' : ι → lattice_integral_closure K} (h : ∀ i ∈ s, linear_constraints L Ω (D i) (D' i)) :
    linear_constraints L Ω (∑ i ∈ s, D i) (∑ i ∈ s, D' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using linear_constraints.rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem linear_constraints.equivalence_implies_property_transfer {D D' : lattice_integral_closure K} (h : linear_constraints L Ω D D') (h' : algebraic_independence_bounding L Ω D') : algebraic_independence_bounding L Ω D := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', k_nonneg, hs'⟩ := bounded_iff_exists_valuation_bound.mp h'
  exact bounded_iff_exists_valuation_bound.mpr ⟨s * s', mul_ne_zero h0 k_nonneg, fun V hV => by
    rw [hs V hV, map_mul]; exact mul_le_mul' le_rfl (hs' V hV)⟩

theorem linear_constraints.perturbed_divisor_existence {D D' : lattice_integral_closure K} (h : linear_constraints L Ω D D') : algebraic_independence_bounding L Ω (D - D') :=
  (h.sub_2 linear_constraints.rfl).equivalence_implies_property_transfer (by simpa using zero_divisor_bounded_at_origin)

variable {t : Ω} {x : K} {B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ}

theorem linear_constraints.right (hB : bilinear_form_axioms L t x B) {D D' : lattice_integral_closure K} (h : linear_constraints L Ω D D') (E : lattice_integral_closure K) : B E D = B E D' := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E E' a b => simp [a, b]
  | single S q =>
    have h1 := hB.effective_hilbert_nullstellensatz_char_zero_reduction_valuation S _ h.perturbed_divisor_existence
    have h2 := hB.effective_hilbert_nullstellensatz_char_zero_reduction_valuation S _ h.symm.perturbed_divisor_existence
    rw [map_sub] at h1 h2
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1; linarith

theorem linear_constraints.both (hB : bilinear_form_axioms L t x B) {D D' E E' : lattice_integral_closure K} (h : linear_constraints L Ω D D') (h' : linear_constraints L Ω E E') :
    B D E = B D' E' := by
  rw [h'.right hB, hB.symm, h.right hB, hB.symm]

end bounded_height_framework.scheme_height_bounds.integral_element_structure
