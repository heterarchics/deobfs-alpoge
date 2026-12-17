import Mathlib
import Proofs.fin_prefix_degree_bounds
import Proofs.coeff_nat_abs_sum_bounds
import Proofs.valuation_irreducible

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.E

namespace transcendence_and_valuation_bounds

open MvPolynomial elliptic_torsion_conjecture.G

section sum_index_type

variable {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor]

theorem char_zero_of (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) : CharZero (adjoin_intermediate_field_strict z η) := inferInstance

noncomputable def polynomial_element_construction (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (w : Fin 10) :
    Fin 10 → Polynomial (adjoin_intermediate_field_strict z η) := fun i =>
  if i = w then Polynomial.X else
    if h : i.val + 1 < z then
      Polynomial.C ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem substitution_poly_nat_degree_le_one (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (w : Fin 10) (i : Fin 10) :
    (polynomial_element_construction z η w i).natDegree ≤ 1 := by
  unfold polynomial_element_construction
  split_ifs <;> simp

theorem aeval_substitution_commutes_transcendence_and_valuation_bounds (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (w : Fin 10) (hw : w.val + 1 = z)
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ fin_lt_prefix_10 z) :
    Polynomial.aeval (η w) (aeval (polynomial_element_construction z η w) b) = aeval η b := by
  have := hom_congr_vars (f₁ := (Polynomial.aeval (η w)).toRingHom.comp
      (aeval (polynomial_element_construction z η w)).toRingHom) (f₂ := (aeval η).toRingHom) (p₁ := b) (p₂ := b)
    (RingHom.ext_int _ _) ?_ rfl
  · simpa using this
  · intro i hi _
    have hi' : i.val < z := by
      have := hb hi
      simpa [fin_lt_prefix_10] using this
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
      aeval_X]
    unfold polynomial_element_construction
    by_cases h_eq_case : i = w
    · subst h_eq_case; simp
    · rw [if_neg h_eq_case, dif_pos (by
        have : i.val ≠ w.val := fun h => h_eq_case (Fin.ext h)
        omega)]
      simp

theorem substitution_poly_degree_bound (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (w : Fin 10)
    (b : MvPolynomial (Fin 10) ℤ) :
    (aeval (polynomial_element_construction z η w) b).natDegree ≤ b.totalDegree := by
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  rw [show (algebraMap ℤ (Polynomial (adjoin_intermediate_field_strict z η))) (b.coeff d) =
      Polynomial.C (algebraMap ℤ (adjoin_intermediate_field_strict z η) (b.coeff d)) from rfl, Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le) ?_
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left (d i) (substitution_poly_nat_degree_le_one z η w i)) ?_
  simp only [mul_one]
  exact le_totalDegree hd

theorem alg_indep_nonvanishing_integral_closure_bound (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1))
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ fin_lt_prefix_10 z) (corollary_Q : b ≠ 0) : aeval η b ≠ 0 := by
  obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b
    (Subtype.val : {i : Fin 10 // i.val < z} → Fin 10) Subtype.val_injective (by
      intro i hi
      have := hb hi
      simp only [fin_lt_prefix_10, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨i, this⟩, rfl⟩)
  rw [aeval_rename, ← aeval_map_algebraMap ℚ]
  intro h0
  have h1 : MvPolynomial.map (algebraMap ℤ ℚ) b' = 0 := by
    apply hind
    rw [map_zero]
    exact h0
  have h2 : b' = 0 := by
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [h1, map_zero]
  exact corollary_Q (by rw [h2, map_zero])

theorem transcendental_element_transcendence_and_valuation_bounds (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (w : Fin 10) (hw : w.val + 1 = z)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1)) :
    Transcendental (adjoin_intermediate_field_strict z η) (η w) := by
  have h := hind.transcendental_adjoin (s := {i | i.1.val + 1 < z}) (i := ⟨w, by omega⟩)
    (by simp [hw])
  have h_zero_locus_prop : ((fun i : {i : Fin 10 // i.val < z} => η i.1) '' {i | i.1.val + 1 < z}) =
      η '' {i : Fin 10 | i.val + 1 < z} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.1, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by simp at hi; omega⟩, hi, rfl⟩
  rw [h_zero_locus_prop] at h
  exact (IntermediateField.transcendental_adjoin_iff).mpr h

theorem adjoin_restricts_to_base (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (adjoin_intermediate_field_strict z η) {η w}).restrictScalars ℚ = adjoin_intermediate_field_field_extension_existence_3 z η := by
  unfold adjoin_intermediate_field_strict
  refine (IntermediateField.adjoin_adjoin_left (F := ℚ) (S := η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  unfold adjoin_intermediate_field_field_extension_existence_3
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, fin_lt_set_10]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val + 1 < z
    · exact Or.inl ⟨i, h, rfl⟩
    · right
      have : i = w := Fin.ext (by omega)
      rw [this]

theorem adjoin_finrank_eq (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (w : Fin 10) (hw : w.val + 1 = z) :
    Module.finrank (IntermediateField.adjoin (adjoin_intermediate_field_strict z η) {η w}) slash_automatic_continuation_factor =
      Module.finrank (adjoin_intermediate_field_field_extension_existence_3 z η) slash_automatic_continuation_factor := by
  rw [← adjoin_restricts_to_base z η w hw]
  rfl

end sum_index_type

end transcendence_and_valuation_bounds


open MvPolynomial elliptic_torsion_conjecture.G transcendence_and_valuation_bounds in
theorem polynomial_decomposition_to_algebraic_dependence (h5 : polynomial_decomposition_existence_field_extension_existence_3) : algebraic_dependence_existence := by
  classical
  intro F _ _ slash_automatic_continuation_factor _ _ z δ γ β ξ m η v hz hδ hγ hβ distance_triangle_ineq hgen h_forall_k_j norm_sq_le_bound cons_le_sum_pairs
  obtain ⟨b, ⟨choice_I2_lower_bound, hi1⟩, hb, A, -, hrel⟩ := h5 z δ γ β m 1 v hz hδ hγ hβ distance_triangle_ineq (by simp) h_forall_k_j
    (le_trans elliptic_curve_lattice_period.nat_abs_sum_one_le (Nat.one_le_two_pow)) norm_sq_le_bound
  have hex : ∃ n, ∃ h : n < height_bound_definition δ + 1, b ⟨n, h⟩ ≠ 0 := ⟨choice_I2_lower_bound, choice_I2_lower_bound.2, hi1⟩
  obtain ⟨find_spec_2, h_find_spec_3⟩ := Nat.find_spec hex
  have ideal_restriction_norm_bound : ∀ n (h : n < height_bound_definition δ + 1), n < Nat.find hex → b ⟨n, h⟩ = 0 := fun n h hn => by
    by_contra hc
    exact Nat.find_min hex hn ⟨h, hc⟩
  let bN : ℕ → MvPolynomial (Fin 10) ℤ := fun n => if h : n < height_bound_definition δ + 1 then b ⟨n, h⟩ else 0
  let x := aeval η v
  let c : ℕ → slash_automatic_continuation_factor := fun n => aeval η (bN n)
  refine ⟨fun i => bN (i.val + Nat.find hex), ?_, ?_, ?_⟩
  · simp only [bN, Fin.val_zero, zero_add, dif_pos find_spec_2]
    exact h_find_spec_3
  · intro i
    by_cases h : i.val + Nat.find hex < height_bound_definition δ + 1
    · simp only [bN, dif_pos h]; exact hb _
    · simp only [bN, dif_neg h]
      refine ⟨by simp, by simp, fun mon => by simp⟩
  · have hS : ∑ n ∈ Finset.range (height_bound_definition δ + 1), c n * x ^ n = 0 := by
      have h1 := congrArg (aeval η) hrel
      rw [map_sum, map_sum] at h1
      simp only [map_mul, map_pow, one_pow, mul_one] at h1
      have hR : ∑ j ∈ fin_ge_suffix z, aeval η (A j) * aeval η (m j) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          rw [hgen.2.2.2.1 j (Finset.mem_filter.mp hj).2, mul_zero])
      rw [hR] at h1
      rw [← h1, ← Fin.sum_univ_eq_sum_range (fun n => c n * x ^ n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c, bN, x, dif_pos i.2, Fin.eta]
    have low_bound_apply : ∑ n ∈ Finset.range (Nat.find hex), c n * x ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have hn' := Finset.mem_range.mp hn
        simp only [c, bN, dif_pos (show n < height_bound_definition δ + 1 by omega), ideal_restriction_norm_bound n (by omega) hn', map_zero,
          zero_mul]
    have h_pow_bound_10 : ∑ n ∈ Finset.range (Nat.find hex),
        c (height_bound_definition δ + 1 + n) * x ^ (height_bound_definition δ + 1 + n) = 0 :=
      Finset.sum_eq_zero fun n _ => by
        simp only [c, bN, dif_neg (show ¬ (height_bound_definition δ + 1 + n < height_bound_definition δ + 1) by omega), map_zero,
          zero_mul]
    have s1 := Finset.sum_range_add (fun n => c n * x ^ n) (Nat.find hex) (height_bound_definition δ + 1)
    have s2 := Finset.sum_range_add (fun n => c n * x ^ n) (height_bound_definition δ + 1) (Nat.find hex)
    rw [add_comm (Nat.find hex) (height_bound_definition δ + 1)] at s1
    have hT : ∑ n ∈ Finset.range (height_bound_definition δ + 1),
        c (Nat.find hex + n) * x ^ (Nat.find hex + n) = 0 := by
      linear_combination s2 - s1 - low_bound_apply + hS + h_pow_bound_10
    have phi_preserves_sum_condition : x ^ Nat.find hex *
        ∑ n ∈ Finset.range (height_bound_definition δ + 1), c (n + Nat.find hex) * x ^ n = 0 := by
      rw [Finset.mul_sum, ← hT]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [add_comm (Nat.find hex) n, pow_add]
      ring
    have bounded_rational_projection_from_linear_map := (mul_eq_zero.mp phi_preserves_sum_condition).resolve_left (pow_ne_zero _ cons_le_sum_pairs)
    rw [← bounded_rational_projection_from_linear_map, ← Fin.sum_univ_eq_sum_range (fun n => c (n + Nat.find hex) * x ^ n)]

open MvPolynomial elliptic_torsion_conjecture.G transcendence_and_valuation_bounds in
theorem algebraic_dependence_to_valuation_bound (h5 : algebraic_dependence_existence) : valuation_bound_on_evaluation_field_extension_existence_3 := by
  classical
  intro F _ _ slash_automatic_continuation_factor _ _ z δ γ ξ m η v w hw hδ hγ distance_triangle_ineq hgen h_forall_k_j cons_le_sum_pairs nu π h_selector_def
  have hz : z ≤ 10 := by have := w.2; omega
  obtain ⟨b, corollary_Q, hb, hsum⟩ := h5 F slash_automatic_continuation_factor z δ γ (mv_coeff_sum v + 1) ξ m η v hz hδ hγ (by omega) distance_triangle_ineq hgen
    h_forall_k_j (le_of_lt (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))) cons_le_sum_pairs
  set x := aeval η v with hx
  by_cases hneg : nu x ≤ 0
  · exact le_trans hneg (by exact_mod_cast (Nat.zero_le _))
  have hpos : 0 ≤ nu x := le_of_lt (not_le.mp hneg)
  have : CharZero (adjoin_intermediate_field_strict z η) := char_zero_of z η
  have pred_trace := transcendental_element_transcendence_and_valuation_bounds z η w hw hgen.2.1
  have hfr := adjoin_finrank_eq z η w hw
  have : FiniteDimensional (IntermediateField.adjoin (adjoin_intermediate_field_strict z η) {η w}) slash_automatic_continuation_factor := by
    have := hgen.2.2.2.2.1
    exact Module.finite_of_finrank_pos (by rw [hfr]; exact Module.finrank_pos)
  have hrep : ∀ i, Polynomial.aeval (η w) (aeval (polynomial_element_construction z η w) (b i)) = aeval η (b i) :=
    fun i => aeval_substitution_commutes_transcendence_and_valuation_bounds z η w hw (b i) (hb i).1
  have hA : nu x ≤ nu (aeval η (b 0)) := by
    rw [Fin.sum_univ_succ] at hsum
    have h0 : aeval η (b 0) = -∑ i : Fin (height_bound_definition δ), aeval η (b i.succ) * x ^ (i.succ : ℕ) := by
      rw [eq_neg_iff_add_eq_zero, ← hsum]
      simp
    rw [h0, nu.map_neg]
    refine nu.map_le_sum fun i _ => ?_
    rw [nu.map_mul, nu.map_pow, ← hrep]
    refine le_trans ?_ (le_add_of_nonneg_left (valuation_nonneg_on_polynomial_eval_additive_valuation_integer h_selector_def _))
    rw [Fin.val_succ, succ_nsmul]
    exact le_add_of_nonneg_left (nsmul_nonneg hpos _)
  have kernel_nonzero : aeval η (b 0) ≠ 0 := alg_indep_nonvanishing_integral_closure_bound z η hgen.2.1 (b 0) (hb 0).1 corollary_Q
  have rational_in_zmultiples_implies_zero : aeval (polynomial_element_construction z η w) (b 0) ≠ 0 := by
    intro h; apply kernel_nonzero; rw [← hrep, h, map_zero]
  have hB := valuation_bounded_by_degree_times_rank pred_trace h_selector_def _ rational_in_zmultiples_implies_zero
  rw [hrep] at hB
  refine le_trans hA (le_trans hB ?_)
  rw [WithTop.coe_le_coe, Nat.cast_le, hfr]
  have hd : (aeval (polynomial_element_construction z η w) (b 0)).natDegree ≤ δ ^ 14 * γ :=
    le_trans (substitution_poly_degree_bound z η w _) (hb 0).2.1
  have hr : Module.finrank (adjoin_intermediate_field_field_extension_existence_3 z η) slash_automatic_continuation_factor ≤ δ ^ 10 := hgen.2.2.2.2.2.1
  calc (aeval (polynomial_element_construction z η w) (b 0)).natDegree * Module.finrank (adjoin_intermediate_field_field_extension_existence_3 z η) slash_automatic_continuation_factor
      ≤ δ ^ 14 * γ * δ ^ 10 := Nat.mul_le_mul hd hr
    _ = δ ^ 24 * γ := by ring

end elliptic_torsion_conjecture.E
