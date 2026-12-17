import Mathlib
import Proofs.derivation_extension_norms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Polynomial

namespace elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations

open scoped IntermediateField.algebraAdjoinAdjoin

section section_start_33

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem valuation_nonneg_on_residue_field (v : AddValuation K (WithTop ℤ))
    (boolean_component_weight : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (c : κ) : 0 ≤ v (algebraMap κ K c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [boolean_component_weight c hc]

theorem valuation_nonneg_on_polynomial_eval_valuation_nonnegativity_and_derivations (v : AddValuation K (WithTop ℤ)) (s : K)
    (boolean_component_weight : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (hs : 0 ≤ v s) (p : κ[X]) :
    0 ≤ v (aeval s p) := by
  rw [aeval_eq_sum_range]
  refine AddValuation.map_le_sum v (fun i _ => ?_)
  rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow]
  exact add_nonneg (valuation_nonneg_on_residue_field v boolean_component_weight _) (nsmul_nonneg hs _)

theorem valuation_nonneg_on_adjoin_valuation_nonnegativity_and_derivations (v : AddValuation K (WithTop ℤ)) (s : K)
    (boolean_component_weight : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (hs : 0 ≤ v s) {x : K}
    (hx : x ∈ Algebra.adjoin κ {s}) : 0 ≤ v x := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp hx
  exact valuation_nonneg_on_polynomial_eval_valuation_nonnegativity_and_derivations v s boolean_component_weight hs p

theorem valuation_nonneg_on_integral_elements (v : AddValuation K (WithTop ℤ)) (R : Subalgebra κ K)
    (hR : ∀ x ∈ R, 0 ≤ v x) {x : K} (hx : IsIntegral R x) : 0 ≤ v x := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨p, pm_intertwining, hp⟩ := hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hneg
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx0)
  have transition_matrix_existence : k < 0 := by rw [← hk] at hneg; exact_mod_cast hneg
  have hsplit := pm_intertwining.as_sum
  rw [hsplit, eval₂_add, eval₂_X_pow, eval₂_finsetSum] at hp
  have heq : v (x ^ p.natDegree) = ((p.natDegree * k : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, ← hk, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hlt : v (x ^ p.natDegree) < v (∑ i ∈ Finset.range p.natDegree,
      eval₂ (algebraMap R K) x (C (p.coeff i) * X ^ i)) := by
    rw [heq]
    apply AddValuation.map_lt_sum v WithTop.coe_ne_top
    intro i hi
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, AddValuation.map_mul, AddValuation.map_pow, ← hk]
    have h1 : 0 ≤ v (algebraMap R K (p.coeff i)) := hR _ (p.coeff i).2
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    have h2 : ((p.natDegree * k : ℤ) : WithTop ℤ) < i • (k : WithTop ℤ) := by
      rw [← WithTop.coe_nsmul, nsmul_eq_mul]
      have : (i : ℤ) < p.natDegree := by exact_mod_cast hi'
      exact_mod_cast (by nlinarith : (p.natDegree : ℤ) * k < i * k)
    calc _ < i • (k : WithTop ℤ) := h2
      _ ≤ _ := le_add_of_nonneg_left h1
  have := AddValuation.map_add_eq_of_lt_left v hlt
  rw [hp, AddValuation.map_zero, heq] at this
  exact WithTop.coe_ne_top this.symm

def positive_valuation_ideal_valuation_nonnegativity_and_derivations {R : Type} [CommRing R] [Algebra R K] (v : AddValuation K (WithTop ℤ))
    (B : Subalgebra R K) (hB : ∀ x ∈ B, 0 ≤ v x) : Ideal B where
  carrier := {b | 0 < v (b : K)}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, Subalgebra.coe_add] at *
    exact lt_of_lt_of_le (lt_min ha hb) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' := fun c b hb => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul] at *
    rw [v.map_mul]
    exact lt_of_lt_of_le hb (le_add_of_nonneg_left (hB _ c.2))

theorem positive_valuation_ideal_is_prime {R : Type} [CommRing R] [Algebra R K] (v : AddValuation K (WithTop ℤ))
    (B : Subalgebra R K) (hB : ∀ x ∈ B, 0 ≤ v x) : (positive_valuation_ideal_valuation_nonnegativity_and_derivations v B hB).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one]
    show ¬ (0 < v ((1 : B) : K))
    simp
  mem_or_mem' := fun {a b} hab => by
    change 0 < v ((a * b : B) : K) at hab
    change 0 < v (a : K) ∨ 0 < v (b : K)
    rw [Subalgebra.coe_mul, v.map_mul] at hab
    by_contra h
    push_neg at h
    have ha := le_antisymm h.1 (hB _ a.2)
    have hb := le_antisymm h.2 (hB _ b.2)
    rw [ha, hb] at hab
    simp at hab

end section_start_33

section Loc

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]


theorem unit_avoidance_subset (A : Subalgebra κ K) [IsDedekindDomain (integralClosure A K)]
    [IsFractionRing (integralClosure A K) K] (v : AddValuation K (WithTop ℤ))
    (hA : ∀ x ∈ A, 0 ≤ v x) (t : K) (ht : IsIntegral A t) (height_of_finite_family_nonneg : t ≠ 0) (main_hypothesis_bundle_instance : 0 < v t)
    (f : K) (hf : 0 ≤ v f) :
    ∃ u x : K, IsIntegral A u ∧ IsIntegral A x ∧ v u = 0 ∧ f * u = x := by
  set B := integralClosure A K with b_def
  have hB : ∀ x ∈ B, 0 ≤ v x := fun x hx => valuation_nonneg_on_integral_elements v A hA hx
  let q := positive_valuation_ideal_valuation_nonnegativity_and_derivations v B hB
  haveI hq : q.IsPrime := positive_valuation_ideal_is_prime v B hB
  have zero_character_bounded_denominator : q ≠ ⊥ := by
    intro h
    have hmem : (⟨t, ht⟩ : B) ∈ q := main_hypothesis_bundle_instance
    rw [h, Ideal.mem_bot] at hmem
    exact height_of_finite_family_nonneg (congrArg Subtype.val hmem)
  haveI : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B zero_character_bounded_denominator _
  have hunit : ∀ y : q.primeCompl, IsUnit (algebraMap B K y) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    intro h0
    apply y.2
    have hy0 : (y : B) = 0 := by
      apply Subtype.ext
      simpa using h0
    rw [hy0]
    exact q.zero_mem
  let φ : Localization.AtPrime q →+* K := IsLocalization.lift hunit
  have hφ : ∀ b : B, φ (algebraMap B _ b) = (b : K) := fun b => IsLocalization.lift_eq hunit b
  have hrep : ∀ c : Localization.AtPrime q, ∃ x : B, ∃ u : B, u ∉ q ∧ φ c * (u : K) = x := by
    intro c
    obtain ⟨⟨x, u⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    refine ⟨x, u, u.2, ?_⟩
    have h := congrArg φ (IsLocalization.mk'_spec (Localization.AtPrime q) x u)
    rwa [map_mul, hφ, hφ] at h
  have cons_le_sum_pairs : ∀ u : B, u ∉ q → v (u : K) = 0 := fun u hu =>
    le_antisymm (not_lt.mp hu) (hB _ u.2)
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) f
  have hy0 : (y : K) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hy (Subtype.ext h0)
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap B (Localization.AtPrime q) x)
    (algebraMap B (Localization.AtPrime q) y)
  · have hc' := congrArg φ hc
    rw [map_mul, hφ, hφ] at hc'
    obtain ⟨x', u', hu', hx'⟩ := hrep c
    have hx0 : (x : K) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc'
      exact hy0 hc'.symm
    have hφc : φ c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc'
      exact hy0 hc'.symm
    have key : algebraMap B K x / algebraMap B K y * (x' : K) = u' := by
      show (x : K) / y * x' = u'
      rw [← hx', ← hc']
      field_simp
    by_cases h_x_in_q : x' ∈ q
    · exfalso
      have h1 : (0 : WithTop ℤ) < v (x' : K) := h_x_in_q
      have h2 := congrArg v key
      rw [v.map_mul, cons_le_sum_pairs u' hu'] at h2
      have h3 : v (x' : K) ≤ v (algebraMap B K x / algebraMap B K y) + v (x' : K) :=
        le_add_of_nonneg_left hf
      rw [h2] at h3
      exact absurd (lt_of_lt_of_le h1 h3) (lt_irrefl _)
    · exact ⟨x', u', x'.2, u'.2,
        cons_le_sum_pairs x' h_x_in_q, key⟩
  · have hc' := congrArg φ hc
    rw [map_mul, hφ, hφ] at hc'
    obtain ⟨x', u', hu', hx'⟩ := hrep c
    refine ⟨u', x', u'.2, x'.2,
      cons_le_sum_pairs u' hu', ?_⟩
    show (x : K) / y * u' = x'
    rw [← hx', ← hc']
    field_simp

end Loc


section sec_name_2

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem withtop_int_add_eq_zero_iff (a : WithTop ℤ) (k : ℤ) (h : a + (k : WithTop ℤ) = 0) :
    a = ((-k : ℤ) : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => simp at h
  | coe a =>
    have h' : a + k = 0 := by exact_mod_cast h
    have : a = -k := by omega
    rw [this]

theorem derivation_polynomial_valuation_bound (v : AddValuation K (WithTop ℤ)) (D : Derivation ℤ K K) (μ : WithTop ℤ)
    (hc : ∀ c : κ, μ ≤ v (D (algebraMap κ K c))) {b : K} (hb : 0 ≤ v b) (G : κ[X]) :
    μ ≤ v (D (aeval b G) - aeval b (derivative G) * D b) := by
  induction G using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have e : D (aeval b (P + Q)) - aeval b (derivative (P + Q)) * D b =
        (D (aeval b P) - aeval b (derivative P) * D b) +
          (D (aeval b Q) - aeval b (derivative Q) * D b) := by
      simp only [map_add]
      ring
    rw [e]
    exact v.map_le_add hP hQ
  | monomial n c =>
    have e : D (aeval b (monomial n c)) - aeval b (derivative (monomial n c)) * D b =
        b ^ n * D (algebraMap κ K c) := by
      rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      ring
    rw [e, v.map_mul, v.map_pow]
    exact le_trans (hc c) (le_add_of_nonneg_left (nsmul_nonneg hb n))

theorem derivation_vanishes_if_nonneg_kernel (v : AddValuation K (WithTop ℤ)) (D : Derivation ℤ K K)
    (h : ∀ b, 0 ≤ v b → D b = 0) : D = 0 := by
  ext f
  by_cases hf : 0 ≤ v f
  · simpa using h f hf
  · push_neg at hf
    have rational_in_zmultiples_implies_zero : f ≠ 0 := by
      rintro rfl
      simp at hf
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr rational_in_zmultiples_implies_zero)
    have transition_matrix_existence : k < 0 := by
      rw [← hk] at hf
      exact_mod_cast hf
    have hfi : 0 ≤ v f⁻¹ := by
      have e : v f⁻¹ + (k : WithTop ℤ) = 0 := by
        rw [hk, ← v.map_mul, inv_mul_cancel₀ rational_in_zmultiples_implies_zero, v.map_one]
      rw [withtop_int_add_eq_zero_iff _ _ e]
      exact_mod_cast (by omega : (0 : ℤ) ≤ -k)
    have e := Derivation.leibniz_inv D f⁻¹
    rw [inv_inv, h _ hfi, smul_zero] at e
    simpa using e

theorem subalgebra_element_is_integral_valuation_nonnegativity_and_derivations (A : Subalgebra κ K) {z : K} (hz : z ∈ A) : IsIntegral A z := by
  have := isIntegral_algebraMap (R := A) (A := K) (x := ⟨z, hz⟩)
  simpa using this

theorem bound (A : Subalgebra κ K) [IsDedekindDomain (integralClosure A K)]
    [IsFractionRing (integralClosure A K) K] [Module.Finite A (integralClosure A K)]
    (v : AddValuation K (WithTop ℤ)) (hA : ∀ x ∈ A, 0 ≤ v x)
    (hmul : ∀ T : Finset K, ∃ y : A, y ≠ 0 ∧ ∀ x ∈ T, IsIntegral A ((y : K) * x))
    (t : K) (ht : IsIntegral A t) (height_of_finite_family_nonneg : t ≠ 0) (main_hypothesis_bundle_instance : 0 < v t)
    (d : Derivation ℤ K K) (c : K)
    (hd : ∀ a ∈ A, ∃ a1 ∈ A, ∃ a2 ∈ A, d a = a1 + a2 * c) :
    ∃ a0 : K, a0 ≠ 0 ∧ ∀ b : K, 0 ≤ v b → 0 ≤ v (a0 * d b) := by
  classical
  set B := integralClosure A K with b_def
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  obtain ⟨y, hy0, hy⟩ := hmul (insert c (S.image fun g : B => d (g : K)))
  have hyI : IsIntegral A (y : K) := subalgebra_element_is_integral_valuation_nonnegativity_and_derivations A y.2
  have h_is_integral_20 : IsIntegral A ((y : K) * c) := hy _ (Finset.mem_insert_self _ _)
  have key : ∀ b : B, IsIntegral A ((y : K) * d b) := by
    intro b
    have hb : b ∈ Submodule.span A (S : Set B) := hS ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem g hg => exact hy _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg))
    | zero => simpa using (isIntegral_zero : IsIntegral A (0 : K))
    | add x z _ _ hx hz =>
      have e : ((x + z : B) : K) = (x : K) + z := rfl
      rw [e, map_add, mul_add]
      exact hx.add hz
    | smul a x _ hx =>
      obtain ⟨a1, imaginary_part_inequality, a2, main_implication_one_holds_number_theoretic_transfer, he⟩ := hd a a.2
      have hxB : IsIntegral A (x : K) := x.2
      have e : ((a • x : B) : K) = (a : K) * x := by
        rw [Algebra.smul_def]
        rfl
      rw [e, Derivation.leibniz, he]
      have e2 : (y : K) * ((a : K) • d x + (x : K) • (a1 + a2 * c)) =
          (a : K) * ((y : K) * d x) + x * ((y : K) * a1 + a2 * ((y : K) * c)) := by
        simp only [smul_eq_mul]
        ring
      rw [e2]
      exact ((subalgebra_element_is_integral_valuation_nonnegativity_and_derivations A a.2).mul hx).add
        (hxB.mul ((hyI.mul (subalgebra_element_is_integral_valuation_nonnegativity_and_derivations A imaginary_part_inequality)).add ((subalgebra_element_is_integral_valuation_nonnegativity_and_derivations A main_implication_one_holds_number_theoretic_transfer).mul h_is_integral_20)))
  refine ⟨y, fun h => hy0 (Subtype.ext h), fun b hb => ?_⟩
  obtain ⟨u, x, hu, hx, hvu, hbu⟩ := unit_avoidance_subset A v hA t ht height_of_finite_family_nonneg main_hypothesis_bundle_instance b hb
  have hB : ∀ z : K, IsIntegral A z → 0 ≤ v z := fun z hz => valuation_nonneg_on_integral_elements v A hA hz
  have h1 := key ⟨x, hx⟩
  have h2 := key ⟨u, hu⟩
  simp only at h1 h2
  have e : (y : K) * d b * u = (y : K) * d x - b * ((y : K) * d u) := by
    rw [← hbu, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have h3 : 0 ≤ v ((y : K) * d b * u) := by
    rw [e]
    exact v.map_le_sub (hB _ h1) (by rw [v.map_mul]; exact add_nonneg hb (hB _ h2))
  rwa [v.map_mul, hvu, add_zero] at h3

end sec_name_2

section h_section_4

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem withtop_int_subtraction (x : WithTop ℤ) (a b : ℤ) (h : x + (b : WithTop ℤ) = a) :
    x = ((a - b : ℤ) : WithTop ℤ) := by
  induction x using WithTop.recTopCoe with
  | top => simp at h
  | coe x =>
    have h' : x + b = a := by exact_mod_cast h
    have : x = a - b := by omega
    rw [this]

theorem val_finite_eq_eval (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) : ∃ k : ℤ, v x = k := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  exact ⟨k, hk.symm⟩

theorem valuation_of_quotient_valuation_nonnegativity_and_derivations (v : AddValuation K (WithTop ℤ)) {z w : K} {a b : ℤ} (hz : v z = a)
    (hw : v w = b) (hw0 : w ≠ 0) : v (z / w) = ((a - b : ℤ) : WithTop ℤ) := by
  apply withtop_int_subtraction
  rw [← hw, ← v.map_mul, div_mul_cancel₀ _ hw0, hz]

theorem valuation_value_in_finite_extension (F : IntermediateField κ K) [FiniteDimensional F K]
    (v : AddValuation K (WithTop ℤ)) (π : K) (hπ : v π = 1) :
    ∃ y : F, ∃ k : ℕ, 1 ≤ k ∧ k ≤ Module.finrank F K ∧ v (y : K) = ((k : ℤ) : WithTop ℤ) := by
  classical
  set n := Module.finrank F K
  let w : Fin (n + 1) → K := fun i => π ^ (i : ℕ)
  have not_lin_indep : ¬ LinearIndependent F w := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    exact absurd this (lt_irrefl _)
  obtain ⟨g, hg, i_two_ge_one, hi1⟩ := Fintype.not_linearIndependent_iff.mp not_lin_indep
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    simp at hπ
  let τ : Fin (n + 1) → K := fun i => (g i : K) * π ^ (i : ℕ)
  have hsum : ∑ i, τ i = 0 := by
    simpa [w, τ, Algebra.smul_def] using hg
  have h_val_eq_shift : ∀ i, v (τ i) = v (g i : K) + (((i : ℕ) : ℤ) : WithTop ℤ) := by
    intro i
    simp only [τ]
    rw [v.map_mul, v.map_pow, hπ]
    congr 1
    rw [← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
  have g_nonzero_tau : ∀ i, g i ≠ 0 → τ i ≠ 0 := by
    intro i hi
    exact mul_ne_zero (by exact_mod_cast hi) (pow_ne_zero _ pi_ne_zero_2)
  let T := Finset.univ.filter fun i => g i ≠ 0
  obtain ⟨i0, h_min_image_3, exists_orthogonal_nilpotent_element⟩ := T.exists_min_image (fun i => v (τ i)) ⟨i_two_ge_one, by simp [T, hi1]⟩
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : g i0 ≠ 0 := (Finset.mem_filter.mp h_min_image_3).2
  have htwo : ∃ j, j ≠ i0 ∧ g j ≠ 0 ∧ v (τ j) = v (τ i0) := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∀ j ∈ Finset.univ.erase i0, v (τ i0) < v (τ j) := by
      intro j hj
      have hj0 := Finset.ne_of_mem_erase hj
      by_cases h_gj_eq_zero : g j = 0
      · have : τ j = 0 := by simp [τ, h_gj_eq_zero]
        rw [this, v.map_zero]
        exact lt_top_iff_ne_top.mpr ((AddValuation.ne_top_iff v).mpr (g_nonzero_tau i0 kernel_preservation_bounded_height_polynomials_and_eigenform_existence))
      · exact lt_of_le_of_ne (exists_orthogonal_nilpotent_element j (by simp [T, h_gj_eq_zero])) (hcon j hj0 h_gj_eq_zero).symm
    have h_prod_bound := v.map_lt_sum ((AddValuation.ne_top_iff v).mpr (g_nonzero_tau i0 kernel_preservation_bounded_height_polynomials_and_eigenform_existence)) hlt
    have e := v.map_add_eq_of_lt_left h_prod_bound
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i0), hsum, v.map_zero] at e
    exact (AddValuation.ne_top_iff v).mpr (g_nonzero_tau i0 kernel_preservation_bounded_height_polynomials_and_eigenform_existence) e.symm
  obtain ⟨j, hji, hj0, index_bound⟩ := htwo
  obtain ⟨a, ha⟩ := val_finite_eq_eval v (show (g i0 : K) ≠ 0 by exact_mod_cast kernel_preservation_bounded_height_polynomials_and_eigenform_existence)
  obtain ⟨b, hb⟩ := val_finite_eq_eval v (show (g j : K) ≠ 0 by exact_mod_cast hj0)
  rw [h_val_eq_shift, h_val_eq_shift, ha, hb] at index_bound
  have hab : b + ((j : ℕ) : ℤ) = a + ((i0 : ℕ) : ℤ) := by exact_mod_cast index_bound
  have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
  have opaque_X_property_from_group_data : (i0 : ℕ) ≤ n := Nat.lt_succ_iff.mp i0.2
  have kernel_nonzero : (j : ℕ) ≠ (i0 : ℕ) := fun h => hji (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne kernel_nonzero with h | h
  · refine ⟨g j / g i0, (i0 : ℕ) - j, by omega, by omega, ?_⟩
    rw [IntermediateField.coe_div, valuation_of_quotient_valuation_nonnegativity_and_derivations v hb ha (by exact_mod_cast kernel_preservation_bounded_height_polynomials_and_eigenform_existence)]
    congr 1
    omega
  · refine ⟨g i0 / g j, (j : ℕ) - i0, by omega, by omega, ?_⟩
    rw [IntermediateField.coe_div, valuation_of_quotient_valuation_nonnegativity_and_derivations v ha hb (by exact_mod_cast hj0)]
    congr 1
    omega

theorem transcendental_polynomial_valuation_realization (s : K) (hs : Transcendental κ s) (v : AddValuation K (WithTop ℤ))
    (boolean_component_weight : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (hs0 : 0 ≤ v s)
    (y : K) (hy : y ∈ IntermediateField.adjoin κ {s}) (k : ℤ) (hk : 0 < k)
    (hvy : v y = k) : ∃ p : κ[X], v (aeval s p) = k := by
  classical
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff κ y).mp hy
  have kernel_nonzero : ∀ P : κ[X], P ≠ 0 → aeval s P ≠ 0 := fun P hP h => hs ⟨P, hP, h⟩
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hvy
  have hG : gcd r q ≠ 0 := gcd_ne_zero_of_right hq
  have hr : r = gcd r q * (r / gcd r q) :=
    (EuclideanDomain.mul_div_cancel' hG (gcd_dvd_left r q)).symm
  have hq' : q = gcd r q * (q / gcd r q) :=
    (EuclideanDomain.mul_div_cancel' hG (gcd_dvd_right r q)).symm
  have hcop : IsCoprime (r / gcd r q) (q / gcd r q) := isCoprime_div_gcd_div_gcd hq
  set r' := r / gcd r q
  set q' := q / gcd r q
  have q_ne_zero_4 : q' ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq'
    exact hq hq'
  have e : aeval s r / aeval s q = aeval s r' / aeval s q' := by
    have e1 : aeval s r = aeval s (gcd r q) * aeval s r' := by rw [← map_mul, ← hr]
    have e2 : aeval s q = aeval s (gcd r q) * aeval s q' := by rw [← map_mul, ← hq']
    rw [e1, e2, mul_div_mul_left _ _ (kernel_nonzero _ hG)]
  rw [e] at hvy
  obtain ⟨α, β, hαβ⟩ := hcop
  have h1 : aeval s α * aeval s r' + aeval s β * aeval s q' = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hαβ, map_one]
  have hsplit : v (aeval s r') = v (aeval s r' / aeval s q') + v (aeval s q') := by
    rw [← v.map_mul, div_mul_cancel₀ _ (kernel_nonzero _ q_ne_zero_4)]
  have h_v_zero : v (aeval s q') = 0 := by
    by_contra hne'
    have hpos : 0 < v (aeval s q') :=
      lt_of_le_of_ne (valuation_nonneg_on_polynomial_eval_valuation_nonnegativity_and_derivations v s boolean_component_weight hs0 q') (Ne.symm hne')
    have finrank_pos_6 : 0 < v (aeval s r') := by
      rw [hsplit, hvy]
      exact lt_of_lt_of_le hpos (le_add_of_nonneg_left (by exact_mod_cast hk.le))
    have h2 : (0 : WithTop ℤ) < v (aeval s α * aeval s r' + aeval s β * aeval s q') := by
      refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _)
      · rw [v.map_mul]
        exact lt_of_lt_of_le finrank_pos_6 (le_add_of_nonneg_left (valuation_nonneg_on_polynomial_eval_valuation_nonnegativity_and_derivations v s boolean_component_weight hs0 α))
      · rw [v.map_mul]
        exact lt_of_lt_of_le hpos (le_add_of_nonneg_left (valuation_nonneg_on_polynomial_eval_valuation_nonnegativity_and_derivations v s boolean_component_weight hs0 β))
    rw [h1, v.map_one] at h2
    exact lt_irrefl _ h2
  exact ⟨r', by rw [hsplit, hvy, h_v_zero, add_zero]⟩

end h_section_4

section section_main

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem adjoin_single_element_polynomial_rep (s : K) {z : K} (hz : z ∈ Algebra.adjoin κ {s}) :
    ∃ P : κ[X], aeval s P = z := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  exact (AlgHom.mem_range _).mp hz

theorem mod_natDegree_lt (P p : κ[X]) (hp : p.natDegree ≠ 0) :
    (P % p).natDegree < p.natDegree := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  by_cases h : P % p = 0
  · rw [h, natDegree_zero]
    exact Nat.pos_of_ne_zero hp
  · exact natDegree_lt_natDegree h (degree_mod_lt P hp0)

theorem exists_nonzero_poly_val_ge_one (s : K) (v : AddValuation K (WithTop ℤ))
    (boolean_component_weight : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (hs0 : 0 ≤ v s)
    [Module.Finite (Algebra.adjoin κ {s}) (integralClosure (Algebra.adjoin κ {s}) K)]
    (p : κ[X]) (hp1 : 1 ≤ v (aeval s p)) (hpdeg : p.natDegree ≠ 0)
    (x : K) (hx : IsIntegral (Algebra.adjoin κ {s}) x) :
    ∃ G : κ[X], G ≠ 0 ∧ 1 ≤ v (aeval x G) := by
  classical
  set A := Algebra.adjoin κ {s} with ha_def_2
  set B := integralClosure A K with b_def
  have hA : ∀ z ∈ A, 0 ≤ v z := fun z hz => valuation_nonneg_on_adjoin_valuation_nonnegativity_and_derivations v s boolean_component_weight hs0 hz
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  set m := p.natDegree
  let prefix_filter_set : Finset K := (Finset.range m ×ˢ S).image fun pair_relation_preserves_integrality => s ^ pair_relation_preserves_integrality.1 * (pair_relation_preserves_integrality.2 : K)
  let W : Submodule κ K := Submodule.span κ (prefix_filter_set : Set K)
  have element_decomposition : ∀ b : B, ∃ w ∈ W, ∃ z : K, 0 ≤ v z ∧ (b : K) = w + aeval s p * z := by
    intro b
    have hb : b ∈ Submodule.span A (S : Set B) := hS ▸ Submodule.mem_top
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hb
    have hP : ∀ g : B, ∃ P : κ[X], aeval s P = (f g : K) := by
      intro g
      exact adjoin_single_element_polynomial_rep s (f g).2
    choose P hP using hP
    refine ⟨∑ g ∈ S, aeval s (P g % p) * g, ?_, ∑ g ∈ S, aeval s (P g / p) * g, ?_, ?_⟩
    · refine Submodule.sum_mem _ (fun g hg => ?_)
      rw [aeval_eq_sum_range' (mod_natDegree_lt _ _ hpdeg), Finset.sum_mul]
      refine Submodule.sum_mem _ (fun i hi => ?_)
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [prefix_filter_set, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
      exact ⟨(i, g), ⟨hi, hg⟩, rfl⟩
    · refine v.map_le_sum (fun g _ => ?_)
      rw [v.map_mul]
      exact add_nonneg (valuation_nonneg_on_polynomial_eval_valuation_nonnegativity_and_derivations v s boolean_component_weight hs0 _) (valuation_nonneg_on_integral_elements v A hA g.2)
    · rw [← hf]
      have e : ((∑ g ∈ S, f g • g : B) : K) = ∑ g ∈ S, (f g : K) * g := by
        rw [AddSubmonoidClass.coe_finset_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Algebra.smul_def]
        rfl
      rw [e]
      have e2 : ∀ g, (f g : K) = aeval s (P g % p) + aeval s p * aeval s (P g / p) := by
        intro g
        rw [← hP g, ← map_mul, ← map_add, add_comm, EuclideanDomain.div_add_mod]
      simp only [e2, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  set N := Module.finrank κ W
  have house_pow_le_pow_house : ∀ l : ℕ, IsIntegral A (x ^ l) := fun l => hx.pow l
  choose w hz_2 z hz hxz using fun l : Fin (N + 1) => element_decomposition ⟨x ^ (l : ℕ), house_pow_le_pow_house l⟩
  let index_map_apply : Fin (N + 1) → W := fun l => ⟨w l, hz_2 l⟩
  have not_lin_indep : ¬ LinearIndependent κ index_map_apply := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    exact absurd this (lt_irrefl _)
  obtain ⟨c, hc, p_adic_prime_nonzero, h_last_bound_4⟩ := Fintype.not_linearIndependent_iff.mp not_lin_indep
  have hc' : ∑ l, algebraMap κ K (c l) * w l = 0 := by
    have := congrArg Subtype.val hc
    simpa [index_map_apply, Algebra.smul_def] using this
  refine ⟨∑ l, C (c l) * X ^ (l : ℕ), ?_, ?_⟩
  · intro h0
    apply h_last_bound_4
    have := congrArg (fun G => coeff G (p_adic_prime_nonzero : ℕ)) h0
    simp only [finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single p_adic_prime_nonzero] at this
    · simpa using this
    · intro b _ hb
      rw [if_neg]
      exact fun h => hb (Fin.ext h.symm)
    · simp
  · have e : aeval x (∑ l, C (c l) * X ^ (l : ℕ)) =
        aeval s p * ∑ l, algebraMap κ K (c l) * z l := by
      simp only [map_sum, map_mul, aeval_C, aeval_X_pow]
      have hx' : ∀ l : Fin (N + 1), x ^ (l : ℕ) = w l + aeval s p * z l := fun l => hxz l
      simp only [hx', mul_add, Finset.sum_add_distrib]
      rw [hc', zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [e, v.map_mul]
    refine le_trans hp1 (le_add_of_nonneg_right ?_)
    refine v.map_le_sum (fun l _ => ?_)
    rw [v.map_mul]
    exact add_nonneg (valuation_nonneg_on_residue_field v boolean_component_weight _) (hz l)

theorem withtop_int_lt_one_implies_zero (a : WithTop ℤ) (h0 : 0 ≤ a) (h1 : a < 1) : a = 0 := by
  induction a using WithTop.recTopCoe with
  | top => simp at h1
  | coe k =>
    have k_nonneg : (0 : ℤ) ≤ k := by exact_mod_cast h0
    have h_coeff_eq_15 : k < 1 := by exact_mod_cast h1
    have : k = 0 := by omega
    rw [this]
    rfl

theorem exists_poly_val_ge_one_deriv_zero [CharZero κ] (v : AddValuation K (WithTop ℤ))
    (boolean_component_weight : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) {x : K} (hx0 : 0 ≤ v x)
    (hex : ∃ G : κ[X], G ≠ 0 ∧ 1 ≤ v (aeval x G)) :
    ∃ G : κ[X], 1 ≤ v (aeval x G) ∧ v (aeval x (derivative G)) = 0 := by
  classical
  have hP : ∃ m, ∃ G : κ[X], G ≠ 0 ∧ G.natDegree = m ∧ 1 ≤ v (aeval x G) := by
    obtain ⟨G, hG, h⟩ := hex
    exact ⟨_, G, hG, rfl, h⟩
  obtain ⟨G, h_min_spec, find_spec_prop, wronskian_valuation_bounds⟩ := Nat.find_spec hP
  refine ⟨G, wronskian_valuation_bounds, ?_⟩
  have total_coeff_degree : G.natDegree ≠ 0 := by
    intro h
    rw [natDegree_eq_zero] at h
    obtain ⟨c, rfl⟩ := h
    have hc : c ≠ 0 := by
      rintro rfl
      simp at h_min_spec
    rw [aeval_C, boolean_component_weight c hc] at wronskian_valuation_bounds
    exact absurd wronskian_valuation_bounds (by exact_mod_cast (by norm_num : ¬ ((1 : ℤ) ≤ 0)))
  have hD0 : derivative G ≠ 0 := fun h => total_coeff_degree (derivative_eq_zero.mp h)
  have hlt : (derivative G).natDegree < Nat.find hP := find_spec_prop ▸ natDegree_derivative_lt total_coeff_degree
  have hnot := Nat.find_min hP hlt
  push_neg at hnot
  exact withtop_int_lt_one_implies_zero _ (valuation_nonneg_on_polynomial_eval_valuation_nonnegativity_and_derivations v x boolean_component_weight hx0 _) (hnot _ hD0 rfl)

end section_main

section section_name_10

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem one_le_one_add_implies_nonneg (a : WithTop ℤ) (h : (1 : WithTop ℤ) ≤ 1 + a) : 0 ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => exact le_top
  | coe k =>
    have h' : (1 : ℤ) ≤ 1 + k := by exact_mod_cast h
    exact_mod_cast (by omega : (0 : ℤ) ≤ k)

theorem int_lt_withtop_succ_le (μ : ℤ) (a : WithTop ℤ) (h : (μ : WithTop ℤ) < a) :
    ((μ + 1 : ℤ) : WithTop ℤ) ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => exact le_top
  | coe k =>
    have h' : μ < k := by exact_mod_cast h
    exact_mod_cast (by omega : μ + 1 ≤ k)

theorem add_valuation_mul_lower_bound (v : AddValuation K (WithTop ℤ)) {x y : K} {a b : ℤ}
    (h1 : (a : WithTop ℤ) ≤ v x) (h2 : (b : WithTop ℤ) ≤ v y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ v (x * y) := by
  rw [v.map_mul, WithTop.coe_add]
  exact add_le_add h1 h2

theorem valuation_monotone_int (v : AddValuation K (WithTop ℤ)) {x : K} {a b : ℤ} (hab : a ≤ b)
    (h : (b : WithTop ℤ) ≤ v x) : (a : WithTop ℤ) ≤ v x :=
  le_trans (by exact_mod_cast hab) h

theorem val_map_pow (v : AddValuation K (WithTop ℤ)) {π : K} (hπ : v π = 1) (m : ℕ) :
    v (π ^ m) = ((m : ℤ) : WithTop ℤ) := by
  rw [v.map_pow, hπ, ← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]

theorem hensel_lemma_style (A : Subalgebra κ K) [IsDedekindDomain (integralClosure A K)]
    [IsFractionRing (integralClosure A K) K] (v : AddValuation K (WithTop ℤ))
    (hA : ∀ x ∈ A, 0 ≤ v x) (t : K) (ht : IsIntegral A t) (height_of_finite_family_nonneg : t ≠ 0) (main_hypothesis_bundle_instance : 0 < v t)
    (hres : ∀ x : K, IsIntegral A x →
      ∃ G : κ[X], 1 ≤ v (aeval x G) ∧ v (aeval x (derivative G)) = 0)
    (π : K) (hπ : v π = 1) (D : Derivation ℤ K K) (μ : ℤ)
    (h0 : ∀ b, 0 ≤ v b → (μ : WithTop ℤ) ≤ v (D b))
    (hc : ∀ c : κ, ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D (algebraMap κ K c)))
    (h_val_bound_4 : ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D π)) :
    ∀ b, 0 ≤ v b → ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D b) := by
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    simp at hπ
  have hint : ∀ x : K, IsIntegral A x → ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D x) := by
    intro x hx
    have hx0 := valuation_nonneg_on_integral_elements v A hA hx
    obtain ⟨G, wronskian_valuation_bounds, hG'⟩ := hres x hx
    have hg : aeval x G = π * (aeval x G / π) := by field_simp
    have hc0 : 0 ≤ v (aeval x G / π) := by
      apply one_le_one_add_implies_nonneg
      have e : v (aeval x G) = 1 + v (aeval x G / π) := by rw [← hπ, ← v.map_mul, ← hg]
      rw [← e]
      exact wronskian_valuation_bounds
    have h_valuation_bound_5 : ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D (aeval x G)) := by
      rw [hg, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine v.map_le_add ?_ ?_
      · have := add_valuation_mul_lower_bound v (a := 1) (b := μ) (by rw [hπ]; rfl) (h0 _ hc0)
        rwa [add_comm] at this
      · rw [v.map_mul]
        exact le_trans h_val_bound_4 (le_add_of_nonneg_left hc0)
    have coefficients_realizable_as_mvpolynomials := derivation_polynomial_valuation_bound v D _ hc hx0 G
    have H_product_rule : ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (aeval x (derivative G) * D x) := by
      have e : aeval x (derivative G) * D x =
          D (aeval x G) - (D (aeval x G) - aeval x (derivative G) * D x) := by ring
      rw [e]
      exact v.map_le_sub h_valuation_bound_5 coefficients_realizable_as_mvpolynomials
    rwa [v.map_mul, hG', zero_add] at H_product_rule
  intro b hb
  obtain ⟨u, x, hu, hx, hvu, hbu⟩ := unit_avoidance_subset A v hA t ht height_of_finite_family_nonneg main_hypothesis_bundle_instance b hb
  have e : D b * u = D x - b * D u := by
    rw [← hbu, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have h3 : ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D b * u) := by
    rw [e]
    refine v.map_le_sub (hint x hx) ?_
    rw [v.map_mul]
    exact le_trans (hint u hu) (le_add_of_nonneg_left hb)
  rwa [v.map_mul, hvu, add_zero] at h3

theorem chain_has_minimum (v : AddValuation K (WithTop ℤ)) (d : Derivation ℤ K K) (a0 : K)
    (ha0 : a0 ≠ 0) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ b, 0 ≤ v b → 0 ≤ v (a0 * d b)) (index_three : K) (corollary_Q : 0 ≤ v index_three)
    (moller_character_formula : d index_three ≠ 0) :
    ∃ bound_iterated : K, ∃ μ : ℤ, 0 ≤ v bound_iterated ∧ v (d bound_iterated) = (μ : WithTop ℤ) ∧
      ∀ b, 0 ≤ v b → (μ : WithTop ℤ) ≤ v (d b) := by
  obtain ⟨m, hm⟩ := val_finite_eq_eval v ha0
  have hP : ∃ z : ℤ, ∃ b, 0 ≤ v b ∧ v (d b) = z := by
    obtain ⟨z, hz⟩ := val_finite_eq_eval v moller_character_formula
    exact ⟨z, index_three, corollary_Q, hz⟩
  have hbdd : ∃ lb : ℤ, ∀ z : ℤ, (∃ b, 0 ≤ v b ∧ v (d b) = z) → lb ≤ z := by
    refine ⟨-m, fun z ⟨b, hb, hz⟩ => ?_⟩
    have h := homogeneous_poly_eval_bound_galois_valuation_analytic_structure b hb
    rw [v.map_mul, hm, hz] at h
    have h' : (0 : ℤ) ≤ m + z := by exact_mod_cast h
    omega
  obtain ⟨μ, ⟨bound_iterated, hb1, hμ⟩, exists_orthogonal_nilpotent_element⟩ := Int.exists_least_of_bdd hbdd hP
  refine ⟨bound_iterated, μ, hb1, hμ, fun b hb => ?_⟩
  by_cases hdb : d b = 0
  · rw [hdb, v.map_zero]
    exact le_top
  · obtain ⟨z, hz⟩ := val_finite_eq_eval v hdb
    rw [hz]
    exact_mod_cast exists_orthogonal_nilpotent_element z ⟨b, hb, hz⟩

theorem scaling (v : AddValuation K (WithTop ℤ)) (boolean_component_weight : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0)
    (d : Derivation ℤ K K) (π : K) (hπ : v π = 1) (lam : ℤ)
    (hO : ∀ b, 0 ≤ v b → (lam : WithTop ℤ) ≤ v (d b)) :
    ∀ f : K, ∀ a : ℤ, v f = a → ((a - 1 + lam : ℤ) : WithTop ℤ) ≤ v (d f) := by
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    simp at hπ
  have hnn : ∀ (f : K) (m : ℕ), v f = ((m : ℤ) : WithTop ℤ) →
      (((m : ℤ) - 1 + lam : ℤ) : WithTop ℤ) ≤ v (d f) := by
    intro f m hf
    have rational_in_zmultiples_implies_zero : f ≠ 0 := by
      rintro rfl
      simp at hf
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      refine valuation_monotone_int v (by omega) (hO f ?_)
      rw [hf]
      rfl
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hu : v (f / π ^ (m' + 1)) = 0 := by
      rw [valuation_of_quotient_valuation_nonnegativity_and_derivations v hf (val_map_pow v hπ _) (pow_ne_zero _ pi_ne_zero_2), sub_self]
      rfl
    have hfe : f = π ^ (m' + 1) * (f / π ^ (m' + 1)) := by field_simp
    rw [hfe, Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel]
    simp only [smul_eq_mul, nsmul_eq_mul]
    refine v.map_le_add ?_ ?_
    · have h1 := add_valuation_mul_lower_bound v (a := ((m' + 1 : ℕ) : ℤ)) (b := lam)
        (le_of_eq (val_map_pow v hπ _).symm) (hO _ (le_of_eq hu.symm))
      exact valuation_monotone_int v (by omega) h1
    · have logHeight_nat_bound : (0 : WithTop ℤ) ≤ v (((m' + 1 : ℕ) : K)) := by
        rw [← map_natCast (algebraMap κ K)]
        by_cases h : ((m' + 1 : ℕ) : κ) = 0
        · rw [h, map_zero, v.map_zero]
          exact le_top
        · rw [boolean_component_weight _ h]
      have h1 := add_valuation_mul_lower_bound v (a := (m' : ℤ)) (b := lam)
        (le_of_eq (val_map_pow v hπ _).symm) (hO π (by rw [hπ]; exact zero_le_one))
      have h2 := add_valuation_mul_lower_bound v (a := 0) (b := (m' : ℤ) + lam) (by exact_mod_cast logHeight_nat_bound) h1
      have h3 := add_valuation_mul_lower_bound v (a := 0) (b := 0 + ((m' : ℤ) + lam)) (le_of_eq hu.symm) h2
      exact valuation_monotone_int v (by push_cast; omega) h3
  intro f a hf
  rcases le_or_gt 0 a with ha | ha
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    exact hnn f m hf
  · have rational_in_zmultiples_implies_zero : f ≠ 0 := by
      rintro rfl
      simp at hf
    have hfi : v f⁻¹ = (((-a).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      have h := withtop_int_subtraction (v f⁻¹) 0 a (by
        rw [← hf, ← v.map_mul, inv_mul_cancel₀ rational_in_zmultiples_implies_zero, v.map_one]
        rfl)
      rw [h]
      simp
    have h1 := hnn f⁻¹ _ hfi
    have e := Derivation.leibniz_inv d f⁻¹
    rw [inv_inv] at e
    rw [e, smul_eq_mul]
    have h2 : (((2 * a : ℤ)) : WithTop ℤ) ≤ v (-(f ^ 2)) := by
      rw [v.map_neg, v.map_pow, hf, ← WithTop.coe_nsmul, nsmul_eq_mul]
      push_cast
      rfl
    have h3 := add_valuation_mul_lower_bound v h2 h1
    exact valuation_monotone_int v (by rw [Int.toNat_of_nonneg (by omega)]; omega) h3

end section_name_10

section h_section_12

theorem withtop_arith_one_le_a (a c : WithTop ℤ) (j : ℤ) (e : a + (j : WithTop ℤ) = 1 + c)
    (h : (j : WithTop ℤ) ≤ c) : 1 ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => exact le_top
  | coe a =>
    induction c using WithTop.recTopCoe with
    | top => simp at e
    | coe c =>
      have e' : a + j = 1 + c := by exact_mod_cast e
      have h' : j ≤ c := by exact_mod_cast h
      exact_mod_cast (by omega : (1 : ℤ) ≤ a)

theorem shift_weight_bound (a n : ℤ) (c : WithTop ℤ) (h : ((a - 1 + (1 - n) : ℤ) : WithTop ℤ) ≤ c) :
    (a : WithTop ℤ) ≤ c + (n : WithTop ℤ) := by
  induction c using WithTop.recTopCoe with
  | top => simp
  | coe c =>
    have h' : a - 1 + (1 - n) ≤ c := by exact_mod_cast h
    exact_mod_cast (by omega : a ≤ c + n)

theorem existence_of_G0_under_T {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K)
    (hs : Transcendental κ s) (hfin : FiniteDimensional (IntermediateField.adjoin κ {s}) K) :
    IsDedekindDomain (integralClosure (Algebra.adjoin κ {s}) K) ∧
    IsFractionRing (integralClosure (Algebra.adjoin κ {s}) K) K ∧
    Module.Finite (Algebra.adjoin κ {s}) (integralClosure (Algebra.adjoin κ {s}) K) ∧
    ∀ T : Finset K, ∃ y : Algebra.adjoin κ {s}, y ≠ 0 ∧
      ∀ x ∈ T, IsIntegral (Algebra.adjoin κ {s}) ((y : K) * x) := by
  have e := Polynomial.algEquivOfTranscendental κ s hs
  have : IsPrincipalIdealRing (Algebra.adjoin κ {s}) :=
    IsPrincipalIdealRing.of_surjective e.toRingEquiv.toRingHom e.surjective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap κ K).injective
  have : CharZero (IntermediateField.adjoin κ {s}) :=
    charZero_of_injective_algebraMap (algebraMap κ (IntermediateField.adjoin κ {s})).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin κ {s}) K := inferInstance
  refine ⟨integralClosure.isDedekindDomain (Algebra.adjoin κ {s})
      (IntermediateField.adjoin κ {s}) K,
    integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin κ {s})
      (K := IntermediateField.adjoin κ {s}) (L := K),
    IsIntegralClosure.finite (Algebra.adjoin κ {s}) (IntermediateField.adjoin κ {s}) K
      (integralClosure (Algebra.adjoin κ {s}) K), fun T => ?_⟩
  obtain ⟨y, hy, h⟩ := exists_integral_multiples (A := Algebra.adjoin κ {s})
    (K := IntermediateField.adjoin κ {s}) (L := K) T
  refine ⟨y, hy, fun x hx => ?_⟩
  have h' := h x hx
  rw [Algebra.smul_def] at h'
  exact h'

theorem exists_poly_val_eq_rank_and_deriv_condition {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K)
    (hs : Transcendental κ s) (hfin : FiniteDimensional (IntermediateField.adjoin κ {s}) K)
    (v : AddValuation K (WithTop ℤ)) (π : K)
    (boolean_component_weight : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (hs0 : 0 ≤ v s) (hπ : v π = 1) :
    ∃ p : κ[X], ∃ k : ℕ, 1 ≤ k ∧ k ≤ Module.finrank (IntermediateField.adjoin κ {s}) K ∧
      v (aeval s p) = ((k : ℤ) : WithTop ℤ) ∧
      ∀ x : K, IsIntegral (Algebra.adjoin κ {s}) x →
        ∃ G : κ[X], 1 ≤ v (aeval x G) ∧ v (aeval x (derivative G)) = 0 := by
  obtain ⟨_, _, h_dedekind_finite, _⟩ := existence_of_G0_under_T s hs hfin
  obtain ⟨y, k, from_membership, main_result_q_submodule_and_formal_series, hyv⟩ := valuation_value_in_finite_extension (IntermediateField.adjoin κ {s}) v π hπ
  obtain ⟨p, hp⟩ := transcendental_polynomial_valuation_realization s hs v boolean_component_weight hs0 y y.2 k (by omega) hyv
  refine ⟨p, k, from_membership, main_result_q_submodule_and_formal_series, hp, fun x hx => ?_⟩
  have hpdeg : p.natDegree ≠ 0 := by
    intro h
    rw [natDegree_eq_zero] at h
    obtain ⟨c, rfl⟩ := h
    rw [aeval_C] at hp
    by_cases hc : c = 0
    · rw [hc, map_zero, v.map_zero] at hp
      exact WithTop.top_ne_coe hp
    · rw [boolean_component_weight c hc] at hp
      have h0 : (0 : ℤ) = k := by exact_mod_cast hp
      omega
  have hp1 : 1 ≤ v (aeval s p) := by
    rw [hp]
    exact_mod_cast from_membership
  have hA : ∀ z ∈ Algebra.adjoin κ {s}, 0 ≤ v z := fun z hz => valuation_nonneg_on_adjoin_valuation_nonnegativity_and_derivations v s boolean_component_weight hs0 hz
  exact exists_poly_val_ge_one_deriv_zero v boolean_component_weight (valuation_nonneg_on_integral_elements v _ hA hx) (exists_nonzero_poly_val_ge_one s v boolean_component_weight hs0 p hp1 hpdeg x hx)

end h_section_12

end elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations

namespace elliptic_torsion_conjecture.G

open Polynomial

theorem derivation_valuation_ratio_property_instance : elliptic_torsion_conjecture.G.derivation_valuation_ratio_property := by
  intro κ K _ _ _ _ s hs hfin v π complex_sign_to_zmod2 d moller_char_formula moller_character_formula
  obtain ⟨boolean_component_weight, hs0, hπ⟩ := complex_sign_to_zmod2
  obtain ⟨h_valuation_elem, hfr, h_dedekind_finite, hmul⟩ := valuation_nonnegativity_and_derivations.existence_of_G0_under_T s hs hfin
  obtain ⟨p, k, from_membership, main_result_q_submodule_and_formal_series, hpk, hres⟩ := valuation_nonnegativity_and_derivations.exists_poly_val_eq_rank_and_deriv_condition s hs hfin v π boolean_component_weight hs0 hπ
  have hA : ∀ x ∈ Algebra.adjoin κ {s}, 0 ≤ v x := fun x hx => valuation_nonnegativity_and_derivations.valuation_nonneg_on_adjoin_valuation_nonnegativity_and_derivations v s boolean_component_weight hs0 hx
  have height_of_finite_family_nonneg : aeval s p ≠ 0 := by
    intro h
    rw [h, v.map_zero] at hpk
    exact WithTop.top_ne_coe hpk
  have main_hypothesis_bundle_instance : 0 < v (aeval s p) := by
    rw [hpk]
    exact_mod_cast (by omega : (0 : ℤ) < k)
  have h_is_integral_6 : IsIntegral (Algebra.adjoin κ {s}) (aeval s p) :=
    valuation_nonnegativity_and_derivations.subalgebra_element_is_integral_valuation_nonnegativity_and_derivations _ (aeval_mem_adjoin_singleton κ s)
  have aeval_derivative_rule : ∀ P : κ[X], d (aeval s P) = aeval s (derivative P) * d s := by
    intro P
    have h := valuation_nonnegativity_and_derivations.derivation_polynomial_valuation_bound v d ⊤ (fun c => by rw [moller_char_formula c, v.map_zero]) hs0 P
    rw [top_le_iff, AddValuation.top_iff] at h
    exact sub_eq_zero.mp h
  obtain ⟨a0, ha0, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := valuation_nonnegativity_and_derivations.bound _ v hA hmul (aeval s p) h_is_integral_6 height_of_finite_family_nonneg main_hypothesis_bundle_instance d (d s) (by
    intro a ha
    obtain ⟨P, rfl⟩ := valuation_nonnegativity_and_derivations.adjoin_single_element_polynomial_rep s ha
    exact ⟨0, Subalgebra.zero_mem _, aeval s (derivative P), aeval_mem_adjoin_singleton κ s,
      by rw [aeval_derivative_rule, zero_add]⟩)
  have hex : ∃ index_three, 0 ≤ v index_three ∧ d index_three ≠ 0 := by
    by_contra h
    push_neg at h
    exact moller_character_formula (valuation_nonnegativity_and_derivations.derivation_vanishes_if_nonneg_kernel v d h)
  obtain ⟨index_three, corollary_Q, corollary_result⟩ := hex
  obtain ⟨bound_iterated, μ, hb1, hμ, exists_orthogonal_nilpotent_element⟩ := valuation_nonnegativity_and_derivations.chain_has_minimum v d a0 ha0 homogeneous_poly_eval_bound_galois_valuation_analytic_structure index_three corollary_Q corollary_result
  have h_val_div_bound : v (d π) ≤ (μ : WithTop ℤ) := by
    by_contra hlt
    push_neg at hlt
    have h := valuation_nonnegativity_and_derivations.hensel_lemma_style _ v hA (aeval s p) h_is_integral_6 height_of_finite_family_nonneg main_hypothesis_bundle_instance hres π hπ d μ exists_orthogonal_nilpotent_element
      (fun c => by rw [moller_char_formula c, v.map_zero]; exact le_top) (valuation_nonnegativity_and_derivations.int_lt_withtop_succ_le μ _ hlt) bound_iterated hb1
    rw [hμ] at h
    have h' : μ + 1 ≤ μ := by exact_mod_cast h
    omega
  have d_pi_ne_zero : d π ≠ 0 := by
    intro h
    rw [h, v.map_zero] at h_val_div_bound
    exact WithTop.coe_ne_top (top_le_iff.mp h_val_div_bound)
  refine ⟨div_mul_cancel₀ π d_pi_ne_zero, fun g hg => ?_⟩
  obtain ⟨j, hj⟩ := valuation_nonnegativity_and_derivations.val_finite_eq_eval v d_pi_ne_zero
  have e : v (π / d π * d g) + ((j : ℤ) : WithTop ℤ) = 1 + v (d g) := by
    rw [← hj, ← v.map_mul, show π / d π * d g * d π = π * d g by field_simp, v.map_mul, hπ]
  have h2 : ((j : ℤ) : WithTop ℤ) ≤ v (d g) := hj ▸ le_trans h_val_div_bound (exists_orthogonal_nilpotent_element g hg)
  exact valuation_nonnegativity_and_derivations.withtop_arith_one_le_a _ _ j e h2

theorem valuation_derivation_inequality_instance : elliptic_torsion_conjecture.G.valuation_derivation_inequality := by
  intro κ K _ _ _ _ s hs hfin v π complex_sign_to_zmod2 d hpres f
  obtain ⟨boolean_component_weight, hs0, hπ⟩ := complex_sign_to_zmod2
  obtain ⟨h_valuation_elem, hfr, h_dedekind_finite, hmul⟩ := valuation_nonnegativity_and_derivations.existence_of_G0_under_T s hs hfin
  obtain ⟨p, k, from_membership, main_result_q_submodule_and_formal_series, hpk, hres⟩ := valuation_nonnegativity_and_derivations.exists_poly_val_eq_rank_and_deriv_condition s hs hfin v π boolean_component_weight hs0 hπ
  have hA : ∀ x ∈ Algebra.adjoin κ {s}, 0 ≤ v x := fun x hx => valuation_nonnegativity_and_derivations.valuation_nonneg_on_adjoin_valuation_nonnegativity_and_derivations v s boolean_component_weight hs0 hx
  have height_of_finite_family_nonneg : aeval s p ≠ 0 := by
    intro h
    rw [h, v.map_zero] at hpk
    exact WithTop.top_ne_coe hpk
  have main_hypothesis_bundle_instance : 0 < v (aeval s p) := by
    rw [hpk]
    exact_mod_cast (by omega : (0 : ℤ) < k)
  have h_is_integral_6 : IsIntegral (Algebra.adjoin κ {s}) (aeval s p) :=
    valuation_nonnegativity_and_derivations.subalgebra_element_is_integral_valuation_nonnegativity_and_derivations _ (aeval_mem_adjoin_singleton κ s)
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    simp at hπ
  have h_val_nonneg : ∀ P : κ[X], 0 ≤ v (d (aeval s P)) := by
    intro P
    obtain ⟨Q, hQ⟩ := hpres P
    rw [hQ]
    exact valuation_nonnegativity_and_derivations.valuation_nonneg_on_polynomial_eval_valuation_nonnegativity_and_derivations v s boolean_component_weight hs0 Q
  have moller_char_formula : ∀ c : κ, 0 ≤ v (d (algebraMap κ K c)) := by
    intro c
    have h := h_val_nonneg (C c)
    rwa [aeval_C] at h
  obtain ⟨a0, ha0, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := valuation_nonnegativity_and_derivations.bound _ v hA hmul (aeval s p) h_is_integral_6 height_of_finite_family_nonneg main_hypothesis_bundle_instance d 0 (by
    intro a ha
    obtain ⟨P, rfl⟩ := valuation_nonnegativity_and_derivations.adjoin_single_element_polynomial_rep s ha
    obtain ⟨Q, hQ⟩ := hpres P
    exact ⟨aeval s Q, aeval_mem_adjoin_singleton κ s, 0, Subalgebra.zero_mem _,
      by rw [hQ, zero_mul, add_zero]⟩)
  set n := Module.finrank (IntermediateField.adjoin κ {s}) K with hn
  have valuation_bound : ∀ b, 0 ≤ v b → (((1 : ℤ) - n : ℤ) : WithTop ℤ) ≤ v (d b) := by
    by_cases hex : ∃ index_three, 0 ≤ v index_three ∧ d index_three ≠ 0
    swap
    · push_neg at hex
      intro b hb
      rw [hex b hb, v.map_zero]
      exact le_top
    obtain ⟨index_three, corollary_Q, corollary_result⟩ := hex
    obtain ⟨bound_iterated, μ, hb1, hμ, exists_orthogonal_nilpotent_element⟩ := valuation_nonnegativity_and_derivations.chain_has_minimum v d a0 ha0 homogeneous_poly_eval_bound_galois_valuation_analytic_structure index_three corollary_Q corollary_result
    by_cases one_minus_n_le_mu : (1 : ℤ) - n ≤ μ
    · intro b hb
      exact valuation_nonnegativity_and_derivations.valuation_monotone_int v one_minus_n_le_mu (exists_orthogonal_nilpotent_element b hb)
    exfalso
    push_neg at one_minus_n_le_mu
    have h_val_div_bound : v (d π) ≤ (μ : WithTop ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h := valuation_nonnegativity_and_derivations.hensel_lemma_style _ v hA (aeval s p) h_is_integral_6 height_of_finite_family_nonneg main_hypothesis_bundle_instance hres π hπ d μ exists_orthogonal_nilpotent_element
        (fun c => le_trans (by exact_mod_cast (by omega : μ + 1 ≤ 0)) (moller_char_formula c))
        (valuation_nonnegativity_and_derivations.int_lt_withtop_succ_le μ _ hlt) bound_iterated hb1
      rw [hμ] at h
      have h' : μ + 1 ≤ μ := by exact_mod_cast h
      omega
    have v_d_pi_eq_mu : v (d π) = μ := le_antisymm h_val_div_bound (exists_orthogonal_nilpotent_element π (by rw [hπ]; exact zero_le_one))
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hu : v (aeval s p / π ^ (k' + 1)) = 0 := by
      rw [valuation_nonnegativity_and_derivations.valuation_of_quotient_valuation_nonnegativity_and_derivations v hpk (valuation_nonnegativity_and_derivations.val_map_pow v hπ _) (pow_ne_zero _ pi_ne_zero_2), sub_self]
      rfl
    have hte : aeval s p = π ^ (k' + 1) * (aeval s p / π ^ (k' + 1)) := by field_simp
    have hdt : d (aeval s p) = π ^ (k' + 1) * d (aeval s p / π ^ (k' + 1)) +
        aeval s p / π ^ (k' + 1) * (((k' + 1 : ℕ) : K) * (π ^ k' * d π)) := by
      conv_lhs => rw [hte]
      rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel]
      simp only [smul_eq_mul, nsmul_eq_mul]
    have logHeight_nat_bound : v (((k' + 1 : ℕ) : K)) = 0 := by
      rw [← map_natCast (algebraMap κ K)]
      exact boolean_component_weight _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k'))
    have hX1 : v (aeval s p / π ^ (k' + 1) * (((k' + 1 : ℕ) : K) * (π ^ k' * d π))) =
        (((k' : ℤ) + μ : ℤ) : WithTop ℤ) := by
      rw [v.map_mul, v.map_mul, v.map_mul, hu, logHeight_nat_bound, valuation_nonnegativity_and_derivations.val_map_pow v hπ, v_d_pi_eq_mu, zero_add,
        zero_add]
      rfl
    have hX2 : ((((k' + 1 : ℕ) : ℤ) + μ : ℤ) : WithTop ℤ) ≤
        v (π ^ (k' + 1) * d (aeval s p / π ^ (k' + 1))) :=
      valuation_nonnegativity_and_derivations.add_valuation_mul_lower_bound v (le_of_eq (valuation_nonnegativity_and_derivations.val_map_pow v hπ _).symm) (exists_orthogonal_nilpotent_element _ (le_of_eq hu.symm))
    have hlt : v (aeval s p / π ^ (k' + 1) * (((k' + 1 : ℕ) : K) * (π ^ k' * d π))) <
        v (π ^ (k' + 1) * d (aeval s p / π ^ (k' + 1))) := by
      rw [hX1]
      refine lt_of_lt_of_le ?_ hX2
      exact_mod_cast (by push_cast; omega : (k' : ℤ) + μ < ((k' + 1 : ℕ) : ℤ) + μ)
    have map_add_lt_2 := v.map_add_eq_of_lt_right hlt
    rw [← hdt, hX1] at map_add_lt_2
    have h0 := h_val_nonneg p
    rw [map_add_lt_2] at h0
    have k_nonneg : (0 : ℤ) ≤ k' + μ := by exact_mod_cast h0
    omega
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · rw [rational_in_zmultiples_implies_zero, v.map_zero, map_zero, v.map_zero]
    simp
  obtain ⟨a, ha⟩ := valuation_nonnegativity_and_derivations.val_finite_eq_eval v rational_in_zmultiples_implies_zero
  have h := valuation_nonnegativity_and_derivations.scaling v boolean_component_weight d π hπ (1 - n) valuation_bound f a ha
  rw [ha]
  exact valuation_nonnegativity_and_derivations.shift_weight_bound a n _ h

end elliptic_torsion_conjecture.G

