import Mathlib
import Proofs.fin_prefix_degree_bounds
import Proofs.ten_var_poly_valuation
import Proofs.irreducible_poly_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.norm_valuation_estimates

open Polynomial elliptic_torsion_conjecture.E

abbrev relation_element_coefficient_valuation_bounds (z : ℕ) : Type := {i : Fin 10 // i.val < z}

abbrev fin10_below_plus_one (z : ℕ) : Type := {i : relation_element_coefficient_valuation_bounds z // i.1.val + 1 < z}

noncomputable def mvPolynomial_eval_eta {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) :
    MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ →ₐ[ℤ] slash_automatic_continuation_factor :=
  MvPolynomial.aeval fun i => η i.1

noncomputable def variety_of_ideal (z : ℕ) : Subring (MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ) :=
  (MvPolynomial.rename (R := ℤ) (Subtype.val : fin10_below_plus_one z → relation_element_coefficient_valuation_bounds z)).range.toSubring

theorem aeval_mem_subring_norm_valuation_estimates {R slash_automatic_continuation_factor ι' S : Type} [CommRing R] [Field slash_automatic_continuation_factor] [Algebra R slash_automatic_continuation_factor] [SetLike S slash_automatic_continuation_factor]
    [SubringClass S slash_automatic_continuation_factor] (T : S)
    (x : ι' → slash_automatic_continuation_factor) (hx : ∀ i, x i ∈ T) (p : MvPolynomial ι' R)
    (hC : ∀ r : R, algebraMap R slash_automatic_continuation_factor r ∈ T) : MvPolynomial.aeval x p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact hC r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hx i)

theorem alg_indep_implies_eval_injective {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor)
    (hAI : AlgebraicIndependent ℚ (fun i : relation_element_coefficient_valuation_bounds z => η i.1)) : Function.Injective (mvPolynomial_eval_eta z η) := by
  intro a b hab
  have h1 := (algebraicIndependent_iff_injective_aeval.1 hAI)
  have h2 : ∀ p : MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ,
      mvPolynomial_eval_eta z η p = MvPolynomial.aeval (fun i : relation_element_coefficient_valuation_bounds z => η i.1)
        (MvPolynomial.map (algebraMap ℤ ℚ) p) := fun p => by
    rw [MvPolynomial.aeval_map_algebraMap]; rfl
  rw [h2, h2] at hab
  exact MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (h1 hab)

theorem eta_element_in_adjoin_intermediate_field {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (i : Fin 10)
    (hi : i.val + 1 < z) : η i ∈ adjoin_intermediate_field_strict z η :=
  IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩

theorem eval_in_adjoin_of_eta {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor)
    (w : Fin 10) (hw : w.val + 1 = z) (x : MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ) :
    mvPolynomial_eval_eta z η x ∈ Algebra.adjoin (adjoin_intermediate_field_strict z η) {η w} := by
  refine aeval_mem_subring_norm_valuation_estimates (R := ℤ) (Algebra.adjoin (adjoin_intermediate_field_strict z η) {η w}) _ (fun i => ?_) x
    (fun r => by rw [eq_intCast]; exact intCast_mem _ r)
  by_cases hi : i.1.val + 1 < z
  · exact Subalgebra.algebraMap_mem _ (⟨η i.1, eta_element_in_adjoin_intermediate_field z η i.1 hi⟩ : adjoin_intermediate_field_strict z η)
  · have : i.1 = w := Fin.ext (by have := i.2; omega)
    rw [this]; exact Algebra.self_mem_adjoin_singleton _ _

theorem polynomial_evaluation_in_adjoin_intermediate_field {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor)
    (d : MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ) (hd : d ∈ variety_of_ideal z) : mvPolynomial_eval_eta z η d ∈ adjoin_intermediate_field_strict z η := by
  have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : fin10_below_plus_one z → relation_element_coefficient_valuation_bounds z)).range := hd
  obtain ⟨d', rfl⟩ := hd'
  rw [mvPolynomial_eval_eta, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
  have h1 : ∀ i : fin10_below_plus_one z, ((fun i : relation_element_coefficient_valuation_bounds z => η i.1) ∘ Subtype.val) i ∈ adjoin_intermediate_field_strict z η :=
    fun i => eta_element_in_adjoin_intermediate_field z η i.1.1 i.2
  have h2 : ∀ r : ℤ, algebraMap ℤ slash_automatic_continuation_factor r ∈ adjoin_intermediate_field_strict z η := fun r => by
    rw [eq_intCast]; exact intCast_mem _ r
  exact aeval_mem_subring_norm_valuation_estimates (R := ℤ) (S := IntermediateField ℚ slash_automatic_continuation_factor) (adjoin_intermediate_field_strict z η) _ h1 d' h2

def fraction_field_set {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) : Set slash_automatic_continuation_factor :=
  {k | ∃ d ∈ variety_of_ideal z, ∃ x ∈ variety_of_ideal z, mvPolynomial_eval_eta z η d ≠ 0 ∧ mvPolynomial_eval_eta z η x = mvPolynomial_eval_eta z η d * k}

noncomputable def intermediate_field_of_eta {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) :
    IntermediateField ℚ slash_automatic_continuation_factor where
  carrier := fraction_field_set z η
  mul_mem' := by
    rintro a b ⟨d1, moller_column_decomposition, x1, hx1, h_x1, h1⟩ ⟨d2, modular_difference_expression_derivative, C0prime_lower_bound, hx2, modular_diff_hyp, h2⟩
    refine ⟨d1 * d2, (variety_of_ideal z).mul_mem moller_column_decomposition modular_difference_expression_derivative, x1 * C0prime_lower_bound, (variety_of_ideal z).mul_mem hx1 hx2, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero h_x1 modular_diff_hyp
    · rw [map_mul, map_mul, h1, h2]; ring
  one_mem' := ⟨1, (variety_of_ideal z).one_mem, 1, (variety_of_ideal z).one_mem, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨d1, moller_column_decomposition, x1, hx1, h_x1, h1⟩ ⟨d2, modular_difference_expression_derivative, C0prime_lower_bound, hx2, modular_diff_hyp, h2⟩
    refine ⟨d1 * d2, (variety_of_ideal z).mul_mem moller_column_decomposition modular_difference_expression_derivative, x1 * d2 + C0prime_lower_bound * d1,
      (variety_of_ideal z).add_mem ((variety_of_ideal z).mul_mem hx1 modular_difference_expression_derivative) ((variety_of_ideal z).mul_mem hx2 moller_column_decomposition), ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero h_x1 modular_diff_hyp
    · rw [map_add, map_mul, map_mul, map_mul, h1, h2]; ring
  zero_mem' := ⟨1, (variety_of_ideal z).one_mem, 0, (variety_of_ideal z).zero_mem, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.den : MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ), natCast_mem (variety_of_ideal z) _,
      (r.num : MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ), intCast_mem (variety_of_ideal z) _, ?_, ?_⟩
    · rw [map_natCast]; exact_mod_cast r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast]
      have hd : (r.den : slash_automatic_continuation_factor) ≠ 0 := by exact_mod_cast r.den_nz
      rw [Rat.cast_def]
      field_simp
  inv_mem' := by
    rintro k ⟨d, hd, x, hx, moller_character_formula, h⟩
    by_cases hk : k = 0
    · rw [hk, inv_zero]; exact ⟨1, (variety_of_ideal z).one_mem, 0, (variety_of_ideal z).zero_mem, by simp, by simp⟩
    · refine ⟨x, hx, d, hd, ?_, ?_⟩
      · rw [h]; exact mul_ne_zero moller_character_formula hk
      · rw [h]; field_simp

theorem exists_factorization_in_finite_set {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor)
    (k : slash_automatic_continuation_factor) (hk : k ∈ adjoin_intermediate_field_strict z η) :
    ∃ d ∈ variety_of_ideal z, ∃ x ∈ variety_of_ideal z, mvPolynomial_eval_eta z η d ≠ 0 ∧ mvPolynomial_eval_eta z η x = mvPolynomial_eval_eta z η d * k := by
  have hle : adjoin_intermediate_field_strict z η ≤ intermediate_field_of_eta z η := by
    rw [adjoin_intermediate_field_strict, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i.val + 1 < z := hi
    refine ⟨1, (variety_of_ideal z).one_mem, MvPolynomial.rename Subtype.val
      (MvPolynomial.X (⟨⟨i, by omega⟩, hi'⟩ : fin10_below_plus_one z)), ⟨_, rfl⟩, by simp, ?_⟩
    simp [mvPolynomial_eval_eta]
  exact hle hk

theorem adjoin_finite_dimensional_norm_valuation_estimates {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor)
    (w : Fin 10) (hw : w.val + 1 = z) (hfin : FiniteDimensional (adjoin_intermediate_field_field_extension_existence_3 z η) slash_automatic_continuation_factor) :
    FiniteDimensional (IntermediateField.adjoin (adjoin_intermediate_field_strict z η) {η w}) slash_automatic_continuation_factor := by
  set E := IntermediateField.adjoin (adjoin_intermediate_field_strict z η) {η w}
  have hle : adjoin_intermediate_field_field_extension_existence_3 z η ≤ E.restrictScalars ℚ := by
    rw [adjoin_intermediate_field_field_extension_existence_3, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    change η i ∈ E
    by_cases hi' : i.val + 1 < z
    · exact E.algebraMap_mem (⟨η i, eta_element_in_adjoin_intermediate_field z η i hi'⟩ : adjoin_intermediate_field_strict z η)
    · have : i = w := Fin.ext (by simp [fin_lt_set_10] at hi; omega)
      rw [this]; exact IntermediateField.mem_adjoin_simple_self _ _
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower (adjoin_intermediate_field_field_extension_existence_3 z η) (E.restrictScalars ℚ) slash_automatic_continuation_factor := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars ℚ) slash_automatic_continuation_factor :=
    Module.Finite.of_restrictScalars_finite (adjoin_intermediate_field_field_extension_existence_3 z η) _ slash_automatic_continuation_factor
  exact h2


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem valuation_bound_on_root_norm_valuation_estimates {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor)
    (w : Fin 10) (hw : w.val + 1 = z)
    (hAI : AlgebraicIndependent ℚ (fun i : relation_element_coefficient_valuation_bounds z => η i.1))
    (hfin : FiniteDimensional (adjoin_intermediate_field_field_extension_existence_3 z η) slash_automatic_continuation_factor)
    (P : (MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ)[X]) (hP : Irreducible P) (total_coeff_degree : 1 ≤ P.natDegree) (φ : slash_automatic_continuation_factor)
    (hφ : (P.map (mvPolynomial_eval_eta z η).toRingHom).eval φ = 0) (N : MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ)
    (hN : ∀ (v : AddValuation slash_automatic_continuation_factor (WithTop ℤ)) (π : slash_automatic_continuation_factor),
      elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) v π → 0 < v (mvPolynomial_eval_eta z η N) → 0 ≤ v φ) :
    variable_reduction_property z (MvPolynomial.rename Subtype.val N)
      (MvPolynomial.rename Subtype.val P.leadingCoeff) := by
  classical
  let ι : MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ →+* Algebra.adjoin (adjoin_intermediate_field_strict z η) {η w} :=
    (mvPolynomial_eval_eta z η).toRingHom.codRestrict _ (eval_in_adjoin_of_eta z η w hw)
  have adjoin_eval_eq : ∀ x, ((ι x : Algebra.adjoin (adjoin_intermediate_field_strict z η) {η w}) : slash_automatic_continuation_factor) = mvPolynomial_eval_eta z η x := fun x => rfl
  have hι : Function.Injective ι := fun a b h =>
    alg_indep_implies_eval_injective z η hAI (by rw [← adjoin_eval_eq, ← adjoin_eval_eq, h])
  have morphism_evaluation_at_points : ∀ d ∈ (variety_of_ideal z).toSubmonoid, d ≠ 0 → IsUnit (ι d) := by
    intro d hd moller_character_formula
    have hmem := polynomial_evaluation_in_adjoin_intermediate_field z η d hd
    let k : adjoin_intermediate_field_strict z η := ⟨mvPolynomial_eval_eta z η d, hmem⟩
    have hk : k ≠ 0 := fun h => moller_character_formula (alg_indep_implies_eval_injective z η hAI (by
      rw [map_zero]; exact congrArg Subtype.val h))
    refine isUnit_iff_exists_inv.2 ⟨algebraMap (adjoin_intermediate_field_strict z η) _ k⁻¹, ?_⟩
    apply Subtype.ext
    rw [Subalgebra.coe_mul, adjoin_eval_eq, Subalgebra.coe_algebraMap, Subalgebra.coe_one]
    have e : mvPolynomial_eval_eta z η d = algebraMap (adjoin_intermediate_field_strict z η) slash_automatic_continuation_factor k := rfl
    rw [e, ← map_mul, mul_inv_cancel₀ hk, map_one]
  have hlift : ∀ a : Algebra.adjoin (adjoin_intermediate_field_strict z η) {η w},
      ∃ d ∈ (variety_of_ideal z).toSubmonoid, d ≠ 0 ∧ ∃ x, ι x = ι d * a := by
    have key : ∀ p : Polynomial (adjoin_intermediate_field_strict z η), ∃ d ∈ variety_of_ideal z, d ≠ 0 ∧ ∃ x,
        mvPolynomial_eval_eta z η x = mvPolynomial_eval_eta z η d * Polynomial.aeval (η w) p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add f g hf hg =>
        obtain ⟨d1, h_moller, moller_column_decomposition, x1, hx1⟩ := hf
        obtain ⟨d2, h_modular_diff, modular_difference_expression_derivative, C0prime_lower_bound, hx2⟩ := hg
        refine ⟨d1 * d2, (variety_of_ideal z).mul_mem h_moller h_modular_diff, mul_ne_zero moller_column_decomposition modular_difference_expression_derivative, x1 * d2 + C0prime_lower_bound * d1, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, hx1, hx2, map_add]; ring
      | monomial n k =>
        obtain ⟨d, hd, x, hx, moller_character_formula, h⟩ := exists_factorization_in_finite_set z η k k.2
        refine ⟨d, hd, fun h0 => moller_character_formula (by rw [h0, map_zero]),
          x * MvPolynomial.X ⟨w, by omega⟩ ^ n, ?_⟩
        rw [map_mul, map_pow, h, Polynomial.aeval_monomial]
        simp only [mvPolynomial_eval_eta, MvPolynomial.aeval_X]
        rw [IntermediateField.algebraMap_apply]
        ring
    rintro ⟨a, ha⟩
    have ha' := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, hp⟩ := ha'
    obtain ⟨d, hd, moller_character_formula, x, hx⟩ := key p
    refine ⟨d, hd, moller_character_formula, x, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, adjoin_eval_eq, adjoin_eval_eq, hx]
    exact congrArg _ hp
  have hK := adjoin_finite_dimensional_norm_valuation_estimates z η w hw hfin
  have hφ' : Polynomial.aeval φ (P.map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.eval_map] at hφ
    exact hφ
  obtain ⟨x, y, d, h_d_exists, moller_character_formula, hxy⟩ := irreducible_poly_valuation_bound hK _ rfl ι hι (variety_of_ideal z).toSubmonoid morphism_evaluation_at_points
    hlift P hP total_coeff_degree φ hφ' N (fun v π ratio_le_sum_cross h_weight_cond_3 => hN v π ratio_le_sum_cross h_weight_cond_3)
  have vars_subset_s : ∀ p : MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ, (MvPolynomial.rename Subtype.val p).vars ⊆ fin_lt_prefix_10 z := by
    intro p i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ p hi)
    simp [fin_lt_prefix_10, j.2]
  refine ⟨MvPolynomial.rename Subtype.val x, MvPolynomial.rename Subtype.val y, vars_subset_s x, vars_subset_s y, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    exact fun h => moller_character_formula (MvPolynomial.rename_injective _ Subtype.val_injective (by rw [h, map_zero]))
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : fin10_below_plus_one z → relation_element_coefficient_valuation_bounds z)).range := h_d_exists
    obtain ⟨d', rfl⟩ := hd'
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ d' hi)
    simp only [fin_lt_prefix_10, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
    have := j.2; omega

end elliptic_torsion_conjecture.X.norm_valuation_estimates
