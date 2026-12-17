module
public import Proofs.specialization_height_bound_2
public import Proofs.height_bound_roots
public import Proofs.rational_function_derivative_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms.rational_function_pair_instance
open diophantine_approximation_height_bounds NumberField Height IsDedekindDomain Module
open scoped Polynomial

theorem aeval_vandermonde_product {L : Type} [CommRing L] (y : Fin 2 → L) :
    MvPolynomial.aeval y (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
      MvPolynomial (Fin 2) ℤ) = y 0 * y 1 * (y 1 - y 0) := by
  simp

theorem adjoin_preserved_under_precomposition :
    IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) = ⊤ := by
  have hX : RatFunc.X ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) :=
    IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hp : ∀ p : ℚ[X],
      algebraMap ℚ[X] (RatFunc ℚ) p ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, constant_poly_maps_to_scalar]
      exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hX n)
  rw [eq_top_iff]
  intro f _
  rw [← RatFunc.num_div_denom f]
  exact div_mem (hp _) (hp _)

def pair_instance_for_rational_functions : Pair where
  K := RatFunc ℚ
  charZero := charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  adjoin_eq_top_2 := adjoin_preserved_under_precomposition
  n := 1
  shift_deriv := derivations_are_rank_one
  r := 1
  g _ := MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)
  deg _ := 3
  homogeneous _ := ((MvPolynomial.isHomogeneous_X ℤ 0).mul (MvPolynomial.isHomogeneous_X ℤ 1)).mul
    ((MvPolynomial.isHomogeneous_X ℤ 1).sub (MvPolynomial.isHomogeneous_X ℤ 0))
  proper := ⟨0, by
    rw [aeval_vandermonde_product]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact mul_ne_zero RatFunc.X_ne_zero X_minus_one_ne_zero⟩

def pair_element_is_X : pair_instance_for_rational_functions.K := RatFunc.X

theorem q_ne_zero_rational_function_pair_instance : pair_element_is_X ≠ 0 := RatFunc.X_ne_zero

theorem q_minus_one_ne_zero : pair_element_is_X - 1 ≠ 0 := X_minus_one_ne_zero

theorem phi_zero_eq : pair_instance_for_rational_functions.shift_deriv ⟨0, Nat.one_pos⟩ = standard_derivative := fin_one_eq_default _

theorem phi_zero_q_eq_one : pair_instance_for_rational_functions.shift_deriv ⟨0, Nat.one_pos⟩ pair_element_is_X = (1 : pair_instance_for_rational_functions.K) := by
  rw [phi_zero_eq]
  exact derivative_of_X_equals_one

theorem phi_zero_q_minus_one_eq_one :
    pair_instance_for_rational_functions.shift_deriv ⟨0, Nat.one_pos⟩ (pair_element_is_X - 1) = (1 : pair_instance_for_rational_functions.K) := by
  rw [map_sub, phi_zero_q_eq_one, Derivation.map_one_eq_zero, sub_zero]

def inverse_pair_rational_function_pair_instance_2 : Fin 2 → pair_instance_for_rational_functions.K := ![(pair_element_is_X - 1)⁻¹, (pair_element_is_X * (pair_element_is_X - 1))⁻¹]

theorem pair_membership_implies_condition (P : Pair) {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.fin2_decompose b)} {y : P.K}
    (hy : y ∈ P.fin2_decompose b) : P.not_in_prime_condition b q y :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hy⟩

theorem aeval_gj_formula (b : Fin (pair_instance_for_rational_functions.M + 1)) (j : Fin pair_instance_for_rational_functions.r) :
    MvPolynomial.aeval (fun i => pair_instance_for_rational_functions.x i / pair_instance_for_rational_functions.x b) (pair_instance_for_rational_functions.g j) =
      1 / pair_instance_for_rational_functions.x b * (pair_element_is_X / pair_instance_for_rational_functions.x b) *
        (pair_element_is_X / pair_instance_for_rational_functions.x b - 1 / pair_instance_for_rational_functions.x b) :=
  aeval_vandermonde_product _

theorem inverse_xb_in_spectrum (b : Fin (pair_instance_for_rational_functions.M + 1)) :
    1 / pair_instance_for_rational_functions.x b ∈ pair_instance_for_rational_functions.fin2_decompose b :=
  Algebra.subset_adjoin ⟨0, rfl⟩

theorem q_over_xb_in_spectrum (b : Fin (pair_instance_for_rational_functions.M + 1)) :
    pair_element_is_X / pair_instance_for_rational_functions.x b ∈ pair_instance_for_rational_functions.fin2_decompose b :=
  Algebra.subset_adjoin ⟨1, rfl⟩

theorem predicate_b_q (b : Fin (pair_instance_for_rational_functions.M + 1)) (q : PrimeSpectrum (pair_instance_for_rational_functions.fin2_decompose b)) :
    pair_instance_for_rational_functions.unit_condition b q pair_element_is_X := by
  have hb : pair_instance_for_rational_functions.x b ≠ 0 := pair_instance_for_rational_functions.x_ne b
  have hX : pair_element_is_X ≠ 0 := q_ne_zero_rational_function_pair_instance
  have h0 := inverse_xb_in_spectrum b
  have h1 := q_over_xb_in_spectrum b
  refine ⟨hX, fun j => ⟨1, pair_membership_implies_condition _ ?_, pair_membership_implies_condition _ ?_⟩⟩ <;> rw [pow_one, aeval_gj_formula]
  · convert mul_mem (mul_mem h1 h1) (sub_mem h1 h0) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) (sub_mem h1 h0) using 1
    field_simp

theorem predicate_b_q_minus_one (b : Fin (pair_instance_for_rational_functions.M + 1)) (q : PrimeSpectrum (pair_instance_for_rational_functions.fin2_decompose b)) :
    pair_instance_for_rational_functions.unit_condition b q (pair_element_is_X - 1) := by
  have hb : pair_instance_for_rational_functions.x b ≠ 0 := pair_instance_for_rational_functions.x_ne b
  have hX : pair_element_is_X ≠ 0 := q_ne_zero_rational_function_pair_instance
  have hX1 : pair_element_is_X - 1 ≠ 0 := q_minus_one_ne_zero
  have h0 := inverse_xb_in_spectrum b
  have h1 := q_over_xb_in_spectrum b
  refine ⟨hX1, fun j => ⟨1, pair_membership_implies_condition _ ?_, pair_membership_implies_condition _ ?_⟩⟩ <;> rw [pow_one, aeval_gj_formula]
  · convert mul_mem h1 (mul_mem (sub_mem h1 h0) (sub_mem h1 h0)) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) h1 using 1
    field_simp

theorem formula_rational_function_pair_instance (v : Fin pair_instance_for_rational_functions.n → pair_instance_for_rational_functions.K) :
    pair_instance_for_rational_functions.determinant_ratio v =
      pair_instance_for_rational_functions.shift_deriv ⟨0, Nat.one_pos⟩ (v ⟨0, Nat.one_pos⟩) / v ⟨0, Nat.one_pos⟩ :=
  Matrix.det_fin_one _

theorem inverse_pair_rational_function_pair_instance_3 (i : Fin 2) : pair_instance_for_rational_functions.decomposition_property 1 0 (inverse_pair_rational_function_pair_instance_2 i) := by
  intro b q
  refine ⟨2, ![1, if i = 0 then 0 else -1], fun a _ _ => ![pair_element_is_X - 1, pair_element_is_X] a, ?_, ?_, ?_⟩
  · intro a
    apply pair_membership_implies_condition
    fin_cases a <;> fin_cases i <;> simp
  · intro a e k
    fin_cases a
    exacts [predicate_b_q_minus_one b q, predicate_b_q b q]
  · have hX : pair_element_is_X ≠ 0 := q_ne_zero_rational_function_pair_instance
    have hX1 : pair_element_is_X - 1 ≠ 0 := q_minus_one_ne_zero
    rw [pow_zero, div_one, Fin.sum_univ_two, Fin.prod_univ_one, Fin.prod_univ_one, formula_rational_function_pair_instance,
      formula_rational_function_pair_instance]
    fin_cases i <;> simp [inverse_pair_rational_function_pair_instance_2, phi_zero_q_eq_one, phi_zero_q_minus_one_eq_one]
    field_simp
    ring

def subalgebra_of_regular_rational_functions {F : Type} [Field F] [Algebra ℚ F] (x : F) : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {f | Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0}
  mul_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a * b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_mul_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  add_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a + b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_add_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  algebraMap_mem' r := by
    show Polynomial.eval₂ (algebraMap ℚ F) x (RatFunc.denom _) ≠ 0
    rw [← constant_poly_maps_to_scalar, RatFunc.denom_algebraMap, Polynomial.eval₂_one]
    exact one_ne_zero

def ring_hom_from_pq {F : Type} [Field F] [Algebra ℚ F] (x : F) : subalgebra_of_regular_rational_functions x →ₐ[ℚ] F where
  toFun f := RatFunc.eval (algebraMap ℚ F) x f
  map_one' := by
    show RatFunc.eval (algebraMap ℚ F) x 1 = 1
    simp
  map_mul' f g := RatFunc.eval_mul _ _ f.2 g.2
  map_zero' := by
    show RatFunc.eval (algebraMap ℚ F) x 0 = 0
    simp
  map_add' f g := RatFunc.eval_add _ _ f.2 g.2
  commutes' r := by
    show RatFunc.eval (algebraMap ℚ F) x (algebraMap ℚ (RatFunc ℚ) r) = algebraMap ℚ F r
    rw [← constant_poly_maps_to_scalar, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.eval₂_C]

theorem existence_nonvanishing_polynomial_for_specialization (U : pair_instance_for_rational_functions.FinitelyGeneratedSubalgebra inverse_pair_rational_function_pair_instance_2) :
    ∃ h : ℚ[X], h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F), Polynomial.aeval x h ≠ 0 →
      ∃ φ : U.A →ₐ[ℚ] F, φ ⟨RatFunc.X, U.coordinate_function_in_set 1⟩ = x := by
  classical
  obtain ⟨s, hs⟩ := U.fg
  change Finset (RatFunc ℚ) at s
  refine ⟨∏ f ∈ s, f.denom, Finset.prod_ne_zero_iff.mpr fun f _ => RatFunc.denom_ne_zero f, ?_⟩
  intro F _ _ x hx
  have hle : U.A ≤ subalgebra_of_regular_rational_functions x := by
    rw [← hs]
    refine Algebra.adjoin_le fun f hf => ?_
    show Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_finsetProd] at hx
    exact Finset.prod_ne_zero_iff.mp hx f hf
  refine ⟨(ring_hom_from_pq x).comp (Subalgebra.inclusion hle), ?_⟩
  show RatFunc.eval (algebraMap ℚ F) x RatFunc.X = x
  exact RatFunc.eval_X _ _

variable {F : Type} [Field F] [NumberField F]

theorem valuation_inverse_gt_one {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (h : v.valuation F x < 1) : 1 < v.valuation F x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation F x * (v.valuation F x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation F x * (v.valuation F x)⁻¹ ≤ v.valuation F x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

theorem finite_set_nonunit_valuations {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v ratio_le_sum_cross
  simp only [Set.mem_ofPred_eq] at ratio_le_sum_cross
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne ratio_le_sum_cross with h | h
  · exact Or.inr (valuation_inverse_gt_one hx h)
  · exact Or.inl h

theorem finsum_le_finsum_subset {α : Type} {p q : α → Prop} {g : α → ℝ} (hq : {a | q a}.Finite)
    (hpq : ∀ a, p a → q a) (hg : ∀ a, 0 ≤ g a) : (∑ᶠ (a) (_ : p a), g a) ≤ ∑ᶠ (a) (_ : q a), g a := by
  have hp : {a | p a}.Finite := hq.subset hpq
  change (∑ᶠ a ∈ {a | p a}, g a) ≤ ∑ᶠ a ∈ {a | q a}, g a
  rw [finsum_mem_eq_finite_toFinset_sum _ hp, finsum_mem_eq_finite_toFinset_sum _ hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => by simpa using hpq a (by simpa using ha)) (fun a _ _ => hg a)

theorem bounded_sequence_inequality {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (y : Fin (pair_instance_for_rational_functions.M + 1) → F)
    (hy0 : y 0 = 1) (hy1 : y 1 = x) : pair_instance_for_rational_functions.defect_sum y ≤ normalized_varying_places_height x := by
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    ((finite_set_nonunit_valuations hx0).union (finite_set_nonunit_valuations (sub_ne_zero.mpr hx1))).subset
      (fun v ratio_le_sum_cross => ratio_le_sum_cross)
  have hg : MvPolynomial.aeval y (pair_instance_for_rational_functions.g ⟨0, Nat.one_pos⟩) = y 0 * y 1 * (y 1 - y 0) :=
    aeval_vandermonde_product _
  unfold Pair.defect_sum normalized_varying_places_height
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast Module.finrank_pos)]
  refine finsum_le_finsum_subset hS ?_ (fun v => Real.log_natCast_nonneg _)
  intro v ratio_le_sum_cross
  by_contra kernel_nonzero
  simp only [ne_eq, not_or, not_not] at kernel_nonzero
  have hyb : ∀ b : Fin (pair_instance_for_rational_functions.M + 1), v.valuation F (y b) = 1 := by
    intro b
    have hM : pair_instance_for_rational_functions.M = 1 := rfl
    rcases b with ⟨_ | _ | k, hk⟩
    · have e : y ⟨0, hk⟩ = 1 := hy0
      rw [e, map_one]
    · have e : y ⟨1, hk⟩ = x := hy1
      rw [e, kernel_nonzero.1]
    · omega
  obtain ⟨b, hb⟩ := ratio_le_sum_cross ⟨0, Nat.one_pos⟩
  rw [hg, hy0, hy1, hyb b] at hb
  simp [kernel_nonzero.1, kernel_nonzero.2] at hb

end bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms.rational_function_pair_instance

namespace bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms
open diophantine_approximation_height_bounds NumberField Height Module rational_function_pair_instance

theorem opaque_height_lower_bound_existence : height_lower_bound_existence_height_bound_specialization := by
  refine ⟨pair_instance_for_rational_functions, inverse_pair_rational_function_pair_instance_2, inverse_pair_rational_function_pair_instance_3, fun U => ?_⟩
  obtain ⟨h, hh, hφ⟩ := existence_nonvanishing_polynomial_for_specialization U
  obtain ⟨B, hB⟩ := height_bound_for_roots_of_polynomial hh
  refine ⟨B, ?_⟩
  intro d ε err hU F _ _ hd x hx0 hx1
  by_cases hxh : Polynomial.aeval x h = 0
  · exact Or.inl (hB F x hxh)
  right
  obtain ⟨φ, h_phi_eval_eq⟩ := hφ F x hxh
  have j_inv_variant_div : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hX : pair_element_is_X ≠ 0 := q_ne_zero_rational_function_pair_instance
  have hX1 : pair_element_is_X - 1 ≠ 0 := q_minus_one_ne_zero
  have phi_bound : φ ⟨pair_instance_for_rational_functions.x 0, U.coordinate_function_in_set 0⟩ = 1 := by
    have e : (⟨pair_instance_for_rational_functions.x 0, U.coordinate_function_in_set 0⟩ : U.A) = 1 := Subtype.ext rfl
    rw [e, map_one]
  have hφ1 : φ ⟨pair_instance_for_rational_functions.x 1, U.coordinate_function_in_set 1⟩ = x := h_phi_eval_eq
  have rational_in_zmultiples_implies_zero : φ ⟨inverse_pair_rational_function_pair_instance_2 0, U.curve_coeff_in_ring 0⟩ = (x - 1)⁻¹ := by
    have e : (⟨inverse_pair_rational_function_pair_instance_2 0, U.curve_coeff_in_ring 0⟩ : U.A) * (⟨pair_instance_for_rational_functions.x 1, U.coordinate_function_in_set 1⟩ - 1) = 1 :=
      Subtype.ext (show (pair_element_is_X - 1)⁻¹ * (pair_element_is_X - 1) = (1 : pair_instance_for_rational_functions.K) from inv_mul_cancel₀ hX1)
    have e' := congrArg φ e
    rw [map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have hf1 : φ ⟨inverse_pair_rational_function_pair_instance_2 1, U.curve_coeff_in_ring 1⟩ = (x * (x - 1))⁻¹ := by
    have e : (⟨inverse_pair_rational_function_pair_instance_2 1, U.curve_coeff_in_ring 1⟩ : U.A) *
        (⟨pair_instance_for_rational_functions.x 1, U.coordinate_function_in_set 1⟩ * (⟨pair_instance_for_rational_functions.x 1, U.coordinate_function_in_set 1⟩ - 1)) = 1 :=
      Subtype.ext (show (pair_element_is_X * (pair_element_is_X - 1))⁻¹ * (pair_element_is_X * (pair_element_is_X - 1)) = (1 : pair_instance_for_rational_functions.K) from
        inv_mul_cancel₀ (mul_ne_zero hX hX1))
    have e' := congrArg φ e
    rw [map_mul, map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have existence_special_eigenvector : (fun i => φ ⟨pair_instance_for_rational_functions.x i, U.coordinate_function_in_set i⟩) = (![1, x] : Fin 2 → F) := by
    funext i
    change Fin 2 at i
    fin_cases i
    exacts [phi_bound, hφ1]
  have complex_sign_to_zmod2 : (fun i => φ ⟨inverse_pair_rational_function_pair_instance_2 i, U.curve_coeff_in_ring i⟩) = (x * (x - 1))⁻¹ • ![x, 1] := by
    funext i
    fin_cases i
    · show φ ⟨inverse_pair_rational_function_pair_instance_2 0, U.curve_coeff_in_ring 0⟩ = (x * (x - 1))⁻¹ * x
      rw [rational_in_zmultiples_implies_zero]
      field_simp
    · show φ ⟨inverse_pair_rational_function_pair_instance_2 1, U.curve_coeff_in_ring 1⟩ = (x * (x - 1))⁻¹ * 1
      rw [hf1, mul_one]
  have h_witt_cond : ![1, x] = x • ![x⁻¹, 1] := by
    funext i
    fin_cases i
    · show (1 : F) = x * x⁻¹
      rw [mul_inv_cancel₀ hx0]
    · show x = x * 1
      rw [mul_one]
  have complexification_tensor_lift_2 : logHeight ((x * (x - 1))⁻¹ • ![x, 1]) = logHeight₁ x := by
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (mul_ne_zero hx0 j_inv_variant_div)), logHeight₁_eq_logHeight]
  have hL2 : logHeight ![1, x] = logHeight₁ x := by
    rw [h_witt_cond, logHeight_smul_eq_logHeight _ hx0, ← logHeight₁_eq_logHeight, logHeight₁_inv]
  have h_log_height_eq : logHeight (fun i => φ ⟨pair_instance_for_rational_functions.x i, U.coordinate_function_in_set i⟩) = logHeight₁ x := by
    rw [existence_special_eigenvector]
    exact hL2
  have key := hU F hd φ
  rw [complex_sign_to_zmod2, complexification_tensor_lift_2, h_log_height_eq] at key
  have hT := bounded_sequence_inequality hx0 hx1 (fun i => φ ⟨pair_instance_for_rational_functions.x i, U.coordinate_function_in_set i⟩) phi_bound hφ1
  have h_approx_bound_13 : ht x = logHeight₁ x / d := by rw [ht, hd]
  rw [h_approx_bound_13]
  push_cast at key
  have e : (1 - ε) * (logHeight₁ x / d) = logHeight₁ x / d - ε * (logHeight₁ x / d) := by ring
  rw [e]
  linarith

end bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms
