import Proofs.eight_fold_decomposition_transfer

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped Polynomial AlgebraicGeometry

namespace homogenization_vanishing_polynomials

open MvPolynomial

section subalgebra_extension_existence

variable {σ ν : Type}

theorem eval_homogeneous_scalar_mul_gaussian_theta_transformations {H : MvPolynomial σ ℂ} {D : ℕ} (hH : H.IsHomogeneous D)
    (t : ℂ) (y : σ → ℂ) : eval (t • y) H = t ^ D * eval y H := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ i ∈ d.support, d i = D := by
    have := hH (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

def option_double_wrap : Option ν → Option (Option ν) := fun o => o.elim none fun k => some (some k)

theorem option_double_wrap_injective_instance : Function.Injective (option_double_wrap (ν := ν)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [option_double_wrap]

noncomputable def section_variable_assignment :
    MvPolynomial (Option (Option ν)) ℂ →ₐ[ℂ] MvPolynomial (Option ν) ℂ :=
  aeval fun o => o.elim (X none) fun o' => o'.elim 1 fun k => X (some k)

noncomputable def weighted_homogenize (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    MvPolynomial (Option (Option ν)) ℂ :=
  ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename option_double_wrap B) * X (some none) ^ (D - j)

theorem homogenize_is_homogeneous_root_height_bounds_3_2 (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (weighted_homogenize D B).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have := (homogeneousComponent_isHomogeneous j (rename option_double_wrap B)).mul
    ((isHomogeneous_X ℂ (some none : Option (Option ν))).pow (D - j))
  convert this using 1
  rw [Finset.mem_range] at hj
  omega

theorem aeval_rename_renames_back (B : MvPolynomial (Option ν) ℂ) :
    section_variable_assignment (rename option_double_wrap B) = B := by
  rw [section_variable_assignment, aeval_rename]
  convert aeval_X_left_apply B
  funext o
  rcases o with _ | _ <;> rfl

theorem eval_poly_recover {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) :
    section_variable_assignment (weighted_homogenize D B) = B := by
  have e : ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename option_double_wrap B) =
      rename option_double_wrap B := by
    conv_rhs => rw [← sum_homogeneousComponent (rename option_double_wrap B)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun j _ hj => ?_).symm
    · have := totalDegree_rename_le option_double_wrap B
      omega
    · refine homogeneousComponent_eq_zero _ _ ?_
      rw [Finset.mem_range] at hj
      omega
  have one : section_variable_assignment (X (some none) : MvPolynomial (Option (Option ν)) ℂ) = 1 := by
    simp [section_variable_assignment]
  simp only [weighted_homogenize, map_sum, map_mul, map_pow, one, one_pow, mul_one]
  rw [← map_sum, e, aeval_rename_renames_back]

theorem homogenize_degree_of_none_bound (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (weighted_homogenize D B).degreeOf none ≤ B.degreeOf none := by
  classical
  refine (degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun j _ => (degreeOf_mul_le _ _ _).trans ?_)
  have h1 : (homogeneousComponent j (rename option_double_wrap B)).degreeOf none ≤ B.degreeOf none := by
    rw [degreeOf_le_iff]
    intro m hm
    rw [← degreeOf_rename_of_injective option_double_wrap_injective_instance none]
    refine monomial_le_degreeOf _ ?_
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    rw [MvPolynomial.mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  have h2 : (X (some none) ^ (D - j) : MvPolynomial (Option (Option ν)) ℂ).degreeOf none = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
    simp [degreeOf_X]
  omega

theorem eval_homogenize_composition (y : Option (Option ν) → ℂ) (hy : y (some none) = 1)
    (H : MvPolynomial (Option (Option ν)) ℂ) : eval (y ∘ option_double_wrap) (section_variable_assignment H) = eval y H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [section_variable_assignment]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases o with _ | _ | k <;> simp [section_variable_assignment, option_double_wrap, hy]

theorem eval_homogeneous_homogenize_factorization {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (y : Option (Option ν) → ℂ) (hy : y (some none) ≠ 0) :
    eval y H =
      y (some none) ^ D * eval (fun o => y (option_double_wrap o) / y (some none)) (section_variable_assignment H) := by
  have e : y = y (some none) • fun o => y o / y (some none) := funext fun o => by
    simp [mul_div_cancel₀ _ hy]
  conv_lhs => rw [e]
  rw [eval_homogeneous_scalar_mul_gaussian_theta_transformations hH]
  congr 1
  exact (eval_homogenize_composition _ (div_self hy) H).symm

theorem homogeneous_degenerate_map_injective {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (h : section_variable_assignment H = 0) : H = 0 := by
  have : H * X (some none) = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y (some none) = 0
    · rw [hy, mul_zero]
    · rw [eval_homogeneous_homogenize_factorization hH y hy, h, map_zero, mul_zero, zero_mul]
  exact (mul_eq_zero.1 this).resolve_right (X_ne_zero _)

end subalgebra_extension_existence

section hensel_lift_transcendence

variable {ν A : Type} (q : A → Option (Option ν) → ℂ)

noncomputable def normalized_evaluation_point (a : A) (o : Option ν) : ℂ := q a (option_double_wrap o) / q a (some none)

def witt_vanishing_criterion (B : MvPolynomial (Option ν) ℂ) : Prop :=
  ∀ a, q a (some none) ≠ 0 → eval (normalized_evaluation_point q a) B = 0

def exists_nonzero_vanishing_homogeneous (D k : ℕ) : Prop := ∃ Q : MvPolynomial (Option (Option ν)) ℂ,
  Q ≠ 0 ∧ Q.IsHomogeneous D ∧ Q.degreeOf none ≤ k ∧ ∀ a, eval (q a) Q = 0

variable {q}

theorem eval_homogenization_irreducible_component_dimension_3 {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) {a : A}
    (ha : q a (some none) ≠ 0) :
    eval (q a) (weighted_homogenize D B) = q a (some none) ^ D * eval (normalized_evaluation_point q a) B := by
  rw [eval_homogeneous_homogenize_factorization (homogenize_is_homogeneous_root_height_bounds_3_2 D B) _ ha, eval_poly_recover hB]
  rfl

theorem eval_degenerate_map_identity {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) {a : A} (ha : q a (some none) ≠ 0) :
    eval (q a) H = q a (some none) ^ D * eval (normalized_evaluation_point q a) (section_variable_assignment H) :=
  eval_homogeneous_homogenize_factorization hH _ ha

theorem vanishing_is_prime (common : homogeneous_vanishing_height.noetherian_property_homogeneous_vanishing_height q) {B₁ B₂ : MvPolynomial (Option ν) ℂ}
    (h : witt_vanishing_criterion q (B₁ * B₂)) : witt_vanishing_criterion q B₁ ∨ witt_vanishing_criterion q B₂ := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨n₁, n₂⟩ := hn
  simp only [witt_vanishing_criterion, not_forall, exists_prop] at n₁ n₂
  obtain ⟨a₁, h₁, e₁⟩ := n₁
  obtain ⟨a₂, h₂, e₂⟩ := n₂
  let H : Option Bool → MvPolynomial (Option (Option ν)) ℂ := fun t => t.elim (X (some none))
    fun b => cond b (weighted_homogenize B₁.totalDegree B₁) (weighted_homogenize B₂.totalDegree B₂)
  obtain ⟨a, ha⟩ := common (Option Bool) H <| by
    rintro (_ | _ | _)
    · exact ⟨⟨1, isHomogeneous_X _ _⟩, a₁, by simpa [H] using h₁⟩
    · refine ⟨⟨_, homogenize_is_homogeneous_root_height_bounds_3_2 _ _⟩, a₂, ?_⟩
      simp only [H, Option.elim, Bool.cond_false]
      rw [eval_homogenization_irreducible_component_dimension_3 le_rfl h₂]
      exact mul_ne_zero (pow_ne_zero _ h₂) e₂
    · refine ⟨⟨_, homogenize_is_homogeneous_root_height_bounds_3_2 _ _⟩, a₁, ?_⟩
      simp only [H, Option.elim, Bool.cond_true]
      rw [eval_homogenization_irreducible_component_dimension_3 le_rfl h₁]
      exact mul_ne_zero (pow_ne_zero _ h₁) e₁
  have h0 : q a (some none) ≠ 0 := by simpa [H] using ha none
  have n1 := ha (some true)
  have real_combined_power_bound := ha (some false)
  simp only [H, Option.elim, Bool.cond_true, Bool.cond_false] at n1 real_combined_power_bound
  rw [eval_homogenization_irreducible_component_dimension_3 le_rfl h0] at n1 real_combined_power_bound
  have := h a h0
  rw [map_mul] at this
  exact mul_ne_zero (right_ne_zero_of_mul n1) (right_ne_zero_of_mul real_combined_power_bound) this

variable (free : ∀ (Q : MvPolynomial (Option ν) ℂ) n, Q.IsHomogeneous n →
  (∀ a, eval (q a ∘ some) Q = 0) → Q = 0)
include free

theorem base_fibre_nonzero : ∃ a, q a (some none) ≠ 0 := by
  by_contra! h
  exact X_ne_zero (R := ℂ) (none : Option ν)
    (free _ 1 (isHomogeneous_X _ _) fun a => by simpa using h a)

theorem homogenization_vanishes (common : homogeneous_vanishing_height.noetherian_property_homogeneous_vanishing_height q) {D : ℕ}
    {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) (ratio_le_sum_cross : witt_vanishing_criterion q B) (a : A) :
    eval (q a) (weighted_homogenize D B) = 0 := by
  by_contra h
  obtain ⟨a', ha'⟩ := common Bool (fun t => cond t (weighted_homogenize D B) (X (some none))) <| by
    rintro (_ | _)
    · obtain ⟨a₀, h₀⟩ := base_fibre_nonzero free
      exact ⟨⟨1, isHomogeneous_X _ _⟩, a₀, by simpa using h₀⟩
    · exact ⟨⟨D, homogenize_is_homogeneous_root_height_bounds_3_2 D B⟩, a, h⟩
  have h0 : q a' (some none) ≠ 0 := by simpa using ha' false
  have := ha' true
  simp only [Bool.cond_true] at this
  rw [eval_homogenization_irreducible_component_dimension_3 hB h0, ratio_le_sum_cross a' h0, mul_zero] at this
  exact this rfl

theorem no_vanishing_at_degree_zero (D : ℕ) : ¬exists_nonzero_vanishing_homogeneous q D 0 := by
  rintro ⟨Q, elliptic_curve_axioms, hQ, d0, ratio_le_sum_cross⟩
  obtain ⟨R, rfl⟩ := exists_rename_eq_of_vars_subset_range Q some (Option.some_injective _)
    fun o ho => by
      rcases o with _ | o
      · exact absurd (Nat.le_zero.1 d0) (mem_vars_iff_degreeOf_ne_zero.1 (Finset.mem_coe.1 ho))
      · exact ⟨o, rfl⟩
  refine elliptic_curve_axioms ?_
  rw [free R D ((IsHomogeneous.rename_isHomogeneous_iff (Option.some_injective _)).1 hQ)
    fun a => by simpa only [eval_rename] using ratio_le_sum_cross a, map_zero]

theorem degreeOf_none_lower_bound (common : homogeneous_vanishing_height.noetherian_property_homogeneous_vanishing_height q) {D k : ℕ}
    (hk : ∀ j < k, ¬exists_nonzero_vanishing_homogeneous q D j) {B : MvPolynomial (Option ν) ℂ} (e_base_sequence : B ≠ 0)
    (hB : B.totalDegree ≤ D) (ratio_le_sum_cross : witt_vanishing_criterion q B) : k ≤ B.degreeOf none := by
  by_contra! h
  exact hk _ h ⟨weighted_homogenize D B, fun e => e_base_sequence (by rw [← eval_poly_recover hB, e, map_zero]),
    homogenize_is_homogeneous_root_height_bounds_3_2 D B, homogenize_degree_of_none_bound D B,
    homogenization_vanishes free common hB ratio_le_sum_cross⟩

end hensel_lift_transcendence

theorem homogeneous_coefficient_decomposition {κ : Type} [Fintype κ] (d : ℕ) : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous d →
    ∃ ρ : (Fin d → κ) → ℂ, Q = ∑ m, C (ρ m) * ∏ j, X (m j) ∧
      ∀ m, ρ m ≠ 0 → (∑ j, Finsupp.single (m j) 1) ∈ Q.support := by
  classical
  induction d with
  | zero =>
    intro Q hQ
    obtain ⟨c, rfl⟩ : ∃ c, Q = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hQ)⟩
    refine ⟨fun _ => c, by simp, fun m hm => ?_⟩
    simpa [MvPolynomial.mem_support_iff] using hm
  | succ d ih =>
    intro Q hQ
    choose ρ hρ hs using fun i => ih (pderiv i Q) hQ.pderiv
    refine ⟨fun m => ((d + 1 : ℕ) : ℂ)⁻¹ * ρ (m 0) (Fin.tail m), ?_, fun m hm => ?_⟩
    · have e : Q = C ((d + 1 : ℕ) : ℂ)⁻¹ * ∑ i, X i * pderiv i Q := by
        rw [hQ.sum_X_mul_pderiv, nsmul_eq_mul, ← mul_assoc,
          ← map_natCast (C : ℂ →+* MvPolynomial κ ℂ), ← C_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 d.succ_ne_zero), C_1, one_mul]
      rw [e, ← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hρ i, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, C_mul]
      change _ = C _ * C (ρ i m) * _
      ring
    · have h := hs (m 0) (Fin.tail m) (right_ne_zero_of_mul hm)
      rw [MvPolynomial.mem_support_iff, coeff_pderiv] at h
      rw [MvPolynomial.mem_support_iff]
      convert left_ne_zero_of_mul h using 2
      rw [Fin.sum_univ_succ, add_comm]
      rfl

open Polynomial in
theorem minimal_vanishing_polynomial_separable {R K : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field K]
    [CharZero K] [Algebra R K] [IsFractionRing R K] (V : R[X] → Prop) (t : R[X] → ℕ) {D k : ℕ}
    (var_index_eq : 0 < k) (hV : ∀ A B, V (A * B) → V A ∨ V B)
    (ht : ∀ A B, A ≠ 0 → B ≠ 0 → t (A * B) = t A + t B)
    (least : ∀ A, A ≠ 0 → t A ≤ D → V A → k ≤ A.natDegree) {P : R[X]} (P0 : P ≠ 0)
    (eval_zero_iff : t P ≤ D) (pair_integer_valuations : V P) (hk : P.natDegree ≤ k) :
    0 < P.natDegree ∧ (P.map (algebraMap R K)).Separable := by
  let _ := Classical.arbitrary (NormalizedGCDMonoid R)
  have e := P.eq_C_content_mul_primPart
  have c0 : P.content ≠ 0 := Polynomial.content_eq_zero_iff.not.2 P0
  have C0 : Polynomial.C P.content ≠ 0 := Polynomial.C_ne_zero.2 c0
  have p0 := P.primPart_ne_zero
  have matrix_product_identity_with_ratios := ht _ _ C0 p0
  rw [← e] at matrix_product_identity_with_ratios
  have prim := P.isPrimitive_primPart
  have hd := P.natDegree_primPart
  have bound_upper_root_height_bounds_3 := least P P0 eval_zero_iff pair_integer_valuations
  have h_v_prim_part : V P.primPart := (hV _ _ (e ▸ pair_integer_valuations)).resolve_left fun h => by
    have := least _ C0 (by omega) h
    rw [Polynomial.natDegree_C] at this
    omega
  have join_adjoin_refinement : Irreducible P.primPart := by
    refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      omega
    · have e_two_arg_function : A ≠ 0 := by rintro rfl; rw [zero_mul] at hAB; exact p0 hAB
      have e_base_sequence : B ≠ 0 := by rintro rfl; rw [mul_zero] at hAB; exact p0 hAB
      have coeff_valuation_bound := ht _ _ e_two_arg_function e_base_sequence
      have h_nat_degree_mul := natDegree_mul e_two_arg_function e_base_sequence
      rw [← hAB] at coeff_valuation_bound h_nat_degree_mul
      have unit : ∀ E F : R[X], P.primPart = E * F → F.natDegree = 0 → IsUnit F :=
        fun E F h hF => by
          have lift_upper_half_plane := Polynomial.eq_C_of_natDegree_eq_zero hF
          rw [lift_upper_half_plane]
          refine Polynomial.isUnit_C.2 (prim _ ?_)
          rw [h]
          exact dvd_mul_of_dvd_right ⟨1, by rw [mul_one]; exact lift_upper_half_plane⟩ E
      rcases hV _ _ (hAB ▸ h_v_prim_part) with h | h
      · have := least A e_two_arg_function (by omega) h
        exact Or.inr (unit A B hAB (by omega))
      · have := least B e_base_sequence (by omega) h
        exact Or.inl (unit B A (hAB.trans (mul_comm A B)) (by omega))
  refine ⟨var_index_eq.trans_le bound_upper_root_height_bounds_3, ?_⟩
  have sep := ((prim.irreducible_iff_irreducible_map_fraction_map (K := K)).1 join_adjoin_refinement).separable
  rw [e, Polynomial.map_mul, Polynomial.map_C]
  refine sep.of_dvd ((Polynomial.isUnit_C.2 ?_).mul_left_dvd.2 dvd_rfl)
  exact ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 c0).isUnit

theorem option_eval2_eq_aeval {ν R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : ν → S)
    (t : S) (B : MvPolynomial (Option ν) R) :
    (optionEquivLeft R ν B).eval₂ (aeval x).toRingHom t = aeval (fun o => o.elim t x) B := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p r hp hr => simp only [map_add, Polynomial.eval₂_add, hp, hr]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

end homogenization_vanishing_polynomials

open homogenization_vanishing_polynomials MvPolynomial in
theorem polynomial_construction_with_height_bound_instance : polynomial_construction_with_height_bound := by
  intro _ G M L _ z hz M₀ hM f i hf δ
  classical
  let e : Option (Option (Fin G)) → extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4 := fun o => o.elim i f
  let q : V (Fin G) → Option (Option (Fin G)) → ℂ := fun a => evaluation_2 4 z.Ω a ∘ e
  have even : Even 4 := by decide
  have common : homogeneous_vanishing_height.noetherian_property_homogeneous_vanishing_height q := homogeneous_vanishing_height.injective_map_on_support z.symm_implies even e
  have free : ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (q a ∘ some) Q = 0) → Q = 0 := hf
  have zmodq_module_extension : ∃ k, exists_nonzero_vanishing_homogeneous q δ k := by
    obtain ⟨Q, elliptic_curve_axioms, hQ, ratio_le_sum_cross⟩ := homogeneous_vanishing_height.zmodq_module_extension z.symm_implies even four_ne_zero e
    exact ⟨δ, Q, elliptic_curve_axioms, hQ, (degreeOf_le_totalDegree _ _).trans hQ.totalDegree_le, ratio_le_sum_cross⟩
  set k := Nat.find zmodq_module_extension
  obtain ⟨Q₀, h_find_spec_4, prod_monic, h_find_spec_result, h_find_spec_2⟩ := Nat.find_spec zmodq_module_extension
  have var_index_eq : 0 < k := Nat.pos_of_ne_zero fun h =>
    no_vanishing_at_degree_zero free δ (h ▸ Nat.find_spec zmodq_module_extension)
  have least : ∀ B : MvPolynomial (Option (Fin G)) ℂ, B ≠ 0 → B.totalDegree ≤ δ →
      witt_vanishing_criterion q B → k ≤ B.degreeOf none := fun B e_base_sequence hB ratio_le_sum_cross =>
    degreeOf_none_lower_bound free common (fun j hj => Nat.find_min zmodq_module_extension hj) e_base_sequence hB ratio_le_sum_cross
  obtain ⟨ρ, h_rho_5, h_vanishing_height⟩ := homogeneous_coefficient_decomposition δ Q₀ prod_monic
  obtain ⟨y₀, hy₀⟩ : ∃ y, eval y Q₀ ≠ 0 := by
    by_contra! h
    exact h_find_spec_4 (MvPolynomial.funext fun y => by simp [h y])
  choose x hx hh using height_bounded_proportional_point_exists G 4 M L z M₀ (dvd_trans (dvd_mul_right 4 _) hM)
  let homogeneous_independent_count_bound : (Fin δ → Option (Option (Fin G))) → ℕ := fun m => ∑ j, Finsupp.single (m j) 1 none
  let r : ((Fin G → ℤ) × (Fin G → ℤ)) ⊕ {m // k < homogeneous_independent_count_bound m} → (Fin δ → Option (Option (Fin G))) → L :=
    Sum.elim (fun l m => ∏ j, x l (e (m j))) fun m' m => if m = m'.1 then 1 else 0
  have scale : ∀ l, ∃ c : ℂ, c ≠ 0 ∧ ∀ m : Fin δ → Option (Option (Fin G)),
      ∏ j, q (main_result_degree_four M l) (m j) = c ^ δ * z.i (∏ j, x l (e (m j))) := fun l => by
    obtain ⟨c, c0, hc⟩ := hx l
    refine ⟨c, c0, fun m => ?_⟩
    simp only [q, Function.comp_apply, hc, Pi.smul_apply, smul_eq_mul, map_prod,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨v, v1, v2, -, bound_g_by_beta_J⟩ := homogeneous_vanishing_height.rational_null_vector_with_bounded_height z.i r (h := δ * logHeight z.y)
    (mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (by
      rintro (l | ⟨m', hm'⟩)
      · refine (homogeneous_vanishing_height.log_height_product_bound_homogeneous_vanishing_height fun _ : Fin δ => x l ∘ e).trans ?_
        refine (Finset.sum_le_sum fun _ _ => (logHeight_comp_le e (x l)).trans (hh l)).trans ?_
        simp
      · have phi_preserves_sum_condition : (r (Sum.inr ⟨m', hm'⟩)) ^ 3 = r (Sum.inr ⟨m', hm'⟩) := funext fun m => by
          simp only [r, Sum.elim_inr, Pi.pow_apply]
          split_ifs <;> norm_num
        have := logHeight_pow (r (Sum.inr ⟨m', hm'⟩)) 3
        rw [phi_preserves_sum_condition, Nat.cast_ofNat] at this
        have : logHeight (r (Sum.inr ⟨m', hm'⟩)) = 0 := by linarith
        rw [this]
        exact mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (fun m => ∏ j, y₀ (m j)) ρ
    (by
      rintro (l | ⟨m', hm'⟩)
      · obtain ⟨c, c0, hc⟩ := scale l
        have h := h_find_spec_2 (main_result_degree_four M l)
        rw [h_rho_5] at h
        simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at h
        simp_rw [hc] at h
        refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero δ c0)
        rw [Finset.mul_sum, ← h]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [r, Sum.elim_inl]
        ring
      · simp only [r, Sum.elim_inr, apply_ite z.i, map_one, map_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_contra hρ
        have := (monomial_le_degreeOf none (h_vanishing_height m' hρ)).trans h_find_spec_result
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at this
        exact absurd this (not_le.2 hm'))
    (by
      rw [h_rho_5] at hy₀
      simpa using hy₀)
  have h_vanishing_fiber : ∀ m, k < homogeneous_independent_count_bound m → v m = 0 := fun m hm => by
    simpa [r] using v1 (Sum.inr ⟨m, hm⟩)
  have hzi : ∀ c : L, z.i c = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (c : algebraic_closure_Q_galois_stabilizer_arithmetic) := fun c => by rw [hz]; rfl
  let shifted_polynomial_power : MvPolynomial (Option (Option (Fin G))) ℂ := ∑ m, C (z.i (v m)) * ∏ j, X (m j)
  have h_q_exists_7 : shifted_polynomial_power.IsHomogeneous δ := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul
    (by simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ (m j)) _
  have h_shifted_poly_ne_zero : shifted_polynomial_power ≠ 0 := fun h => v2 (by simpa [shifted_polynomial_power] using congrArg (eval y₀) h)
  have h_eval_q_zero : ∀ a, eval (q a) shifted_polynomial_power = 0 := fun a => by
    have := homogeneous_vanishing_height.density_extension_from_special_points weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3 z.symm_implies even M₀ hM e
      (fun m => z.i (v m)) (fun l => by
        obtain ⟨c, c0, hc⟩ := scale l
        have h := congrArg z.i (v1 (Sum.inl l))
        simp only [r, Sum.elim_inl, map_sum, map_mul, map_zero] at h
        have hc' : ∀ m : Fin δ → Option (Option (Fin G)),
            ∏ j, evaluation_2 4 z.Ω (main_result_degree_four M l) (e (m j)) = c ^ δ * z.i (∏ j, x l (e (m j))) := hc
        change ∑ m, z.i (v m) * ∏ j, evaluation_2 4 z.Ω (main_result_degree_four M l) (e (m j)) = 0
        simp_rw [hc', mul_left_comm _ (c ^ δ), ← Finset.mul_sum, h, mul_zero]) a
    simpa [shifted_polynomial_power, q] using this
  let galois_representation_structure_sigma_decomposition_and_lattice : MvPolynomial (Option (Fin G)) algebraic_closure_Q_galois_stabilizer_arithmetic :=
    ∑ m, C (v m : algebraic_closure_Q_galois_stabilizer_arithmetic) * ∏ j, (m j).elim (X none) fun o => o.elim 1 fun k => X (some k)
  have h_option_equiv : optionEquivLeft algebraic_closure_Q_galois_stabilizer_arithmetic (Fin G) galois_representation_structure_sigma_decomposition_and_lattice = constraint_vector v := by
    simp only [galois_representation_structure_sigma_decomposition_and_lattice, constraint_vector, map_sum, map_mul, map_prod, optionEquivLeft_C]
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  have map_eq_shifted : map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) galois_representation_structure_sigma_decomposition_and_lattice = section_variable_assignment shifted_polynomial_power := by
    simp only [galois_representation_structure_sigma_decomposition_and_lattice, shifted_polynomial_power, map_sum, map_mul, map_C, map_prod, hzi]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [section_variable_assignment, aeval_C]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp
  have h_witt_vanishing : witt_vanishing_criterion q (map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) galois_representation_structure_sigma_decomposition_and_lattice) := fun a ha => by
    have := h_eval_q_zero a
    rw [eval_degenerate_map_identity h_q_exists_7 ha, ← map_eq_shifted] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ha)
  have decomp_nonzero : galois_representation_structure_sigma_decomposition_and_lattice ≠ 0 := fun h =>
    h_shifted_poly_ne_zero (homogeneous_degenerate_map_injective h_q_exists_7 (by rw [← map_eq_shifted, h, map_zero]))
  have total_degree_le_delta : galois_representation_structure_sigma_decomposition_and_lattice.totalDegree ≤ δ := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun j _ => (?_ : _ ≤ 1)).trans (by simp))
    rcases m j with _ | _ | k <;> simp [totalDegree_X]
  have vec_val_pair : (constraint_vector v).natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
    by_cases hm : v m = 0
    · simp [hm]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine le_trans (Finset.sum_le_sum fun j _ => (?_ : _ ≤ Finsupp.single (m j) 1 none)) ?_
    · rcases m j with _ | _ | k <;> simp
    · exact not_lt.1 (mt (h_vanishing_fiber m) hm)
  have inj := (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ).injective
  let back := (optionEquivLeft algebraic_closure_Q_galois_stabilizer_arithmetic (Fin G)).symm
  have h_degree_bound_6 : ∀ A : (MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic)[X], A ≠ 0 → (back A).totalDegree ≤ δ →
      witt_vanishing_criterion q (map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) (back A)) → k ≤ A.natDegree := by
    intro A e_two_arg_function action_e_n_k_definable ratio_le_sum_cross
    have e_base_sequence : map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) (back A) ≠ 0 := by
      rw [Ne, ← map_zero (map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ)), (map_injective _ inj).eq_iff]
      simpa [back] using e_two_arg_function
    have t : (map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) (back A)).totalDegree ≤ δ :=
      le_trans (Finset.sup_mono (support_map_subset _ _)) action_e_n_k_definable
    have d : (map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) (back A)).degreeOf none ≤ (back A).degreeOf none :=
      degreeOf_le_iff.2 fun m hm => monomial_le_degreeOf _ (support_map_subset _ _ hm)
    have := (least _ e_base_sequence t ratio_le_sum_cross).trans d
    rwa [← natDegree_optionEquivLeft, AlgEquiv.apply_symm_apply] at this
  have sep := minimal_vanishing_polynomial_separable (K := FractionRing (MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic))
    (fun A => witt_vanishing_criterion q (map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) (back A))) (fun A => (back A).totalDegree) var_index_eq
    (fun A B h => vanishing_is_prime common (by simpa only [map_mul] using h))
    (fun A B e_two_arg_function e_base_sequence => by
      simp only [map_mul]
      exact totalDegree_mul_of_isDomain (by simpa [back] using e_two_arg_function) (by simpa [back] using e_base_sequence))
    h_degree_bound_6 (P := constraint_vector v) (by rw [← h_option_equiv]; simpa using decomp_nonzero)
    (by rw [← h_option_equiv, AlgEquiv.symm_apply_apply]; exact total_degree_le_delta)
    (by rw [← h_option_equiv, AlgEquiv.symm_apply_apply]; exact h_witt_vanishing) vec_val_pair
  refine ⟨v, sep, ?_, fun b hb => ?_⟩
  · refine bound_g_by_beta_J.trans (le_of_eq ?_)
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  · rw [← h_option_equiv, option_eval2_eq_aeval, aeval_def, eval₂_eq_eval_map]
    convert h_witt_vanishing (((4 : ℕ) : ℝ) • b) hb using 2
    congr 1
    funext o
    rcases o with _ | k <;> rfl

end matrix_quadratic_forms_2.field_jacobian_criterion_main
