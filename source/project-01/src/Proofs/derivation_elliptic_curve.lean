import Mathlib
import Proofs.cross_product_omega_span

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.S.derivation_elliptic_curve_identities

open ideal_geometry_conjectures.S

noncomputable section

theorem derivation_of_nat_cast_is_zero {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : A)) = 0 := by
  rw [← Nat.cast_ofNat (R := A) (n := n)]
  exact D.map_natCast _

theorem fourier_transform_sum_a_identity {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (d : Derivation C K K)
    (l : K) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    d (elliptic_torsion_conjecture.a l) = -(2 * l - 1) / (2 * l ^ 2 * (l - 1) ^ 2) * d l := by
  have h_coeff_eq_13 : l - 1 ≠ 0 := sub_ne_zero.2 h1
  simp only [elliptic_torsion_conjecture.a, Derivation.leibniz_div, Derivation.map_one_eq_zero, Derivation.leibniz,
    map_sub, derivation_of_nat_cast_is_zero, smul_eq_mul]
  field_simp
  ring

theorem derivation_of_half_is_zero {C K : Type} [Field C] [Field K] [Algebra C K] (d : Derivation C K K) :
    d (1 / 2 : K) = 0 := by
  rw [Derivation.leibniz_div, Derivation.map_one_eq_zero, derivation_of_nat_cast_is_zero]
  simp

theorem derivation_elliptic_curve_single_root_derivation_elliptic_curve_identities : ideal_geometry_conjectures.S.derivation_elliptic_curve_single_root_derivation_bracket_main_results := by
  intro C F _ _ _ _ D t P Q R e hQR hP hQ hR he
  have hd := congrArg D he
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivation_of_nat_cast_is_zero, map_zero,
    smul_eq_mul, nsmul_eq_mul, hQ, hR] at hd
  have kernel_nonzero : e ^ 2 - Q ≠ 0 := by
    intro h0
    apply hQR
    linear_combination (-(Q ^ 2 + Q * e ^ 2 + e ^ 4)) * h0 - (R + e ^ 3) * (he - 3 * e * h0) / 2
  have key : (e ^ 2 - Q) * (D e - D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)) = 0 := by
    linear_combination hd / 3 - D t * (2 * P + 2 * e) * he
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h kernel_nonzero
  · exact sub_eq_zero.1 h

theorem omega_vanishes_under_derivation_relations_derivation_elliptic_curve_identities : ideal_geometry_conjectures.S.omega_vanishes_under_derivation_relations_derivation_bracket_main_results := by
  intro C K _ _ _ _ t l s r δ hs ht hss hr
  ext j
  fin_cases j <;> simp only [omega, ht, hss, hr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] <;> field_simp <;> ring

theorem matrix_det_one_half : ideal_geometry_conjectures.S.transition_matrix_determinant_is_one_half := by
  intro K _ _ t s r hs
  simp [transition_matrix_derivation_bracket_main_results, Matrix.det_fin_three]
  field_simp
  ring

theorem matrix_vec_identity : ideal_geometry_conjectures.S.transition_matrix_vector_product_identity := by
  intro K _ _ t s r hs
  ext j
  fin_cases j <;> simp [transition_matrix_mul, transition_matrix_derivation_bracket_main_results, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem omega_linearity_derivation_elliptic_curve_identities : ideal_geometry_conjectures.S.omega_linearity_derivation_bracket_main_results := by
  intro C K _ _ _ _ t l s r f δ δ'
  ext j
  fin_cases j <;> simp [omega] <;> ring

theorem derivation_on_adjoin_linear_map {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) (f : L) : restrict_derivation_derivation_bracket_main_results D L lam f = lam (D (f : F)) :=
  rfl

theorem derivation_kernel_intermediate_field_result : ideal_geometry_conjectures.S.derivation_kernel_intermediate_field_derivation_bracket_main_results := by
  intro C F _ _ _ D existence_of_differentiable_determinant_function L ⟨f, h_diff_det_2, hf⟩
  constructor
  · obtain ⟨lam, is_homogeneous_5⟩ : ∃ lam : Module.Dual L F, lam (D f) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf ((Module.forall_dual_apply_eq_zero_iff L (D f)).1 h)
    refine ⟨lam, fun h0 => is_homogeneous_5 ?_⟩
    have h1 := congrArg (fun d : Derivation C L L => d ⟨f, h_diff_det_2⟩) h0
    simpa [derivation_on_adjoin_linear_map] using h1
  · intro g hg
    have h_valuation_bound_5 : D (g : F) = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff L (D (g : F))).1
      intro lam
      have h1 := hg lam
      rwa [derivation_on_adjoin_linear_map] at h1
    obtain ⟨c, hc⟩ := existence_of_differentiable_determinant_function g h_valuation_bound_5
    exact ⟨c, Subtype.ext hc⟩

theorem cross_product_matrix_formula {R : Type} [CommRing R] (p : Fin 3 → R) :
    cross_product_matrix_derivation_bracket_main_results p = !![-p 1, p 0, 0; -2 * p 2, 0, 2 * p 0; 0, -p 2, p 1] := by
  ext j m
  fin_cases j <;> fin_cases m <;> simp [cross_product_matrix_derivation_bracket_main_results, single_element, Pi.single_apply]

theorem omega_bracket_identity_result : ideal_geometry_conjectures.S.omega_bracket_identity := by
  intro C K _ _ _ _ t l s r δ δ' hs h_last_bound_2 l_ne_one
  have h_l_ne_one : l - 1 ≠ 0 := sub_ne_zero.2 l_ne_one
  have ha := fourier_transform_sum_a_identity δ l h_last_bound_2 l_ne_one
  have ha' := fourier_transform_sum_a_identity δ' l h_last_bound_2 l_ne_one
  ext j
  fin_cases j <;> simp [omega, single_element, Derivation.commutator_apply] <;>
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_of_nat_cast_is_zero, derivation_of_half_is_zero,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, ha, ha'] <;>
    simp only [elliptic_torsion_conjecture.a] <;> field_simp <;> ring

theorem derivation_map_rule_result : ideal_geometry_conjectures.S.derivation_map_rule := by
  intro C K _ _ _ _ t l s r δ hs h_last_bound_2 l_ne_one
  have h_l_ne_one : l - 1 ≠ 0 := sub_ne_zero.2 l_ne_one
  rw [cross_product_matrix_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transition_matrix_derivation_bracket_main_results, elliptic_torsion_conjecture.M.matrix_from_element_and_half, elliptic_torsion_conjecture.M.sl3_matrix_from_parameters, omega, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_of_nat_cast_is_zero, derivation_of_half_is_zero,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]) <;>
    (try simp only [elliptic_torsion_conjecture.a]) <;> (try field_simp) <;> ring

theorem derivation_elliptic_curve_three_roots_result : ideal_geometry_conjectures.S.derivation_elliptic_curve_three_roots := by
  intro C F _ _ _ _ D t P Q R e0 e1 e2 hQR hP hQ hR h0 h1 h2 height_zero_one_bound h_height_bound_24 h12
  have elliptic_curve_identities := derivation_elliptic_curve_single_root_derivation_elliptic_curve_identities C F D t P Q R e0 hQR hP hQ hR h0
  have curve_identities := derivation_elliptic_curve_single_root_derivation_elliptic_curve_identities C F D t P Q R e1 hQR hP hQ hR h1
  have h_elliptic_identities := derivation_elliptic_curve_single_root_derivation_elliptic_curve_identities C F D t P Q R e2 hQR hP hQ hR h2
  have u0 : e1 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm height_zero_one_bound)
  have v0 : e2 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm h_height_bound_24)
  have kronecker_delta_index : e2 - e1 ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have quad_eq_three_q : e0 ^ 2 + e0 * e1 + e1 ^ 2 = 3 * Q := by
    have h3 : (e0 - e1) * (e0 ^ 2 + e0 * e1 + e1 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h1
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 height_zero_one_bound)
    linear_combination h4
  have e0_e2_identity : e0 ^ 2 + e0 * e2 + e2 ^ 2 = 3 * Q := by
    have h3 : (e0 - e2) * (e0 ^ 2 + e0 * e2 + e2 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h_height_bound_24)
    linear_combination h4
  have hsum : e2 = -e0 - e1 := by
    have h3 : (e1 - e2) * (e0 + e1 + e2) = 0 := by linear_combination quad_eq_three_q - e0_e2_identity
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h12)
    linear_combination h4
  have hQe : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -quad_eq_three_q / 3
  have r_expression : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
  have hl : scaled_root_difference e0 e1 e2 = (e2 - e0) / (e1 - e0) := by unfold scaled_root_difference inverse_root_difference; ring
  have l_ne_one : scaled_root_difference e0 e1 e2 - 1 = (e2 - e1) / (e1 - e0) := by
    rw [hl]; field_simp; ring
  have ha : elliptic_torsion_conjecture.a (scaled_root_difference e0 e1 e2) = (e1 - e0) ^ 2 / (2 * (e2 - e0) * (e2 - e1)) := by
    unfold elliptic_torsion_conjecture.a; rw [l_ne_one, hl]; field_simp
  have hr : weighted_expression P e0 e1 e2 = P / (e1 - e0) - (2 * ((e2 - e0) / (e1 - e0)) - 1) / 3 := by
    unfold weighted_expression inverse_root_difference; rw [hl]; ring
  have hs : inverse_root_difference e0 e1 = 1 / (e1 - e0) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact one_div_ne_zero u0
  · rw [hl]; exact div_ne_zero v0 u0
  · intro h
    have h3 := l_ne_one
    rw [h, sub_self] at h3
    exact div_ne_zero kronecker_delta_index u0 h3.symm
  · rw [ha, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_of_nat_cast_is_zero, derivation_of_half_is_zero,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, elliptic_curve_identities, curve_identities, h_elliptic_identities, hP]
    field_simp
    subst hsum
    subst r_expression
    subst hQe
    ring
  · rw [ha, hr, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_of_nat_cast_is_zero, derivation_of_half_is_zero,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, elliptic_curve_identities, curve_identities, h_elliptic_identities, hP]
    field_simp
    subst hsum
    subst r_expression
    subst hQe
    ring
  · rw [ha, hr, hl]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_of_nat_cast_is_zero, derivation_of_half_is_zero,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, elliptic_curve_identities, curve_identities, h_elliptic_identities, hP]
    field_simp
    subst hsum
    subst r_expression
    subst hQe
    ring
  · have hd : Q ^ 3 - R ^ 2 ≠ 0 := sub_ne_zero.2 hQR
    unfold j_invariant_like
    rw [l_ne_one, hl]
    field_simp
    subst hsum
    subst r_expression
    subst hQe
    ring

theorem transcendence_degree_monotone_derivation_elliptic_curve_identities {C E : Type} [Field C] [Field E] [Algebra C E] (A B : Set E)
    (h : ∀ a ∈ A, IsAlgebraic (Algebra.adjoin C B) a) : rank_in_subset C A ≤ rank_in_subset C B := by
  unfold rank_in_subset
  calc (AlgebraicIndependent.matroid C E).eRk A
      ≤ (AlgebraicIndependent.matroid C E).eRk ((AlgebraicIndependent.matroid C E).closure B) := by
        apply Matroid.eRk_mono
        intro a ha
        rw [AlgebraicIndependent.matroid_closure_eq]
        exact h a ha
    _ = (AlgebraicIndependent.matroid C E).eRk B := Matroid.eRk_closure_eq _ _

theorem nontrivial_element_algebraic {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E] {l : E}
    (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) (S : Subalgebra C E) (hx : j_invariant_like l ∈ S) : IsAlgebraic S l := by
  have h_l_ne_one : l - 1 ≠ 0 := sub_ne_zero.2 l_ne_one
  let valid_pair_predicate : S := ⟨j_invariant_like l, hx⟩
  refine ⟨256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
    Polynomial.C valid_pair_predicate * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2, ?_, ?_⟩
  · intro h
    have h1 := congrArg (Polynomial.eval 0) h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_zero,
      Polynomial.eval_ofNat] at h1
    have h2 := congrArg (fun z : S => (z : E)) h1
    norm_num at h2
  · simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, map_ofNat]
    show 256 * (l ^ 2 - l + 1) ^ 3 - j_invariant_like l * l ^ 2 * (l - 1) ^ 2 = 0
    unfold j_invariant_like
    field_simp
    ring

theorem range_encard_le_card {ι F : Type} [Fintype ι] (s : ι → F) :
    (Set.range s).encard ≤ (Fintype.card ι : ℕ∞) := by
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

theorem transcendence_degree_j_function_bound_result : ideal_geometry_conjectures.S.transcendence_degree_j_function_bound := by
  intro C F _ _ _ _ ι _ t l s r x h_last_bound_2 l_ne_one hx
  have rank_subset_le : rank_in_subset C (Set.range l) ≤ rank_in_subset C (Set.range x) := by
    apply transcendence_degree_monotone_derivation_elliptic_curve_identities
    rintro _ ⟨i, rfl⟩
    exact nontrivial_element_algebraic (h_last_bound_2 i) (l_ne_one i) _ (by rw [← hx i]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hs : rank_in_subset C (Set.range s) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (range_encard_le_card s)
  have hr : rank_in_subset C (Set.range r) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (range_encard_le_card r)
  unfold rank_in_subset at *
  set M := AlgebraicIndependent.matroid C F
  calc M.eRk (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r)
      ≤ M.eRk (Set.range t ∪ Set.range l ∪ Set.range s) + M.eRk (Set.range r) :=
        Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t ∪ Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range x) + Fintype.card ι + Fintype.card ι := by
        gcongr
    _ = M.eRk (Set.range t) + M.eRk (Set.range x) + 2 * (Fintype.card ι : ℕ∞) := by ring

theorem cubic_has_three_distinct_roots {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (Q R : Ω)
    (hQR : Q ^ 3 ≠ R ^ 2) :
    ∃ e0 e1 : Ω, e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 ∧ e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 ∧
      (-e0 - e1) ^ 3 - 3 * Q * (-e0 - e1) + 2 * R = 0 ∧ e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧
      e1 ≠ -e0 - e1 := by
  have h_poly_expr : (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R) :
      Polynomial Ω).degree = 3 := by compute_degree!
  obtain ⟨e0, he0⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R))
    (by rw [h_poly_expr]; exact ne_of_beq_false rfl)
  have h0 : e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 := by
    have h := he0
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have modular_difference_expression_derivative : (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q) :
      Polynomial Ω).degree = 2 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q))
    (by rw [modular_difference_expression_derivative]; exact ne_of_beq_false rfl)
  have hq : e1 ^ 2 + e0 * e1 + (e0 ^ 2 - 3 * Q) = 0 := by
    have h := he1
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have key : Q ^ 3 - R ^ 2 = (e0 - e1) ^ 2 * (e0 + 2 * e1) ^ 2 * (2 * e0 + e1) ^ 2 / 108 := by
    have hQ : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -hq / 3
    have hR : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
    rw [hR, hQ]
    ring
  refine ⟨e0, e1, h0, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e1 - e0) * hq + h0
  · linear_combination (-e0 - e1 - e0) * hq + h0
  · intro h
    apply hQR
    rw [h] at key
    linear_combination key
  · intro h
    have h' : e1 = -2 * e0 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key
  · intro h
    have h' : e0 = -2 * e1 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key

theorem alg_closed_algebraic_in_base_derivation_elliptic_curve_identities {C E : Type} [Field C] [IsAlgClosed C] [Field E] [Algebra C E] (x : E)
    (h : IsAlgebraic C x) : ∃ c : C, algebraMap C E c = x :=
  RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one C x
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible h.isIntegral)))

theorem transcendence_degree_preserved_by_alg_hom (h_aeval_invariance : ideal_geometry_conjectures.S.transcendence_degree_aeval_invariance) {C A B : Type} [Field C] [Field A] [Field B] [Algebra C A]
    [Algebra C B] (φ : A →ₐ[C] B) (S : Set A) : rank_in_subset C (φ '' S) = rank_in_subset C S := by
  have h := h_aeval_invariance C A B A id (fun a => φ a) (fun p => by
    have e : φ (MvPolynomial.aeval id p) = MvPolynomial.aeval (fun i => φ (id i)) p := by
      rw [← MvPolynomial.comp_aeval]; rfl
    rw [show MvPolynomial.aeval (fun a => φ a) p = MvPolynomial.aeval (fun i => φ (id i)) p from rfl,
      ← e, map_eq_zero_iff φ φ.toRingHom.injective]) S
  simpa [Set.image_id] using h.symm

theorem adjoin_elements_algebraic_derivation_elliptic_curve_identities {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E) (y : E)
    (hy : y ∈ IntermediateField.adjoin C G) : IsAlgebraic (Algebra.adjoin C G) y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact isAlgebraic_zero
  · let eta_to_fourth : Algebra.adjoin C G := ⟨s, hs⟩
    let wrap_relation_as_code : Algebra.adjoin C G := ⟨r, hr⟩
    refine ⟨Polynomial.C eta_to_fourth * Polynomial.X - Polynomial.C wrap_relation_as_code, ?_, ?_⟩
    · intro h
      have hc : (Polynomial.C eta_to_fourth * Polynomial.X - Polynomial.C wrap_relation_as_code).coeff 1 = eta_to_fourth := by simp
      rw [h, Polynomial.coeff_zero] at hc
      have h2 := congrArg (fun z : Algebra.adjoin C G => (z : E)) hc
      exact h0 (by simpa [eta_to_fourth] using h2.symm)
    · simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      show s * (r / s) - r = 0
      field_simp
      ring

theorem linear_map_smul_coe_mul {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (lam : E →ₗ[K] K) (k : K) (y : E) : lam ((k : E) * y) = k * lam y := by
  rw [← smul_eq_mul k (lam y), ← map_smul]
  rfl

theorem alg_hom_coe_compat {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E]
    (K : IntermediateField C E) [CharZero K] (x : K) : ((elliptic_torsion_conjecture.a x : K) : E) = elliptic_torsion_conjecture.a (x : E) := by
  show K.val (elliptic_torsion_conjecture.a x) = elliptic_torsion_conjecture.a (K.val x)
  simp only [elliptic_torsion_conjecture.a, map_div₀, map_mul, map_sub, map_one, map_ofNat]

theorem mem_intermediate_field_of_mem {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (y : E) (hy : y ∈ K) : j_invariant_like y ∈ K := by
  have mem_k : (256 : E) ∈ K := by
    have h := IntermediateField.natCast_mem K 256
    simpa using h
  unfold j_invariant_like
  exact div_mem (mul_mem mem_k (pow_mem (add_mem (sub_mem (pow_mem hy 2) hy) (one_mem _)) 3))
    (mul_mem (pow_mem hy 2) (pow_mem (sub_mem hy (one_mem _)) 2))

theorem adjoin_finite_set_is_fg {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E)
    (hG : G.Finite) : (⊤ : IntermediateField C (IntermediateField.adjoin C G)).FG := by
  have hT : IntermediateField.adjoin C
      ((IntermediateField.adjoin C G).val ⁻¹' G) = ⊤ := by
    apply le_antisymm le_top
    intro y _
    have h1 : (y : E) ∈ (IntermediateField.adjoin C
        ((IntermediateField.adjoin C G).val ⁻¹' G)).map (IntermediateField.adjoin C G).val := by
      rw [IntermediateField.adjoin_map]
      have h2 : (IntermediateField.adjoin C G).val '' ((IntermediateField.adjoin C G).val ⁻¹' G)
          = G := Set.image_preimage_eq_of_subset (by
            intro g hg; exact ⟨⟨g, IntermediateField.subset_adjoin C G hg⟩, rfl⟩)
      rw [h2]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := h1
    have h3 : z = y := Subtype.ext hzy
    rw [← h3]
    exact hz
  rw [← hT]
  exact IntermediateField.fg_adjoin_of_finite (hG.preimage (fun a _ b _ h => Subtype.ext h))

theorem derivation_weierstrass_transfer_result (h_deriv_ext_alg_closed : ideal_geometry_conjectures.S.derivation_extension_alg_closed) (h_aeval_invariance : ideal_geometry_conjectures.S.transcendence_degree_aeval_invariance) : ideal_geometry_conjectures.S.derivation_weierstrass_transfer := by
  intro C F _ _ _ _ _ D existence_of_differentiable_determinant_function ι _ _ t P Q R h_diff_det hQR h_diff_det_hyp
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hroots : ∀ i, ∃ e0 e1 : AlgebraicClosure F,
      e0 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e0 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e1 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e1 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      (-e0 - e1) ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * (-e0 - e1) +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧ e1 ≠ -e0 - e1 := fun i =>
    cubic_has_three_distinct_roots _ _ (fun h => hQR i ((algebraMap F (AlgebraicClosure F)).injective
      (by simpa only [map_pow] using h)))
  choose e0 e1 he using hroots
  let E : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F (Set.range e0 ∪ Set.range e1)
  haveI : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap C E).injective
  obtain ⟨D', h_diff_det_exists, h_det_exists⟩ := h_deriv_ext_alg_closed C F E D existence_of_differentiable_determinant_function
  let φ : F →ₐ[C] E := IsScalarTower.toAlgHom C F E
  have hφ : ∀ f : F, φ f = algebraMap F E f := fun f => rfl
  let finrank_eigenspace_bound_and_ker_condition : ι → E := fun i => algebraMap F E (t i)
  let bounded_growth_conditions : ι → E := fun i => algebraMap F E (P i)
  let algebraic_witness_property : ι → E := fun i => algebraMap F E (Q i)
  let RE : ι → E := fun i => algebraMap F E (R i)
  let pair_zero_eq_eq : ι → E := fun i => ⟨e0 i, IntermediateField.subset_adjoin F _ (Or.inl ⟨i, rfl⟩)⟩
  let f1 : ι → E := fun i => ⟨e1 i, IntermediateField.subset_adjoin F _ (Or.inr ⟨i, rfl⟩)⟩
  let f2 : ι → E := fun i => -pair_zero_eq_eq i - f1 i
  have hA : ∀ f : F, algebraMap E (AlgebraicClosure F) (algebraMap F E f) =
      algebraMap F (AlgebraicClosure F) f := fun f => (IsScalarTower.algebraMap_apply F E _ f).symm
  have rational_in_zmultiples_implies_zero : ∀ i, algebraMap E (AlgebraicClosure F) (pair_zero_eq_eq i) = e0 i := fun i => rfl
  have hf1 : ∀ i, algebraMap E (AlgebraicClosure F) (f1 i) = e1 i := fun i => rfl
  have hc0 : ∀ i, pair_zero_eq_eq i ^ 3 - 3 * algebraic_witness_property i * pair_zero_eq_eq i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, algebraic_witness_property, RE, hA, rational_in_zmultiples_implies_zero]
    exact (he i).1
  have hc1 : ∀ i, f1 i ^ 3 - 3 * algebraic_witness_property i * f1 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, algebraic_witness_property, RE, hA, hf1]
    exact (he i).2.1
  have norm_inv_two_complex_le_one : ∀ i, f2 i ^ 3 - 3 * algebraic_witness_property i * f2 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_neg, algebraic_witness_property, RE, hA,
      rational_in_zmultiples_implies_zero, hf1, f2]
    exact (he i).2.2.1
  have pair_neq_f1 : ∀ i, pair_zero_eq_eq i ≠ f1 i := fun i h => (he i).2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    rwa [rational_in_zmultiples_implies_zero, hf1] at h2)
  have h_neq_f2 : ∀ i, pair_zero_eq_eq i ≠ f2 i := fun i h => (he i).2.2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, rational_in_zmultiples_implies_zero, hf1] at h2
    exact h2)
  have h_f1_ne_f2 : ∀ i, f1 i ≠ f2 i := fun i h => (he i).2.2.2.2.2 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, rational_in_zmultiples_implies_zero, hf1] at h2
    exact h2)
  have h_witness_cube : ∀ i, algebraic_witness_property i ^ 3 ≠ RE i ^ 2 := fun i h =>
    hQR i ((algebraMap F E).injective (by simpa only [map_pow] using h))
  have h_d_prime_eq : ∀ i, D' (bounded_growth_conditions i) = D' (finrank_eigenspace_bound_and_ker_condition i) * (bounded_growth_conditions i ^ 2 - algebraic_witness_property i) ∧
      D' (algebraic_witness_property i) = D' (finrank_eigenspace_bound_and_ker_condition i) * (4 * (bounded_growth_conditions i * algebraic_witness_property i - RE i)) ∧
      D' (RE i) = D' (finrank_eigenspace_bound_and_ker_condition i) * (6 * (bounded_growth_conditions i * RE i - algebraic_witness_property i ^ 2)) := by
    intro i
    simp only [bounded_growth_conditions, algebraic_witness_property, RE, finrank_eigenspace_bound_and_ker_condition, h_diff_det_exists, (h_diff_det_hyp i).1, (h_diff_det_hyp i).2.1, (h_diff_det_hyp i).2.2, map_mul, map_sub,
      map_pow, map_ofNat]
    exact ⟨trivial, trivial, trivial⟩
  have d_prime_nonzero : ∀ i, D' (finrank_eigenspace_bound_and_ker_condition i) ≠ 0 := fun i h => h_diff_det i ((algebraMap F E).injective (by
    rw [map_zero, ← h_diff_det_exists]; exact h))
  let s : ι → E := fun i => inverse_root_difference (pair_zero_eq_eq i) (f1 i)
  let l : ι → E := fun i => scaled_root_difference (pair_zero_eq_eq i) (f1 i) (f2 i)
  let r : ι → E := fun i => weighted_expression (bounded_growth_conditions i) (pair_zero_eq_eq i) (f1 i) (f2 i)
  have hb := fun i => derivation_elliptic_curve_three_roots_result C E D' (finrank_eigenspace_bound_and_ker_condition i) (bounded_growth_conditions i) (algebraic_witness_property i) (RE i) (pair_zero_eq_eq i) (f1 i) (f2 i) (h_witness_cube i)
    (h_d_prime_eq i).1 (h_d_prime_eq i).2.1 (h_d_prime_eq i).2.2 (hc0 i) (hc1 i) (norm_inv_two_complex_le_one i) (pair_neq_f1 i) (h_neq_f2 i) (h_f1_ne_f2 i)

  let G : Set E := Set.range finrank_eigenspace_bound_and_ker_condition ∪ Set.range l ∪ Set.range s ∪ Set.range r
  let K : IntermediateField C E := IntermediateField.adjoin C G
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  have in_set_k : ∀ i, finrank_eigenspace_bound_and_ker_condition i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have l_in_k : ∀ i, l i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have eventually_finite_set_in_reduction : ∀ i, s i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inr ⟨i, rfl⟩))
  have h_r_in_k : ∀ i, r i ∈ K := fun i => IntermediateField.subset_adjoin C G (Or.inr ⟨i, rfl⟩)
  let gamma_def : ι → K := fun i => ⟨finrank_eigenspace_bound_and_ker_condition i, in_set_k i⟩
  let def_index_map : ι → K := fun i => ⟨l i, l_in_k i⟩
  let extend_scalars_submodule_theta_series_lie_algebra : ι → K := fun i => ⟨s i, eventually_finite_set_in_reduction i⟩
  let indexed_elem : ι → K := fun i => ⟨r i, h_r_in_k i⟩
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h_derivation_kernel := derivation_kernel_intermediate_field_result C E D' h_det_exists K ⟨finrank_eigenspace_bound_and_ker_condition i0, in_set_k i0, d_prime_nonzero i0⟩
  have no_algebraic_element : ∀ y : E, D' y ≠ 0 → ¬ IsAlgebraic C y := fun y hy halg => by
    obtain ⟨c, rfl⟩ := alg_closed_algebraic_in_base_derivation_elliptic_curve_identities y halg
    exact hy (D'.map_algebraMap c)
  have h_analytic_7 : ∀ i, D' (l i) ≠ 0 := fun i h => d_prime_nonzero i (by rw [(hb i).2.2.2.1, h, mul_zero])
  have alg_hom_coe_eq : ∀ i, ((elliptic_torsion_conjecture.a (def_index_map i) : K) : E) = elliptic_torsion_conjecture.a (l i) := fun i => alg_hom_coe_compat K (def_index_map i)
  have hxE : ∀ i, φ (append_five Q R i) = j_invariant_like (l i) := fun i => by
    rw [hφ]
    simp only [append_five, map_div₀, map_mul, map_sub, map_pow, map_ofNat]
    exact (hb i).2.2.2.2.2.2
  refine ⟨K, inferInstance, inferInstance, inferInstance, gamma_def, def_index_map, extend_scalars_submodule_theta_series_lie_algebra, indexed_elem,
    Set.range (fun lam : E →ₗ[K] K => restrict_derivation_derivation_bracket_main_results D' K lam), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h
      exact (hb i).1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.2.1 (congrArg Subtype.val h)
    · intro i halg
      exact no_algebraic_element (finrank_eigenspace_bound_and_ker_condition i) (d_prime_nonzero i) (halg.algHom K.val)
    · intro i halg
      exact no_algebraic_element (l i) (h_analytic_7 i) (halg.algHom K.val)
    · exact adjoin_finite_set_is_fg G ((((Set.finite_range finrank_eigenspace_bound_and_ker_condition).union (Set.finite_range l)).union
        (Set.finite_range s)).union (Set.finite_range r))
    · rintro _ ⟨lam, rfl⟩ i
      refine ⟨?_, ?_, ?_⟩
      · have e1 : D' (finrank_eigenspace_bound_and_ker_condition i) = ((elliptic_torsion_conjecture.a (def_index_map i) * extend_scalars_submodule_theta_series_lie_algebra i : K) : E) * D' (l i) := by
          push_cast [alg_hom_coe_eq]
          exact (hb i).2.2.2.1
        calc restrict_derivation_derivation_bracket_main_results D' K lam (gamma_def i) = lam (D' (finrank_eigenspace_bound_and_ker_condition i)) := rfl
          _ = lam (((elliptic_torsion_conjecture.a (def_index_map i) * extend_scalars_submodule_theta_series_lie_algebra i : K) : E) * D' (l i)) := by rw [e1]
          _ = elliptic_torsion_conjecture.a (def_index_map i) * extend_scalars_submodule_theta_series_lie_algebra i * restrict_derivation_derivation_bracket_main_results D' K lam (def_index_map i) := linear_map_smul_coe_mul K lam _ _
      · have e1 : D' (s i) = ((-2 * elliptic_torsion_conjecture.a (def_index_map i) * indexed_elem i * extend_scalars_submodule_theta_series_lie_algebra i : K) : E) * D' (l i) := by
          push_cast [alg_hom_coe_eq]
          exact (hb i).2.2.2.2.1
        calc restrict_derivation_derivation_bracket_main_results D' K lam (extend_scalars_submodule_theta_series_lie_algebra i) = lam (D' (s i)) := rfl
          _ = lam (((-2 * elliptic_torsion_conjecture.a (def_index_map i) * indexed_elem i * extend_scalars_submodule_theta_series_lie_algebra i : K) : E) * D' (l i)) := by rw [e1]
          _ = -2 * elliptic_torsion_conjecture.a (def_index_map i) * indexed_elem i * extend_scalars_submodule_theta_series_lie_algebra i * restrict_derivation_derivation_bracket_main_results D' K lam (def_index_map i) := linear_map_smul_coe_mul K lam _ _
      · have e1 : D' (r i) = ((-(1 / 2 + elliptic_torsion_conjecture.a (def_index_map i) * indexed_elem i ^ 2) : K) : E) * D' (l i) := by
          push_cast [alg_hom_coe_eq]
          exact (hb i).2.2.2.2.2.1
        calc restrict_derivation_derivation_bracket_main_results D' K lam (indexed_elem i) = lam (D' (r i)) := rfl
          _ = lam (((-(1 / 2 + elliptic_torsion_conjecture.a (def_index_map i) * indexed_elem i ^ 2) : K) : E) * D' (l i)) := by rw [e1]
          _ = -(1 / 2 + elliptic_torsion_conjecture.a (def_index_map i) * indexed_elem i ^ 2) * restrict_derivation_derivation_bracket_main_results D' K lam (def_index_map i) := linear_map_smul_coe_mul K lam _ _
    · obtain ⟨lam, is_homogeneous_5⟩ := h_derivation_kernel.1
      exact ⟨_, ⟨lam, rfl⟩, is_homogeneous_5⟩
    · intro f hf
      exact h_derivation_kernel.2 f (fun lam => hf _ ⟨lam, rfl⟩)
  · have h_trans_degree_bound := transcendence_degree_j_function_bound_result C E ι finrank_eigenspace_bound_and_ker_condition l s r (fun i => φ (append_five Q R i)) (fun i => (hb i).2.1)
      (fun i => (hb i).2.2.1) hxE
    have h1 : rank_in_subset C (Set.univ : Set K) = rank_in_subset C (K : Set E) := by
      rw [← transcendence_degree_preserved_by_alg_hom h_aeval_invariance K.val Set.univ, Set.image_univ]
      congr 1
      ext y
      simp
    have h2 : rank_in_subset C (K : Set E) ≤ rank_in_subset C G :=
      transcendence_degree_monotone_derivation_elliptic_curve_identities _ _ (fun y hy => adjoin_elements_algebraic_derivation_elliptic_curve_identities G y hy)
    have h3 : Set.range finrank_eigenspace_bound_and_ker_condition = φ '' Set.range t := by rw [← Set.range_comp]; rfl
    have h4 : Set.range (fun i => φ (append_five Q R i)) = φ '' Set.range (append_five Q R) := by
      rw [← Set.range_comp]; rfl
    rw [h1]
    calc rank_in_subset C (K : Set E) ≤ rank_in_subset C G := h2
      _ ≤ rank_in_subset C (Set.range finrank_eigenspace_bound_and_ker_condition) + rank_in_subset C (Set.range (fun i => φ (append_five Q R i))) +
          2 * (Fintype.card ι : ℕ∞) := h_trans_degree_bound
      _ = _ := by rw [h3, h4, transcendence_degree_preserved_by_alg_hom h_aeval_invariance, transcendence_degree_preserved_by_alg_hom h_aeval_invariance]
  · intro i k
    calc rank_in_subset C ({gamma_def i, gamma_def k} : Set K) = rank_in_subset C (K.val '' {gamma_def i, gamma_def k}) := (transcendence_degree_preserved_by_alg_hom h_aeval_invariance K.val _).symm
      _ = rank_in_subset C (φ '' {t i, t k}) := by rw [Set.image_pair, Set.image_pair]; rfl
      _ = rank_in_subset C ({t i, t k} : Set F) := transcendence_degree_preserved_by_alg_hom h_aeval_invariance φ _
  · intro i k
    calc rank_in_subset C ({append_five Q R i, append_five Q R k} : Set F)
        = rank_in_subset C (φ '' {append_five Q R i, append_five Q R k}) := (transcendence_degree_preserved_by_alg_hom h_aeval_invariance φ _).symm
      _ = rank_in_subset C ({j_invariant_like (l i), j_invariant_like (l k)} : Set E) := by rw [Set.image_pair, hxE, hxE]
      _ ≤ rank_in_subset C ({l i, l k} : Set E) := by
          apply transcendence_degree_monotone_derivation_elliptic_curve_identities
          intro a ha
          apply adjoin_elements_algebraic_derivation_elliptic_curve_identities
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl
          · exact mem_intermediate_field_of_mem _ _ (IntermediateField.subset_adjoin C _ (Set.mem_insert _ _))
          · exact mem_intermediate_field_of_mem _ _ (IntermediateField.subset_adjoin C _
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      _ = rank_in_subset C (K.val '' {def_index_map i, def_index_map k}) := by rw [Set.image_pair]; rfl
      _ = rank_in_subset C ({def_index_map i, def_index_map k} : Set K) := transcendence_degree_preserved_by_alg_hom h_aeval_invariance K.val _

end

end ideal_geometry_conjectures.S.derivation_elliptic_curve_identities
