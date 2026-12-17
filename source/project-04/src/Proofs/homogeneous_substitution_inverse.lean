import Mathlib
import Proofs.fin_prefix_degree_bounds
import Proofs.coeff_nat_abs_sum_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.E

open MvPolynomial elliptic_torsion_conjecture.G

namespace prime_ideals_and_tower_evaluation

variable {n : ℕ}

theorem is_homogeneous_one_iterated_derivative_bounds_3_2 (j : Fin n) (c : Fin n → ℕ) (i : Fin n) : (upper_unipotent_3x3 j c i).IsHomogeneous 1 := by
  unfold upper_unipotent_3x3
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem is_homogeneous_one_iterated_derivative_bounds_3_3 (j : Fin n) (c : Fin n → ℕ) (i : Fin n) :
    (minus_endomorphism j c i).IsHomogeneous 1 := by
  unfold minus_endomorphism
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).sub (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem X_eq_one (i : Fin n) : mv_polynomial_l1_norm_height_bounds_and_derivations (X i : MvPolynomial (Fin n) ℤ) = 1 := by
  rw [X, elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]; rfl

theorem C_mul_X_eq_monomial_2 (a : ℤ) (i : Fin n) :
    (C a * X i : MvPolynomial (Fin n) ℤ) = monomial (Finsupp.single i 1) a := by
  rw [X, C_mul_monomial, mul_one]

theorem bound_homogeneous_substitution_inverses_2 (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (upper_unipotent_3x3 j c i) ≤ b + 1 := by
  unfold upper_unipotent_3x3
  split_ifs
  · calc mv_polynomial_l1_norm_height_bounds_and_derivations (X i + C (c i : ℤ) * X j)
        ≤ mv_polynomial_l1_norm_height_bounds_and_derivations (X i : MvPolynomial (Fin n) ℤ) + mv_polynomial_l1_norm_height_bounds_and_derivations (C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) :=
          elliptic_curve_lattice_period.valuation_add_le_polynomial_height_bounds_7 _ _
      _ ≤ b + 1 := by
          rw [X_eq_one, C_mul_X_eq_monomial_2, elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum, Int.natAbs_natCast]
          have := hc i; omega
  · rw [X_eq_one]; omega

theorem bound_homogeneous_substitution_inverses_3 (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (minus_endomorphism j c i) ≤ b + 1 := by
  unfold minus_endomorphism
  split_ifs
  · have e : (X i - C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) = X i + C (-(c i : ℤ)) * X j := by
      rw [C_neg, neg_mul, sub_eq_add_neg]
    rw [e]
    calc mv_polynomial_l1_norm_height_bounds_and_derivations (X i + C (-(c i : ℤ)) * X j)
        ≤ mv_polynomial_l1_norm_height_bounds_and_derivations (X i : MvPolynomial (Fin n) ℤ) +
            mv_polynomial_l1_norm_height_bounds_and_derivations (C (-(c i : ℤ)) * X j : MvPolynomial (Fin n) ℤ) := elliptic_curve_lattice_period.valuation_add_le_polynomial_height_bounds_7 _ _
      _ ≤ b + 1 := by
          rw [X_eq_one, C_mul_X_eq_monomial_2, elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum, Int.natAbs_neg, Int.natAbs_natCast]
          have := hc i; omega
  · rw [X_eq_one]; omega

theorem bind1_inverse_homogeneous_substitution_inverses_2 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (upper_unipotent_3x3 j c) (bind₁ (minus_endomorphism j c) H) = H := by
  have h : (fun i => bind₁ (upper_unipotent_3x3 j c) (minus_endomorphism j c i)) = X := by
    funext i
    unfold minus_endomorphism
    split_ifs with hi
    · simp [upper_unipotent_3x3, hi]
    · simp [upper_unipotent_3x3, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem bind1_inverse_homogeneous_substitution_inverses_3 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (minus_endomorphism j c) (bind₁ (upper_unipotent_3x3 j c) H) = H := by
  have h : (fun i => bind₁ (minus_endomorphism j c) (upper_unipotent_3x3 j c i)) = X := by
    funext i
    unfold upper_unipotent_3x3
    split_ifs with hi
    · simp [minus_endomorphism, hi]
    · simp [minus_endomorphism, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem substitution_preserves_total_degree (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (upper_unipotent_3x3 j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 _ _ H _).2 (fun i => (is_homogeneous_one_iterated_derivative_bounds_3_2 j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (minus_endomorphism j c) (bind₁ (upper_unipotent_3x3 j c) H)).totalDegree := by
          rw [bind1_inverse_homogeneous_substitution_inverses_3]
      _ ≤ _ := (bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 _ _ _ _).2 (fun i => (is_homogeneous_one_iterated_derivative_bounds_3_3 j c i).totalDegree_le)

theorem substitution_preserves_total_degree_alt (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (minus_endomorphism j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 _ _ H _).2 (fun i => (is_homogeneous_one_iterated_derivative_bounds_3_3 j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (upper_unipotent_3x3 j c) (bind₁ (minus_endomorphism j c) H)).totalDegree := by
          rw [bind1_inverse_homogeneous_substitution_inverses_2]
      _ ≤ _ := (bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 _ _ _ _).2 (fun i => (is_homogeneous_one_iterated_derivative_bounds_3_2 j c i).totalDegree_le)

theorem homogeneous_component_commutes_with_bind (f : Fin n → MvPolynomial (Fin n) ℤ) (hf : ∀ i, (f i).IsHomogeneous 1) (D : ℕ)
    (F : MvPolynomial (Fin n) ℤ) :
    homogeneousComponent D (bind₁ f F) = bind₁ f (homogeneousComponent D F) := by
  conv_lhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, map_sum]
  have hk : ∀ k, homogeneousComponent D (bind₁ f (homogeneousComponent k F)) =
      if D = k then bind₁ f (homogeneousComponent k F) else 0 := by
    intro k
    apply homogeneousComponent_of_mem
    have := (homogeneousComponent_isHomogeneous k F).aeval f hf
    rw [one_mul, aeval_eq_bind₁] at this
    exact (mem_homogeneousSubmodule _ _).mpr this
  simp_rw [hk]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at h
    omega

theorem eval_single_on_homogeneous (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous D) :
    eval (Pi.single j 1) F = F.coeff (Finsupp.single j D) := by
  rw [eval_eq']
  have key : ∀ d ∈ F.support, F.coeff d * ∏ i, (Pi.single j (1 : ℤ) : Fin n → ℤ) i ^ d i =
      if d = Finsupp.single j D then F.coeff d else 0 := by
    intro d hd
    have total_coeff_degree : ∑ i ∈ d.support, d i = D := (hF.degree_eq_sum_deg_support hd).symm
    split_ifs with h
    · rw [Finset.prod_eq_one, mul_one]
      intro i _
      by_cases hij : i = j
      · rw [hij]; simp
      · simp [Pi.single_apply, hij, h, Finsupp.single_apply, Ne.symm hij]
    · obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ d i ≠ 0 := by
        by_contra kernel_nonzero
        simp only [not_exists, not_and, not_not] at kernel_nonzero
        apply h
        have hd' : d = Finsupp.single j (d j) := by
          ext i
          by_cases hij : i = j
          · rw [hij]; simp
          · rw [Finsupp.single_apply, if_neg (Ne.symm hij), kernel_nonzero i hij]
        have h2 : (Finsupp.single j (d j)).degree = D := by
          rw [← hd']; exact total_coeff_degree
        rw [Finsupp.degree_single] at h2
        rw [hd', h2]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [Pi.single_apply, hij, hi]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    exact h.symm

theorem coeff_via_homogeneous_component_eval (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) :
    F.coeff (Finsupp.single j D) = eval (Pi.single j 1) (homogeneousComponent D F) := by
  rw [eval_single_on_homogeneous j D _ (homogeneousComponent_isHomogeneous D F), coeff_homogeneousComponent,
    if_pos (Finsupp.degree_single _ _)]

theorem eval_bind_composition_homogeneous_substitution_inverses (x : Fin n → ℤ) (f : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    eval x (bind₁ f p) = eval (fun i => eval x (f i)) p :=
  eval₂Hom_bind₁ _ _ _ _

theorem coeff_bind_via_homogeneous_eval (j : Fin n) (c : Fin n → ℕ) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (j' : Fin n) :
    (bind₁ (upper_unipotent_3x3 j c) F).coeff (Finsupp.single j' D) =
      eval (fun i => eval (Pi.single j' 1) (upper_unipotent_3x3 j c i)) (homogeneousComponent D F) := by
  rw [coeff_via_homogeneous_component_eval, homogeneous_component_commutes_with_bind _ (is_homogeneous_one_iterated_derivative_bounds_3_2 j c), eval_bind_composition_homogeneous_substitution_inverses]

theorem eval_substitution_at_single (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) :
    (fun i => eval (Pi.single j' 1) (upper_unipotent_3x3 j c i)) = Pi.single j' 1 := by
  funext i
  unfold upper_unipotent_3x3
  split_ifs with hi
  · simp [Pi.single_apply, (hi.trans hj).ne, hj.ne]
  · simp

theorem vars_of_substitution_bounded (j : Fin n) (c : Fin n → ℕ) (i k : Fin n) (hk : k ∈ (upper_unipotent_3x3 j c i).vars) :
    k = i ∨ k = j := by
  classical
  unfold upper_unipotent_3x3 at hk
  split_ifs at hk
  · rcases Finset.mem_union.mp (vars_add_subset _ _ hk) with h | h
    · left; simpa [vars_X] using h
    · right
      have := vars_mul _ _ h
      rw [vars_C, Finset.empty_union, vars_X] at this
      simpa using this
  · left; simpa [vars_X] using hk

theorem preserves_property_under_substitution (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ)
    (hL : leading_var_condition j' H) : leading_var_condition j' (bind₁ (upper_unipotent_3x3 j c) H) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k hk
    have := vars_bind₁ (upper_unipotent_3x3 j c) H hk
    rw [Finset.mem_biUnion] at this
    obtain ⟨i, hi, hk'⟩ := this
    have hi' := hL.1 hi
    simp only [fin_le_prefix, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    rcases vars_of_substitution_bounded j c i k hk' with rfl | rfl
    · exact hi'
    · exact hj.le
  · rw [substitution_preserves_total_degree, coeff_bind_via_homogeneous_eval, eval_substitution_at_single j j' hj c, ← coeff_via_homogeneous_component_eval]
    exact hL.2

theorem pderiv_commutes_with_substitution_homogeneous_substitution_inverses (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    pderiv j' (bind₁ (upper_unipotent_3x3 j c) H) = bind₁ (upper_unipotent_3x3 j c) (pderiv j' H) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    have hk : pderiv j' (upper_unipotent_3x3 j c k) = bind₁ (upper_unipotent_3x3 j c) (pderiv j' (X k)) := by
      unfold upper_unipotent_3x3
      by_cases hkj : k = j'
      · subst hkj
        have : ¬ k < j := not_lt.mpr hj.le
        simp [pderiv_X, this]
      · split_ifs with hk
        · simp [pderiv_X, Pi.single_apply, hkj, hj.ne]
        · simp [pderiv_X, Pi.single_apply, hkj]
    simp only [map_mul, pderiv_mul, ih, bind₁_X_right, map_add, hk]

end prime_ideals_and_tower_evaluation

open prime_ideals_and_tower_evaluation in
theorem main_result_field_extension_existence_3_2 : substitution_degree_bounds := by
  intro n j c b hc H
  exact ⟨substitution_preserves_total_degree j c H, substitution_preserves_total_degree_alt j c H,
    (bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 _ _ H (upper_unipotent_3x3 j c)).1 (b + 1) (by omega) (bound_homogeneous_substitution_inverses_2 j c b hc),
    (bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 _ _ H (minus_endomorphism j c)).1 (b + 1) (by omega) (bound_homogeneous_substitution_inverses_3 j c b hc),
    bind1_inverse_homogeneous_substitution_inverses_2 j c H, bind1_inverse_homogeneous_substitution_inverses_3 j c H,
    fun j' hj => ⟨preserves_property_under_substitution j j' hj c H, pderiv_commutes_with_substitution_homogeneous_substitution_inverses j j' hj c H⟩⟩


namespace prime_ideals_and_tower_evaluation

variable {n : ℕ}

noncomputable def triangular_linear_map_homogeneous_substitution_inverses (j : Fin n) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i else if i = j then 1 else 0

def index_map_apply {L : Type} [Zero L] [One L] (j : Fin n) (x : Fin n → L) : Fin n → L :=
  fun i => if i < j then x i else if i = j then 1 else 0

noncomputable def triangular_polynomial {L : Type} [Field L] (j : Fin n) (le_E_j : L) (l1 : Fin n → L) :
    MvPolynomial (Fin n) L :=
  C le_E_j + ∑ i ∈ Finset.univ.filter (fun i => i < j), C (l1 i) * X i

theorem eval_triangular_polynomial {L : Type} [Field L] (j : Fin n) (le_E_j : L) (l1 : Fin n → L) (x : Fin n → L) :
    eval x (triangular_polynomial j le_E_j l1) = le_E_j + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * x i := by
  simp [triangular_polynomial, map_sum]

theorem linear_form_nonzero_under_condition {L : Type} [Field L] (j : Fin n) (le_E_j : L) (l1 : Fin n → L)
    (hl : le_E_j ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) : triangular_polynomial j le_E_j l1 ≠ 0 := by
  have key : ∃ x, eval x (triangular_polynomial j le_E_j l1) ≠ 0 := by
    by_cases h0 : le_E_j = 0
    · rcases hl with k_nonneg | ⟨i, hi, hli⟩
      · exact absurd h0 k_nonneg
      · refine ⟨Pi.single i 1, ?_⟩
        rw [eval_triangular_polynomial, h0, zero_add, Finset.sum_eq_single i]
        · simpa using hli
        · intro k _ hk; simp [Pi.single_apply, hk]
        · intro hni; simp [hi] at hni
    · exact ⟨0, by rw [eval_triangular_polynomial]; simpa using h0⟩
  obtain ⟨x, hx⟩ := key
  intro h; apply hx; rw [h, map_zero]

theorem linear_form_total_degree_at_most_one {L : Type} [Field L] (j : Fin n) (le_E_j : L) (l1 : Fin n → L) :
    (triangular_polynomial j le_E_j l1).totalDegree ≤ 1 := by
  unfold triangular_polynomial
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]; omega
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (isHomogeneous_C_mul_X _ _).totalDegree_le

theorem map_totalDegree_le_total_degree_bounds_4 {L : Type} [Field L] (p : MvPolynomial (Fin n) ℤ) :
    (map (Int.castRingHom L) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem eval_int_cast_commutes_p_adic_valuation_integer_bounds {L : Type} [CommRing L] (v : Fin n → ℤ) (P : MvPolynomial (Fin n) ℤ) :
    (Int.castRingHom L) (eval v P) = eval (fun i => (v i : L)) (map (Int.castRingHom L) P) := by
  rw [eval_map]
  show (Int.castRingHom L) (eval₂ (RingHom.id ℤ) v P) = _
  rw [eval₂_comp_left, RingHom.comp_id]
  rfl

theorem homogeneous_component_eval_agrees_on_prefix {L : Type} [CommRing L] (j : Fin n) (G : MvPolynomial (Fin n) ℤ)
    (hG : G.vars ⊆ fin_le_prefix j) (D : ℕ) (x y : Fin n → L) (hxy : ∀ i, i ≤ j → x i = y i) :
    eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
      eval y (map (Int.castRingHom L) (homogeneousComponent D G)) := by
  show eval₂ (RingHom.id L) x _ = eval₂ (RingHom.id L) y _
  apply eval₂_congr
  intro i d hi hd
  apply hxy
  have hd' : G.coeff d ≠ 0 := by
    rw [coeff_map, coeff_homogeneousComponent] at hd
    split_ifs at hd
    · intro h0; apply hd; rw [h0, map_zero]
    · exact absurd (map_zero _) hd
  have fatou_component : i ∈ G.vars := (mem_vars_iff_mem_support i).mpr ⟨d, mem_support_iff.mpr hd', hi⟩
  have := hG fatou_component
  simpa [fin_le_prefix] using this

theorem homogeneous_eval_scaling_homogeneous_substitution_inverses {L : Type} [Field L] (F : MvPolynomial (Fin n) L) (D : ℕ)
    (hF : F.IsHomogeneous D) (a : L) (x : Fin n → L) :
    eval (a • x) F = a ^ D * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have total_coeff_degree : ∑ i, d i = D := by
    rw [hF.degree_eq_sum_deg_support hd]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi; simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem top_homogeneous_component_nonzero_homogeneous_substitution_inverses (G : MvPolynomial (Fin n) ℤ) (hG : G ≠ 0) :
    homogeneousComponent G.totalDegree G ≠ 0 := by
  obtain ⟨d, hd, total_coeff_degree⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_iff_ne_empty.mpr (fun h => hG (support_eq_empty.mp h)))
    (fun s => s.sum fun _ e => e)
  have iterated_deriv_eq : d.degree = G.totalDegree := by
    unfold totalDegree; rw [total_coeff_degree]; rfl
  intro h0
  have : (homogeneousComponent G.totalDegree G).coeff d = G.coeff d := by
    rw [coeff_homogeneousComponent, if_pos iterated_deriv_eq]
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact (mem_support_iff.mp hd) this.symm

theorem substitution_poly_degree_at_most_one (j : Fin n) (i : Fin n) : (triangular_linear_map_homogeneous_substitution_inverses j i).totalDegree ≤ 1 := by
  unfold triangular_linear_map_homogeneous_substitution_inverses
  split_ifs
  · rw [totalDegree_X]
  · rw [totalDegree_one]; omega
  · rw [totalDegree_zero]; omega

theorem eval_bind_substitution_commutes {L : Type} [Field L] (j : Fin n) (P : MvPolynomial (Fin n) ℤ) (x : Fin n → L) :
    eval x (map (Int.castRingHom L) (bind₁ (triangular_linear_map_homogeneous_substitution_inverses j) P)) = eval (index_map_apply j x) (map (Int.castRingHom L) P) := by
  rw [eval_map, eval_map]
  show eval₂Hom (Int.castRingHom L) x (bind₁ (triangular_linear_map_homogeneous_substitution_inverses j) P) = _
  rw [eval₂Hom_bind₁]
  show eval₂ (Int.castRingHom L) _ P = eval₂ (Int.castRingHom L) _ P
  congr 1
  funext i
  simp only [triangular_linear_map_homogeneous_substitution_inverses, index_map_apply]
  split_ifs <;> simp

theorem existence_of_bounded_coefficients_nonvanishing (j : Fin n) (G : MvPolynomial (Fin n) ℤ) (h_min_spec : G ≠ 0) (hG : G.vars ⊆ fin_le_prefix j)
    (L : Type) [Field L] [CharZero L] (le_E_j : L) (l1 : Fin n → L)
    (hl : le_E_j ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) :
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
      le_E_j + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
      leading_var_condition j (bind₁ (upper_unipotent_3x3 j c) G) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = G.totalDegree := ⟨_, rfl⟩
  rw [← hD]
  have h_top_comp_ne_zero : homogeneousComponent D G ≠ 0 := by rw [hD]; exact top_homogeneous_component_nonzero_homogeneous_substitution_inverses G h_min_spec
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have h_log_height_nonneg_2 : map (Int.castRingHom L) (bind₁ (triangular_linear_map_homogeneous_substitution_inverses j) (homogeneousComponent D G)) ≠ 0 := by
    intro hQ
    have cubic_diophantine_bound_for_helper_fn : ∀ x : Fin n → L,
        eval (index_map_apply j x) (map (Int.castRingHom L) (homogeneousComponent D G)) = 0 := by
      intro x; rw [← eval_bind_substitution_commutes, hQ, map_zero]
    have h_var_product : (X j : MvPolynomial (Fin n) L) *
        map (Int.castRingHom L) (homogeneousComponent D G) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, eval_X, map_zero]
      by_cases hx : x j = 0
      · rw [hx, zero_mul]
      · have eval2_homogeneous_scaling_compatible_embedding_lifting : x = (x j) • ((x j)⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
        have e1 : eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
            (x j) ^ D * eval ((x j)⁻¹ • x) (map (Int.castRingHom L) (homogeneousComponent D G)) := by
          conv_lhs => rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
          exact homogeneous_eval_scaling_homogeneous_substitution_inverses _ D ((homogeneousComponent_isHomogeneous D G).map _) _ _
        rw [e1, homogeneous_component_eval_agrees_on_prefix j G hG D _ (index_map_apply j ((x       j)⁻¹ • x)), cubic_diophantine_bound_for_helper_fn, mul_zero, mul_zero]
        intro i hi
        simp only [index_map_apply]
        split_ifs with h1 h2
        · rfl
        · rw [h2]; simp [hx]
        · exact absurd (lt_of_le_of_ne hi h2) h1
    have bound_result : map (Int.castRingHom L) (homogeneousComponent D G) = 0 :=
      (mul_eq_zero.mp h_var_product).resolve_left (X_ne_zero j)
    apply h_top_comp_ne_zero
    apply map_injective (Int.castRingHom L) (Int.cast_injective (α := L))
    rw [bound_result, map_zero]
  have hp0 : map (Int.castRingHom L) (bind₁ (triangular_linear_map_homogeneous_substitution_inverses j) (homogeneousComponent D G)) * triangular_polynomial j le_E_j l1 ≠ 0 :=
    mul_ne_zero h_log_height_nonneg_2 (linear_form_nonzero_under_condition j le_E_j l1 hl)
  have hpdeg : (map (Int.castRingHom L) (bind₁ (triangular_linear_map_homogeneous_substitution_inverses j) (homogeneousComponent D G)) *
      triangular_polynomial j le_E_j l1).totalDegree ≤ D + 1 := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (linear_form_total_degree_at_most_one j le_E_j l1))
    refine (map_totalDegree_le_total_degree_bounds_4 _).trans ?_
    refine ((bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 _ _ _ _).2 (substitution_poly_degree_at_most_one j)).trans ?_
    exact (homogeneousComponent_isHomogeneous D G).totalDegree_le
  obtain ⟨S, h_s_def_3⟩ : ∃ S : Finset L, S = (Finset.range (D + 2)).image (Nat.cast : ℕ → L) :=
    ⟨_, rfl⟩
  have hS : S.card = D + 2 := by
    rw [h_s_def_3, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have log_height_upper_bound_height_bounds_and_monotonicity := schwartz_zippel_totalDegree hp0 S
  obtain ⟨f, hf, hfp⟩ : ∃ f ∈ Fintype.piFinset (fun _ : Fin n => S),
      eval f (map (Int.castRingHom L) (bind₁ (triangular_linear_map_homogeneous_substitution_inverses j) (homogeneousComponent D G)) *
        triangular_polynomial j le_E_j l1) ≠ 0 := by
    by_contra kernel_nonzero
    simp only [not_exists, not_and, not_not] at kernel_nonzero
    rw [Finset.filter_true_of_mem kernel_nonzero, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hS] at log_height_upper_bound_height_bounds_and_monotonicity
    have hpos : (0 : NNRat) < ((D + 2 : ℕ) : NNRat) := by positivity
    have h1 : (1 : NNRat) ≤ (((map (Int.castRingHom L) (bind₁ (triangular_linear_map_homogeneous_substitution_inverses j) (homogeneousComponent D G)) *
        triangular_polynomial j le_E_j l1).totalDegree : ℕ) : NNRat) / ((D + 2 : ℕ) : NNRat) := by
      have h_measure_bound : (((D + 2) ^ n : ℕ) : NNRat) ≠ 0 := by positivity
      push_cast at log_height_upper_bound_height_bounds_and_monotonicity h_measure_bound ⊢
      rw [div_self h_measure_bound] at log_height_upper_bound_height_bounds_and_monotonicity
      exact log_height_upper_bound_height_bounds_and_monotonicity
    rw [one_le_div hpos] at h1
    have h2 : D + 2 ≤ (map (Int.castRingHom L) (bind₁ (triangular_linear_map_homogeneous_substitution_inverses j) (homogeneousComponent D G)) *
        triangular_polynomial j le_E_j l1).totalDegree := by exact_mod_cast h1
    omega
  have bilinear_form_action_on_f_i : ∀ i, ∃ a, a < D + 2 ∧ (a : L) = f i := by
    intro i
    have := Fintype.mem_piFinset.mp hf i
    rw [h_s_def_3, Finset.mem_image] at this
    obtain ⟨a, ha, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := this
    exact ⟨a, Finset.mem_range.mp ha, bilinear_form_add_left_pointwise_product_bilinear_shift⟩
  choose c0 hc0 hcf using bilinear_form_action_on_f_i
  rw [map_mul, mul_ne_zero_iff] at hfp
  obtain ⟨lin_indep, hfl⟩ := hfp
  refine ⟨fun i => if i < j then c0 i else 0, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · have := hc0 i; omega
    · omega
  · intro i hi; dsimp only; rw [if_neg (not_lt.mpr hi)]
  · rw [eval_triangular_polynomial] at hfl
    convert hfl using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    dsimp only
    rw [if_pos hi.2, hcf i]
  · refine ⟨?_, ?_⟩
    · intro k hk
      have := vars_bind₁ (upper_unipotent_3x3 j _) G hk
      rw [Finset.mem_biUnion] at this
      obtain ⟨i, hi, hk'⟩ := this
      have hi' := hG hi
      simp only [fin_le_prefix, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      rcases vars_of_substitution_bounded j _ i k hk' with rfl | rfl
      · exact hi'
      · exact le_rfl
    · rw [substitution_preserves_total_degree, ← hD, coeff_bind_via_homogeneous_eval]
      intro hz
      apply lin_indep
      rw [eval_bind_substitution_commutes]
      have fatou_component : index_map_apply j f = fun i => (((fun i => eval (Pi.single j 1)
          (upper_unipotent_3x3 j (fun i => if i < j then c0 i else 0) i)) i : ℤ) : L) := by
        funext i
        simp only [index_map_apply, upper_unipotent_3x3]
        by_cases h1 : i < j
        · simp [h1, Pi.single_apply, h1.ne, hcf i]
        · by_cases h2 : i = j
          · simp [h1, h2, Pi.single_apply]
          · simp [h1, h2, Pi.single_apply]
      rw [fatou_component, ← eval_int_cast_commutes_p_adic_valuation_integer_bounds, hz, map_zero]

end prime_ideals_and_tower_evaluation

open prime_ideals_and_tower_evaluation in
theorem nonvanishing_linear_combination_exists_field_extension_existence_3 : nonvanishing_linear_combination_field_extension_existence_3 := by
  intro n j G h_min_spec hG L _ _ le_E_j l1 hl
  exact existence_of_bounded_coefficients_nonvanishing j G h_min_spec hG L le_E_j l1 hl

end elliptic_torsion_conjecture.E
