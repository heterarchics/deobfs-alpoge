import Mathlib
import Proofs.isogeny_rational_function_weierstrass

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.V.leading_coefficient_wronskian

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

def has_leading_coeff (p : K[X]) (d : ℕ) (c : K) : Prop := p.natDegree ≤ d ∧ p.coeff d = c

theorem has_leading_coeff_mul {p q : K[X]} {a b : ℕ} {α β : K} (hp : has_leading_coeff p a α) (hq : has_leading_coeff q b β) :
    has_leading_coeff (p * q) (a + b) (α * β) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1, by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]⟩

theorem has_leading_coeff_add {p q : K[X]} {d : ℕ} {α β : K} (hp : has_leading_coeff p d α) (hq : has_leading_coeff q d β) :
    has_leading_coeff (p + q) d (α + β) :=
  ⟨(natDegree_add_le p q).trans (max_le hp.1 hq.1), by rw [coeff_add, hp.2, hq.2]⟩

theorem has_leading_coeff_sub {p q : K[X]} {d : ℕ} {α β : K} (hp : has_leading_coeff p d α) (hq : has_leading_coeff q d β) :
    has_leading_coeff (p - q) d (α - β) :=
  ⟨(natDegree_sub_le p q).trans (max_le hp.1 hq.1), by rw [coeff_sub, hp.2, hq.2]⟩

theorem has_leading_coeff_zero_below_degree {p : K[X]} {d : ℕ} (h : p.natDegree < d) : has_leading_coeff p d 0 :=
  ⟨h.le, coeff_eq_zero_of_natDegree_lt h⟩

theorem has_leading_coeff_succ_zero {p : K[X]} {d : ℕ} {α : K} (h : has_leading_coeff p d α) : has_leading_coeff p (d + 1) 0 :=
  has_leading_coeff_zero_below_degree (Nat.lt_succ_of_le h.1)

theorem has_leading_coeff_congr {p : K[X]} {d d' : ℕ} {α α' : K} (h : has_leading_coeff p d α) (hd : d = d') (ha : α = α') :
    has_leading_coeff p d' α' := hd ▸ ha ▸ h

theorem has_leading_coeff_const (a : K) : has_leading_coeff (C a) 0 a := ⟨(natDegree_C a).le, coeff_C_zero⟩

theorem has_leading_coeff_X : has_leading_coeff (X : K[X]) 1 1 := ⟨natDegree_X_le, coeff_X_one⟩

theorem monic_has_leading_coeff_one {p : K[X]} (h : p.Monic) : has_leading_coeff p p.natDegree 1 := ⟨le_rfl, h⟩

theorem has_leading_coeff_zero_poly {d : ℕ} {α : K} (h : has_leading_coeff (0 : K[X]) d α) : α = 0 := by
  rw [← h.2, coeff_zero]

theorem has_leading_coeff_derivative_mul {p q : K[X]} {a b D : ℕ} {α β : K} (hp : has_leading_coeff p a α) (hq : has_leading_coeff q b β)
    (hD : D + 1 = a + b) : has_leading_coeff (derivative p * q) D ((a : K) * α * β) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : derivative p = 0 := derivative_of_natDegree_zero (Nat.le_zero.1 hp.1)
    rw [this, zero_mul]; simp only [Nat.cast_zero, zero_mul]
    exact ⟨by simp, by simp⟩
  · have hd : has_leading_coeff (derivative p) (a - 1) ((a : K) * α) := by
      refine ⟨(natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp.1 1), ?_⟩
      rw [coeff_derivative, Nat.sub_add_cancel ha, hp.2]
      rw [show ((a - 1 : ℕ) : K) + 1 = a by rw [Nat.cast_sub ha]; simp]
      ring
    exact has_leading_coeff_congr (has_leading_coeff_mul hd hq) (by omega) (by ring)

theorem has_leading_coeff_wronskian {p q : K[X]} {a b D : ℕ} {α β : K} (hp : has_leading_coeff p a α) (hq : has_leading_coeff q b β)
    (hD : D + 1 = a + b) :
    has_leading_coeff (derivative p * q - p * derivative q) D (((a : K) - b) * α * β) := by
  have h1 := has_leading_coeff_derivative_mul hp hq hD
  have h2 := has_leading_coeff_derivative_mul hq hp (D := D) (by omega)
  rw [show p * derivative q = derivative q * p by ring]
  exact has_leading_coeff_congr (has_leading_coeff_sub h1 h2) rfl (by ring)

theorem quotient_rule_via_map (p q : K[X]) (hq : q ≠ 0) :
    rational_function_derivative_elliptic_torsion_conjecture (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (derivative p * q - p * derivative q) /
        (algebraMap K[X] (RatFunc K) q) ^ 2 := by
  set z := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with z_def
  have fatou_component : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hv' := RatFunc.algebraMap_ne_zero fatou_component
  have key : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective K
    have hz := RatFunc.num_div_denom z
    rw [z_def, div_eq_div_iff hv' hq'] at hz
    rw [map_mul, map_mul]; exact hz
  have F_a_relation := congrArg derivative key
  simp only [derivative_mul] at F_a_relation
  unfold rational_function_derivative_elliptic_torsion_conjecture
  rw [div_eq_div_iff (pow_ne_zero 2 hv') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * F_a_relation - (derivative z.denom * q + derivative q * z.denom) * key

theorem derivative_sub_leading_coefficient_wronskian (z w : RatFunc K) : rational_function_derivative_elliptic_torsion_conjecture (z - w) = rational_function_derivative_elliptic_torsion_conjecture z - rational_function_derivative_elliptic_torsion_conjecture w := by
  obtain ⟨u, v, fatou_component, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      z = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero z, (RatFunc.num_div_denom z).symm⟩
  obtain ⟨u', v', global_presentation_existence_conjecture_trivial, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      w = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero w, (RatFunc.num_div_denom w).symm⟩
  have h1 := RatFunc.algebraMap_ne_zero fatou_component
  have h2 := RatFunc.algebraMap_ne_zero global_presentation_existence_conjecture_trivial
  have e : algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v -
      algebraMap K[X] (RatFunc K) u' / algebraMap K[X] (RatFunc K) v' =
      algebraMap K[X] (RatFunc K) (u * v' - v * u') / algebraMap K[X] (RatFunc K) (v * v') := by
    rw [div_sub_div _ _ h1 h2]; simp only [map_mul, map_sub]
  rw [e, quotient_rule_via_map _ _ (mul_ne_zero fatou_component global_presentation_existence_conjecture_trivial), quotient_rule_via_map _ _ fatou_component, quotient_rule_via_map _ _ global_presentation_existence_conjecture_trivial]
  simp only [derivative_mul, map_sub, map_mul, map_add]
  field_simp
  ring

theorem sum_of_rational_functions_is_reduced {ι : Type*} (s : Finset ι) (h : ι → RatFunc K)
    (hh : ∀ i ∈ s, ∃ u v : K[X], v.Monic ∧ u.degree < v.degree ∧
      h i = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v) :
    ∃ U B : K[X], B.Monic ∧ U.degree < B.degree ∧
      ∑ i ∈ s, h i = algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, monic_one, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨U, B, hB, h_dep_2, hs⟩ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    obtain ⟨u, v, fatou_component, huv, hi⟩ := hh a (Finset.mem_insert_self a s)
    refine ⟨u * B + U * v, v * B, fatou_component.mul hB, ?_, ?_⟩
    · have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have cons_le_sum_pairs : v.degree ≠ ⊥ := degree_ne_bot.2 fatou_component.ne_zero
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hB0 huv
      · rw [degree_mul, degree_mul, add_comm v.degree]; exact WithBot.add_lt_add_right cons_le_sum_pairs h_dep_2
    · rw [Finset.sum_insert ha, hs, hi, div_add_div _ _ (RatFunc.algebraMap_ne_zero fatou_component.ne_zero)
        (RatFunc.algebraMap_ne_zero hB.ne_zero)]
      simp only [map_mul, map_add]
      ring

theorem monic_eq_of_derivative_ratio_eq {P Q : K[X]} [CharZero K] (hP : P.Monic) (hQ : Q.Monic)
    (h : derivative P * Q = P * derivative Q) : P = Q := by
  have total_coeff_degree : P.natDegree = Q.natDegree := by
    rcases Nat.eq_zero_or_pos (P.natDegree + Q.natDegree) with h0 | h0
    · omega
    · have t := has_leading_coeff_wronskian (monic_has_leading_coeff_one hP) (monic_has_leading_coeff_one hQ) (D := P.natDegree + Q.natDegree - 1) (by omega)
      rw [h, sub_self] at t
      have := has_leading_coeff_zero_poly t
      simp only [mul_one, sub_eq_zero, Nat.cast_inj] at this
      exact this
  by_contra kernel_nonzero
  have hW : P - Q ≠ 0 := sub_ne_zero.2 kernel_nonzero
  have hlt : (P - Q).degree < P.degree :=
    degree_sub_lt_left (by rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, total_coeff_degree])
      hP.ne_zero (by rw [hP.leadingCoeff, hQ.leadingCoeff])
  have hj : (P - Q).natDegree < Q.natDegree := by
    rw [← total_coeff_degree]; exact natDegree_lt_natDegree hW hlt
  have scaled_product_as_nonneg_real : has_leading_coeff (P - Q) (P - Q).natDegree (P - Q).leadingCoeff := ⟨le_rfl, rfl⟩
  have t := has_leading_coeff_wronskian scaled_product_as_nonneg_real (monic_has_leading_coeff_one hQ) (D := (P - Q).natDegree + Q.natDegree - 1)
    (by omega)
  have e : derivative (P - Q) * Q - (P - Q) * derivative Q = 0 := by
    rw [derivative_sub]; linear_combination h
  rw [e] at t
  have := has_leading_coeff_zero_poly t
  rw [mul_one, mul_eq_zero, sub_eq_zero, Nat.cast_inj] at this
  rcases this with h1 | h1
  · omega
  · exact hW (leadingCoeff_eq_zero.1 h1)


section step_function_structure_matrix_step_filtration_foundations

variable {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type]

theorem nonzero_points_finite (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    (nonzero_points_set l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (augmented_label l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem partial_fraction_decomposition_leading_coefficient_wronskian (a b c : product_finite_type) : ∃ u v : product_finite_type[X], v.Monic ∧ u.degree < v.degree ∧
    algebraMap product_finite_type (RatFunc product_finite_type) a / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) b) +
      2 * algebraMap product_finite_type (RatFunc product_finite_type) c / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) b) ^ 2 =
    algebraMap product_finite_type[X] (RatFunc product_finite_type) u / algebraMap product_finite_type[X] (RatFunc product_finite_type) v := by
  refine ⟨C a * (X - C b) + C (2 * c), (X - C b) ^ 2, (monic_X_sub_C b).pow 2, ?_, ?_⟩
  · have h1 : (C a * (X - C b) + C (2 * c)).degree ≤ 1 := by compute_degree
    refine h1.trans_lt ?_
    rw [degree_pow, degree_X_sub_C]
    decide
  · have kernel_nonzero : (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) b) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
    simp only [map_add, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_ofNat]
    field_simp

theorem elliptic_function_rational_decomposition (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    ∃ U B : product_finite_type[X], B.Monic ∧ U.degree < B.degree ∧
      division_polynomial_partial_fractions l C = algebraMap product_finite_type[X] (RatFunc product_finite_type) (X * B + U) / algebraMap product_finite_type[X] (RatFunc product_finite_type) B := by
  obtain ⟨U, B, hB, h_dep_2, hs⟩ := sum_of_rational_functions_is_reduced (nonzero_points_finite l C).toFinset
    (fun T => algebraMap product_finite_type (RatFunc product_finite_type) ((derivative (f l)).eval (X_sub_C_ne_zero_2 T)) /
        (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (X_sub_C_ne_zero_2 T)) +
      2 * algebraMap product_finite_type (RatFunc product_finite_type) ((f l).eval (X_sub_C_ne_zero_2 T)) /
        (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (X_sub_C_ne_zero_2 T)) ^ 2) (fun T _ => partial_fraction_decomposition_leading_coefficient_wronskian _ _ _)
  refine ⟨U, B, hB, h_dep_2, ?_⟩
  rw [division_polynomial_partial_fractions, finsum_mem_eq_finite_toFinset_sum _ (nonzero_points_finite l C), hs, map_add, map_mul,
    RatFunc.algebraMap_X, add_div, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hB.ne_zero)]

theorem division_polynomial_monic (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] : (product_linear_factors_elliptic_torsion_conjecture l C).Monic := by
  rw [product_linear_factors_elliptic_torsion_conjecture, finprod_mem_eq_finite_toFinset_prod _ (nonzero_points_finite l C)]
  exact monic_prod_of_monic _ _ (fun T _ => monic_X_sub_C _)

theorem base_polynomial_eval_product (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (t : product_finite_type) :
    (product_linear_factors_elliptic_torsion_conjecture l C).eval t = 0 ↔ ∃ T ∈ nonzero_points_set l C, t = X_sub_C_ne_zero_2 T := by
  rw [product_linear_factors_elliptic_torsion_conjecture, finprod_mem_eq_finite_toFinset_prod _ (nonzero_points_finite l C), eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem f_l_has_triple_root_at_one (l : product_finite_type) : has_leading_coeff (f l) 3 1 := by
  have h1 : has_leading_coeff (X - 1 : product_finite_type[X]) 1 1 :=
    has_leading_coeff_congr (has_leading_coeff_sub has_leading_coeff_X (has_leading_coeff_zero_below_degree (p := (1 : product_finite_type[X])) (by simp))) rfl (by ring)
  have h2 : has_leading_coeff (X - C l) 1 1 := has_leading_coeff_congr (has_leading_coeff_sub has_leading_coeff_X (has_leading_coeff_zero_below_degree (by simp))) rfl (by ring)
  exact has_leading_coeff_congr (has_leading_coeff_mul (has_leading_coeff_mul has_leading_coeff_X h1) h2) rfl (by ring)

theorem f_l_squarefree {l : product_finite_type} (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) : Squarefree (f l) := by
  have e : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [e]
  refine Separable.squarefree ((separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_)
  · exact isCoprime_X_sub_C_of_isUnit_sub (by norm_num : (0 : product_finite_type) - 1 ≠ 0).isUnit
  · exact IsCoprime.mul_left
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm h_last_bound_2)).isUnit)
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm l_ne_one)).isUnit)

theorem nonzero_leading_coefficient_wronskian (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    (to_fin_conversion l C : product_finite_type) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.card_pos (α := C)).ne'

end step_function_structure_matrix_step_filtration_foundations

theorem coprime_wronskian_contradiction [CharZero K] {f A B : K[X]} (c : K) (hf : Squarefree f) (hcop : IsCoprime A B)
    (hA : 0 < A.natDegree)
    (h : f * (derivative A * B - A * derivative B) ^ 2 = A ^ 2 * (A + C c * B) * B) : False := by
  have h_poly_coeff_nonneg : A ≠ 0 := by rintro rfl; simp at hA
  have lex_value_group : ¬ IsUnit A := fun hu => by
    rw [natDegree_eq_zero_of_isUnit hu] at hA; exact lt_irrefl 0 hA
  obtain ⟨π, hπ, h_img_in_a⟩ := WfDvdMonoid.exists_irreducible_factor lex_value_group h_poly_coeff_nonneg
  obtain ⟨k, u, hu, integral_sq_bound⟩ := WfDvdMonoid.max_power_factor h_poly_coeff_nonneg hπ
  have h_lift_injective : ¬ π ∣ B := fun hB => hπ.not_isUnit (hcop.isUnit_of_dvd' h_img_in_a hB)
  have hp : Prime π := hπ.prime
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · exfalso; rw [pow_zero, one_mul] at integral_sq_bound; exact hu (integral_sq_bound ▸ h_img_in_a)
    · exact ⟨j, rfl⟩
  set w := C ((j : K) + 1) * derivative π * u * B + π * (derivative u * B - u * derivative B)
    with hw
  have hW : derivative A * B - A * derivative B = π ^ j * w := by
    rw [integral_sq_bound, hw]
    simp only [derivative_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have h_val_lt_one_17 : ¬ π ∣ w := by
    intro hd
    have h1 : π ∣ C ((j : K) + 1) * derivative π * u * B := by
      have := dvd_sub hd (dvd_mul_right π (derivative u * B - u * derivative B))
      rwa [hw, add_sub_cancel_right] at this
    have pi_ne_zero_2 : 0 < π.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hπ)
    rcases hp.dvd_or_dvd h1 with h1 | h1
    · rcases hp.dvd_or_dvd h1 with h1 | h1
      · rcases hp.dvd_or_dvd h1 with h1 | h1
        · have hu1 : IsUnit (C ((j : K) + 1)) := isUnit_C.2 (Ne.isUnit (Nat.cast_add_one_ne_zero j))
          exact hπ.not_isUnit (isUnit_of_dvd_unit h1 hu1)
        · have moller_character_formula : derivative π ≠ 0 := fun h0 => by
            rw [derivative_eq_zero.1 h0] at pi_ne_zero_2; exact lt_irrefl 0 pi_ne_zero_2
          have := natDegree_le_of_dvd h1 moller_character_formula
          have := natDegree_derivative_le π
          omega
      · exact hu h1
    · exact h_lift_injective h1
  rw [hW] at h
  have h' : π ^ (2 * j) * (f * w ^ 2) = π ^ (2 * j) * (π ^ 2 * (u ^ 2 * (A + C c * B) * B)) := by
    linear_combination h + (A + π ^ (j + 1) * u) * (A + C c * B) * B * integral_sq_bound
  have h2 := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h'
  have coprime_squares : IsCoprime (π ^ 2) (w ^ 2) := ((hπ.coprime_iff_not_dvd).2 h_val_lt_one_17).pow
  have hf2 : π ^ 2 ∣ f := coprime_squares.dvd_of_dvd_mul_right ⟨_, h2⟩
  exact hπ.not_isUnit (hf π (by rw [← sq]; exact hf2))

theorem implies_leading_coefficient_wronskian_2 (h_aeval_identity : polynomial_aeval_identity) : derivation_valuation_inequality := by
  intro product_finite_type _ _ _ l h_last_bound_2 l_ne_one C _ hD
  have hQR : Q l C ^ 3 = R l C ^ 2 := by
    simp [poly_g, x3, x4, tuple_l_a_P_Q_R] at hD
    linear_combination hD
  have hn := nonzero_leading_coefficient_wronskian l C
  obtain ⟨r, hQ, hR⟩ : ∃ r : product_finite_type, Q l C = r ^ 2 ∧ R l C = r ^ 3 := by
    by_cases hq : Q l C = 0
    · refine ⟨0, by simp [hq], ?_⟩
      have : R l C ^ 2 = 0 := by rw [← hQR, hq]; ring
      simpa using this
    · refine ⟨R l C / Q l C, ?_, ?_⟩
      · field_simp
        linear_combination hQR
      · field_simp
        linear_combination R l C * hQR
  obtain ⟨e, he⟩ : ∃ e : product_finite_type, e = (to_fin_conversion l C : product_finite_type) * r - a_le_t_minus_invR_times_J_t_eq_one l / 3 := ⟨_, rfl⟩
  obtain ⟨e2, e2_intertwining⟩ : ∃ e2 : product_finite_type, e2 = -(a_le_t_minus_invR_times_J_t_eq_one l / 3) - 2 * (to_fin_conversion l C : product_finite_type) * r := ⟨_, rfl⟩
  have hq_exists : 9 * (to_fin_conversion l C : product_finite_type) ^ 2 * Q l C = a_le_t_minus_invR_times_J_t_eq_one l ^ 2 - 3 * (l - 5 * sum_deriv_f_eval l C) := by
    unfold Q; field_simp
  have h_has_fderiv_2 : 2 * (to_fin_conversion l C : product_finite_type) ^ 3 * R l C =
      2 * a_le_t_minus_invR_times_J_t_eq_one l ^ 3 / 27 - a_le_t_minus_invR_times_J_t_eq_one l * (l - 5 * sum_deriv_f_eval l C) / 3 + (-4 * a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C - 7 * sum_2f_plus_x_deriv l C) := by
    unfold R; field_simp
  have c1 : l - 5 * sum_deriv_f_eval l C = e ^ 2 + 2 * e * e2 := by
    rw [he, e2_intertwining]; linear_combination (1 / 3 : product_finite_type) * hq_exists - 3 * (to_fin_conversion l C : product_finite_type) ^ 2 * hQ
  have c0 : -4 * a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C - 7 * sum_2f_plus_x_deriv l C = -(e ^ 2 * e2) := by
    have := c1
    rw [he, e2_intertwining] at this ⊢
    linear_combination -h_has_fderiv_2 + 2 * (to_fin_conversion l C : product_finite_type) ^ 3 * hR + (a_le_t_minus_invR_times_J_t_eq_one l / 3) * this
  have c2 : a_le_t_minus_invR_times_J_t_eq_one l = -(2 * e + e2) := by rw [he, e2_intertwining]; ring
  have hg : g l C = (X - Polynomial.C e) ^ 2 * (X - Polynomial.C e2) := by
    rw [g, c0, c1, c2]
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨U, B, hB, h_dep_2, hX⟩ := elliptic_function_rational_decomposition l C
  have h2 := h_aeval_identity product_finite_type l h_last_bound_2 l_ne_one C
  rw [hg] at h2
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at h2
  set A := X * B + U - Polynomial.C e * B with hA
  have hB0 := hB.ne_zero
  have h_minus_endo_mem : A.natDegree = B.natDegree + 1 := by
    have hXB : (X * B).natDegree = B.natDegree + 1 := by
      exact natDegree_X_mul hB0
    have ideal_restriction_norm_bound : (U - Polynomial.C e * B).natDegree < (X * B).natDegree := by
      rw [hXB]
      have := natDegree_le_natDegree h_dep_2.le
      have := natDegree_C_mul_le e B
      have := natDegree_sub_le U (Polynomial.C e * B)
      omega
    rw [show A = X * B + (U - Polynomial.C e * B) by rw [hA]; ring,
      natDegree_add_eq_left_of_natDegree_lt ideal_restriction_norm_bound, hXB]
  have h_poly_coeff_nonneg : A ≠ 0 := by intro h0; rw [h0] at h_minus_endo_mem; simp at h_minus_endo_mem
  obtain ⟨A1, hA1⟩ := gcd_dvd_left A B
  obtain ⟨sl2_triple_module_conversion, hB1⟩ := gcd_dvd_right A B
  have h_coprime_div := isCoprime_div_gcd_div_gcd (p := A) hB0
  have h_min_spec : gcd A B ≠ 0 := gcd_ne_zero_of_right hB0
  generalize gcd A B = G at hA1 hB1 h_coprime_div h_min_spec
  have hcop : IsCoprime A1 sl2_triple_module_conversion := by
    rw [hA1, hB1, mul_div_cancel_left₀ _ h_min_spec, mul_div_cancel_left₀ _ h_min_spec] at h_coprime_div
    exact h_coprime_div
  have a1_ne_zero : A1 ≠ 0 := by rintro rfl; rw [mul_zero] at hA1; exact h_poly_coeff_nonneg hA1
  have h_module_conv_ne_zero : sl2_triple_module_conversion ≠ 0 := by rintro rfl; rw [mul_zero] at hB1; exact hB0 hB1
  have h_last_component_28 : A1.natDegree = sl2_triple_module_conversion.natDegree + 1 := by
    rw [hA1, natDegree_mul h_min_spec a1_ne_zero] at h_minus_endo_mem
    rw [hB1, natDegree_mul h_min_spec h_module_conv_ne_zero] at h_minus_endo_mem
    omega
  have x_le_shift : division_polynomial_partial_fractions l C = algebraMap product_finite_type[X] (RatFunc product_finite_type) (A1 + Polynomial.C e * sl2_triple_module_conversion) /
      algebraMap product_finite_type[X] (RatFunc product_finite_type) sl2_triple_module_conversion := by
    rw [hX, show X * B + U = G * (A1 + Polynomial.C e * sl2_triple_module_conversion) by
        linear_combination hA1 - hA + Polynomial.C e * hB1,
      hB1, map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero h_min_spec)]
  rw [x_le_shift, quotient_rule_via_map _ _ h_module_conv_ne_zero] at h2
  have h_lift_seq_eq_limit := RatFunc.algebraMap_ne_zero h_module_conv_ne_zero
  refine coprime_wronskian_contradiction (e - e2) (f_l_squarefree h_last_bound_2 l_ne_one) hcop (by omega) ?_
  apply RatFunc.algebraMap_injective product_finite_type
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add] at h2
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h2 ⊢
  field_simp at h2
  linear_combination h2

theorem root_multiplicity_squared {p : K[X]} {a : ℕ} {α : K} (h : has_leading_coeff p a α) : has_leading_coeff (p ^ 2) (a + a) (α * α) := by
  rw [sq]; exact has_leading_coeff_mul h h

theorem wronskian_product_identity_leading_coefficient_wronskian (f N B N' B' : K[X]) (a c1 c0 : K)
    (eval_fst_ring_hom : f * (derivative N * B - N * derivative B) ^ 2 =
      (N ^ 3 + C a * N ^ 2 * B + C c1 * N * B ^ 2 + C c0 * B ^ 3) * B)
    (E2 : f * (derivative N' * B' - N' * derivative B') ^ 2 =
      (N' ^ 3 + C a * N' ^ 2 * B' + C c1 * N' * B' ^ 2 + C c0 * B' ^ 3) * B') :
    f * (derivative (N * B' - N' * B) * (B * B') - (N * B' - N' * B) * derivative (B * B')) *
        ((derivative N * B - N * derivative B) * B' ^ 2 +
          (derivative N' * B' - N' * derivative B') * B ^ 2) =
      (N * B' - N' * B) * (N ^ 2 * B' ^ 2 + N * N' * (B * B') + N' ^ 2 * B ^ 2 +
        C a * (N * B' + N' * B) * (B * B') + C c1 * (B * B') ^ 2) * (B * B') := by
  simp only [derivative_mul, derivative_sub]
  linear_combination B' ^ 4 * eval_fst_ring_hom - B ^ 4 * E2

section subgroup_uniqueness

variable {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type]

theorem division_polynomial_satisfies_cubic_identity (h_aeval_identity : polynomial_aeval_identity) (l : product_finite_type) (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1)
    (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] {U B : product_finite_type[X]} (hB : B.Monic)
    (hX : division_polynomial_partial_fractions l C = algebraMap product_finite_type[X] (RatFunc product_finite_type) (X * B + U) / algebraMap product_finite_type[X] (RatFunc product_finite_type) B) :
    f l * (derivative (X * B + U) * B - (X * B + U) * derivative B) ^ 2 =
      ((X * B + U) ^ 3 + Polynomial.C (a_le_t_minus_invR_times_J_t_eq_one l) * (X * B + U) ^ 2 * B +
        Polynomial.C (l - 5 * sum_deriv_f_eval l C) * (X * B + U) * B ^ 2 +
        Polynomial.C (-4 * a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C - 7 * sum_2f_plus_x_deriv l C) * B ^ 3) * B := by
  have h := h_aeval_identity product_finite_type l h_last_bound_2 l_ne_one C
  rw [hX, quotient_rule_via_map _ _ hB.ne_zero, g] at h
  have hB' := RatFunc.algebraMap_ne_zero hB.ne_zero
  apply RatFunc.algebraMap_injective product_finite_type
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C] at h
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h ⊢
  field_simp at h
  linear_combination h

theorem division_polynomial_injection {l : product_finite_type} (C C' : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] [Finite C']
    (h : product_linear_factors_elliptic_torsion_conjecture l C = product_linear_factors_elliptic_torsion_conjecture l C') : C ≤ C' := by
  intro T hT
  by_cases h0 : T = 0
  · rw [h0]; exact C'.zero_mem
  obtain ⟨T', ⟨base_eval_product, h_prod_measure⟩, hx⟩ := (base_polynomial_eval_product l C' (X_sub_C_ne_zero_2 T)).1
    (by rw [← h]; exact (base_polynomial_eval_product l C (X_sub_C_ne_zero_2 T)).2 ⟨T, ⟨hT, h0⟩, rfl⟩)
  cases T with
  | zero => exact absurd rfl h0
  | some x y hxy =>
    cases T' with
    | zero => exact absurd (Set.mem_singleton_iff.2 rfl) h_prod_measure
    | some x' y' hxy' =>
      simp only [X_sub_C_ne_zero_2] at hx
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · subst hy; exact base_eval_product
      · subst hy
        have := C'.neg_mem base_eval_product
        rwa [WeierstrassCurve.Affine.Point.neg_some] at this

theorem implies_leading_coefficient_wronskian_3 (h_function_identity : m_function_identity) (h_aeval_identity : polynomial_aeval_identity) (m_function_triviality_2 : m_function_triviality) : subgroup_uniqueness := by
  intro product_finite_type _ _ _ l h_last_bound_2 l_ne_one C C' _ _ hn fatou_component
  have hP : P l C = P l C' := by simpa [tuple_l_a_P_Q_R] using congrFun fatou_component 2
  have hQ : Q l C = Q l C' := by simpa [tuple_l_a_P_Q_R] using congrFun fatou_component 3
  have hR : R l C = R l C' := by simpa [tuple_l_a_P_Q_R] using congrFun fatou_component 4
  have quadratic_form_real_part_nonnegativity := nonzero_leading_coefficient_wronskian l C
  have h_nonneg_cast := nonzero_leading_coefficient_wronskian l C'
  have height_eq_one_when_in_ring : sum_deriv_f_eval l C = sum_deriv_f_eval l C' := by
    unfold Q at hQ; rw [hn] at hQ
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ h_nonneg_cast))).1 hQ
    linear_combination this / 15
  have algebraic_integral_closure_valuation_characterization : sum_2f_plus_x_deriv l C = sum_2f_plus_x_deriv l C' := by
    unfold R at hR; rw [hn, height_eq_one_when_in_ring] at hR
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ h_nonneg_cast))).1 hR
    linear_combination -this / 7
  have hp : p l C = p l C' := by unfold P at hP; linear_combination hP
  obtain ⟨U, B, hB, h_dep_2, hX⟩ := elliptic_function_rational_decomposition l C
  obtain ⟨U', B', hB', star_map_eq, hX'⟩ := elliptic_function_rational_decomposition l C'
  have eval_fst_ring_hom := division_polynomial_satisfies_cubic_identity h_aeval_identity l h_last_bound_2 l_ne_one C hB hX
  have E2 := division_polynomial_satisfies_cubic_identity h_aeval_identity l h_last_bound_2 l_ne_one C' hB' hX'
  rw [← height_eq_one_when_in_ring, ← algebraic_integral_closure_valuation_characterization] at E2
  have fiber_product_construction := wronskian_product_identity_leading_coefficient_wronskian _ _ _ _ _ _ _ _ eval_fst_ring_hom E2
  have h_idempotent_eq : division_polynomial_partial_fractions l C = division_polynomial_partial_fractions l C' := by
    by_contra kernel_nonzero
    set W := (X * B + U) * B' - (X * B' + U') * B with h_span_2
    have h_w_nonneg : W ≠ 0 := by
      intro h0; apply kernel_nonzero
      rw [hX, hX', div_eq_div_iff (RatFunc.algebraMap_ne_zero hB.ne_zero)
        (RatFunc.algebraMap_ne_zero hB'.ne_zero), ← map_mul, ← map_mul]
      congr 1; linear_combination h0
    have h_lin_form_bound : (B * B').natDegree = B.natDegree + B'.natDegree := hB.natDegree_mul hB'
    have hj : W.natDegree < B.natDegree + B'.natDegree := by
      rw [← h_lin_form_bound]
      refine natDegree_lt_natDegree h_w_nonneg ?_
      have hW : W = U * B' - U' * B := by rw [h_span_2]; ring
      rw [hW]
      have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have poly_eval_nonzero : B'.degree ≠ ⊥ := degree_ne_bot.2 hB'.ne_zero
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right poly_eval_nonzero h_dep_2
      · rw [degree_mul, degree_mul, add_comm B.degree]; exact WithBot.add_lt_add_right hB0 star_map_eq
    have hN : has_leading_coeff (X * B + U) (B.natDegree + 1) 1 := by
      have := natDegree_le_natDegree h_dep_2.le
      exact has_leading_coeff_congr (has_leading_coeff_add (has_leading_coeff_mul has_leading_coeff_X (monic_has_leading_coeff_one hB)) (has_leading_coeff_zero_below_degree (by omega))) (by omega)
        (by ring)
    have hN' : has_leading_coeff (X * B' + U') (B'.natDegree + 1) 1 := by
      have := natDegree_le_natDegree star_map_eq.le
      exact has_leading_coeff_congr (has_leading_coeff_add (has_leading_coeff_mul has_leading_coeff_X (monic_has_leading_coeff_one hB')) (has_leading_coeff_zero_below_degree (by omega))) (by omega)
        (by ring)
    have normalized_cross_term := has_leading_coeff_wronskian hN (monic_has_leading_coeff_one hB) (D := B.natDegree + B.natDegree) (by omega)
    have h_leading_coeff := has_leading_coeff_wronskian hN' (monic_has_leading_coeff_one hB') (D := B'.natDegree + B'.natDegree) (by omega)
    have hS := has_leading_coeff_add (has_leading_coeff_mul normalized_cross_term (root_multiplicity_squared (monic_has_leading_coeff_one hB')))
      (has_leading_coeff_congr (has_leading_coeff_mul h_leading_coeff (root_multiplicity_squared (monic_has_leading_coeff_one hB))) (add_comm _ _) rfl)
    have h_closed_ball_prop := has_leading_coeff_mul (monic_has_leading_coeff_one hB) (monic_has_leading_coeff_one hB')
    have h_tendsto_3 : has_leading_coeff W W.natDegree W.leadingCoeff := ⟨le_rfl, rfl⟩
    have zero_le_w_mul_d := has_leading_coeff_wronskian h_tendsto_3 h_closed_ball_prop (D := W.natDegree + (B.natDegree + B'.natDegree) - 1) (by omega)
    have hL := has_leading_coeff_mul (has_leading_coeff_mul (f_l_has_triple_root_at_one l) zero_le_w_mul_d) hS
    have hS1 := has_leading_coeff_mul (root_multiplicity_squared hN) (root_multiplicity_squared (monic_has_leading_coeff_one hB'))
    have hS2 := has_leading_coeff_mul (has_leading_coeff_mul hN hN') h_closed_ball_prop
    have det_diophantine := has_leading_coeff_mul (root_multiplicity_squared hN') (root_multiplicity_squared (monic_has_leading_coeff_one hB))
    have alg_dep_matroid_closure := has_leading_coeff_succ_zero (has_leading_coeff_mul (has_leading_coeff_mul (has_leading_coeff_const (a_le_t_minus_invR_times_J_t_eq_one l))
      (has_leading_coeff_add (has_leading_coeff_mul hN (monic_has_leading_coeff_one hB')) (has_leading_coeff_congr (has_leading_coeff_mul hN' (monic_has_leading_coeff_one hB)) (by omega) rfl)))
      h_closed_ball_prop)
    have ring_hom_row_transfer_2 := has_leading_coeff_succ_zero (has_leading_coeff_succ_zero (has_leading_coeff_mul (has_leading_coeff_const (l - 5 * sum_deriv_f_eval l C)) (root_multiplicity_squared h_closed_ball_prop)))
    have hSig := has_leading_coeff_add (has_leading_coeff_add (has_leading_coeff_add (has_leading_coeff_add hS1 (has_leading_coeff_congr hS2 (by omega) rfl))
      (has_leading_coeff_congr det_diophantine (by omega) rfl)) (has_leading_coeff_congr alg_dep_matroid_closure (by omega) rfl)) (has_leading_coeff_congr ring_hom_row_transfer_2 (by omega) rfl)
    have option_equiv_eq := has_leading_coeff_mul (has_leading_coeff_mul h_tendsto_3 hSig) h_closed_ball_prop
    rw [← fiber_product_construction] at option_equiv_eq
    have hc := option_equiv_eq.2.symm.trans (has_leading_coeff_congr hL (by omega) rfl).2
    have hlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_w_nonneg
    have hcast : ((2 * W.natDegree : ℕ) : product_finite_type) = ((2 * (B.natDegree + B'.natDegree) + 3 : ℕ) : product_finite_type) := by
      push_cast at hc ⊢
      apply mul_left_cancel₀ hlc
      linear_combination -hc
    have := Nat.cast_injective hcast
    omega
  have hM : M l (fiber_weighted_sum l C - fiber_weighted_sum l C') = 0 := by
    have h1 := h_function_identity product_finite_type l C
    have h2 := h_function_identity product_finite_type l C'
    have h_nonvanishing_result : normalized_rational_function l C = normalized_rational_function l C' := by unfold normalized_rational_function; rw [h_idempotent_eq, hn]
    rw [h_nonvanishing_result, h2, hp] at h1
    unfold M at h1 ⊢
    rw [derivative_sub_leading_coefficient_wronskian]
    linear_combination h1
  have hL := (m_function_triviality_2 product_finite_type l h_last_bound_2 l_ne_one (fiber_weighted_sum l C - fiber_weighted_sum l C') 0 0 (by simp [hM])).1
  rw [sub_eq_zero] at hL
  have hnR : ((to_fin_conversion l C' : ℕ) : RatFunc product_finite_type) ≠ 0 := by
    rw [← map_natCast (algebraMap product_finite_type (RatFunc product_finite_type))]
    exact (_root_.map_ne_zero _).2 h_nonneg_cast
  have hD0 := RatFunc.algebraMap_ne_zero (division_polynomial_monic l C).ne_zero
  have h_eval_ne_zero := RatFunc.algebraMap_ne_zero (division_polynomial_monic l C').ne_zero
  unfold fiber_weighted_sum at hL
  rw [hn, div_eq_div_iff (mul_ne_zero hnR hD0) (mul_ne_zero hnR h_eval_ne_zero)] at hL
  have h_wd_eq : derivative (product_linear_factors_elliptic_torsion_conjecture l C) * product_linear_factors_elliptic_torsion_conjecture l C' = product_linear_factors_elliptic_torsion_conjecture l C * derivative (product_linear_factors_elliptic_torsion_conjecture l C') := by
    apply RatFunc.algebraMap_injective product_finite_type
    rw [map_mul, map_mul]
    apply mul_left_cancel₀ hnR
    linear_combination hL
  have h_d_mul_d_inv := monic_eq_of_derivative_ratio_eq (division_polynomial_monic l C) (division_polynomial_monic l C') h_wd_eq
  exact le_antisymm (division_polynomial_injection C C' h_d_mul_d_inv) (division_polynomial_injection C' C h_d_mul_d_inv.symm)

end subgroup_uniqueness

theorem polynomial_aeval_identity_implies_derivation_bound (h_aeval_identity : polynomial_aeval_identity) : predicate_holds_elliptic_main_results := by
  intro product_finite_type _ _ _ l h_last_bound_2 l_ne_one C _
  refine ⟨?_, implies_leading_coefficient_wronskian_2 h_aeval_identity product_finite_type l h_last_bound_2 l_ne_one C⟩
  have h1 : l - 1 ≠ 0 := sub_ne_zero.2 l_ne_one
  simp [poly_f, x0_2, x1_2, tuple_l_a_P_Q_R, a]
  field_simp
  ring

end

end elliptic_torsion_conjecture.V.leading_coefficient_wronskian
