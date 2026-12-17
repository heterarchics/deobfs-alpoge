import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_extension

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace cone_valuation_comparison

section
variable {K Ω : Type} [Field K] [Field Ω]

theorem alg_hom_val_one {O : ValuationSubring Ω} {x : Ω} (hx : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  have a := (O.valuation_le_one_iff x).2 h1
  have b := (O.valuation_le_one_iff _).2 h2
  refine le_antisymm a ?_
  calc (1 : O.ValueGroup) = O.valuation (x * x⁻¹) := by rw [mul_inv_cancel₀ hx, map_one]
    _ = O.valuation x * O.valuation x⁻¹ := map_mul _ _ _
    _ ≤ O.valuation x * 1 := mul_le_mul_right b _
    _ = O.valuation x := mul_one _

theorem valuation_one_implies_unit_cone_valuation_derivations {O : ValuationSubring Ω} {x : Ω} (h : O.valuation x = 1) :
    x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    simp at h
  · rw [map_inv₀, h, inv_one]

theorem sum_derivations_apply_cone_valuation_derivations [CharZero Ω] {ι : Type} (s : Finset ι) (D : ι → Derivation ℚ Ω Ω) (x : Ω) :
    (∑ k ∈ s, D k) x = ∑ k ∈ s, D k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, ih]

theorem polynomial_eval_valuation_bound (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω} (hw : O.valuation w = 1)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M) :
    O.valuation (P.eval₂ f w) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow, hw, one_pow, mul_one]
  exact hM i

theorem derivation_polynomial_eval_valuation_bound [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M)
    (hM' : ∀ i, O.valuation (D (f (P.coeff i))) ≤ M) :
    O.valuation (D (P.eval₂ f w)) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hD]
  refine Valuation.map_add_le _ ?_ ?_
  · have hi : O.valuation (i : Ω) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O i)
    have h1 : O.valuation (i • w ^ (i - 1) • (c * w)) ≤ 1 := by
      rw [nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, map_pow, hw, one_pow, one_mul,
        mul_one]
      exact mul_le_one' hi hc
    rw [smul_eq_mul, map_mul]
    calc _ ≤ O.valuation (f (P.coeff i)) * 1 := mul_le_mul_right h1 _
      _ ≤ M := by rw [mul_one]; exact hM i
  · rw [smul_eq_mul, map_mul, map_pow, hw, one_pow, one_mul]
    exact hM' i

theorem relation_descend {O : ValuationSubring Ω} {z : Ω} (hz : z ≠ 0) {A B : O.ValueGroup}
    (h : O.valuation z * A ≤ O.valuation z * B) : A ≤ B := by
  have fatou_component : O.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  have := mul_le_mul_right h (O.valuation z)⁻¹
  rwa [inv_mul_cancel_left₀ fatou_component, inv_mul_cancel_left₀ fatou_component] at this

theorem derivation_quotient_rule_cone_valuation_derivations [CharZero Ω] (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0) :
    z * D (y / z) = D y - y / z * D z := by
  obtain ⟨q, rfl⟩ : ∃ q, y = q * z := ⟨y / z, by rw [div_mul_cancel₀ _ hz]⟩
  rw [mul_div_assoc, div_self hz, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem derivation_quotient_valuation_bound_cone_valuation_derivations [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0)
    (hy : O.valuation (D y) ≤ O.valuation y) (hz' : O.valuation (D z) ≤ O.valuation z) :
    O.valuation (D (y / z)) ≤ O.valuation (y / z) := by
  have h_aeval_eq_5 : O.valuation y = O.valuation (y / z) * O.valuation z := by
    rw [← map_mul, div_mul_cancel₀ _ hz]
  refine relation_descend hz ?_
  rw [← map_mul, derivation_quotient_rule_cone_valuation_derivations D hz, mul_comm (O.valuation z), ← h_aeval_eq_5]
  refine Valuation.map_sub_le _ hy ?_
  rw [map_mul, h_aeval_eq_5]
  exact mul_le_mul_right hz' _

theorem derivation_quotient_valuation_unit_bound [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω}
    (hz : z ≠ 0)
    (h_val_bound_7 : O.valuation z = 1) (hyz : O.valuation (y / z) ≤ 1)
    (hy : O.valuation (D y) ≤ 1) (hz' : O.valuation (D z) ≤ 1) :
    O.valuation (D (y / z)) ≤ 1 := by
  have : O.valuation (z * D (y / z)) ≤ 1 := by
    rw [derivation_quotient_rule_cone_valuation_derivations D hz]
    refine Valuation.map_sub_le _ hy ?_
    rw [map_mul]
    exact mul_le_one' hyz hz'
  rwa [map_mul, h_val_bound_7, one_mul] at this

theorem subfield_closure_is_quotients (f : K →+* Ω) (w : Ω) {ξ : Ω}
    (h : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    ∃ P Q : Polynomial K, ξ = P.eval₂ f w / Q.eval₂ f w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 h
  have hle : Subring.closure (insert w (Set.range f)) ≤ (Polynomial.eval₂RingHom f w).range := by
    rw [Subring.closure_le]
    rintro x (rfl | ⟨c, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C c, by simp⟩
  obtain ⟨P, rfl⟩ := hle hy
  obtain ⟨Q, rfl⟩ := hle hz
  exact ⟨P, Q, rfl⟩

theorem matrix_det_valuation_bound_cone_valuation_derivations (O : ValuationSubring Ω) {m : ℕ} (M : Matrix (Fin m) (Fin m) Ω)
    (h : ∀ i j, O.valuation (M i j) ≤ 1) : O.valuation M.det ≤ 1 := by
  rw [O.valuation_le_one_iff]
  let M' : Matrix (Fin m) (Fin m) O := fun i j => ⟨M i j, (O.valuation_le_one_iff _).1 (h i j)⟩
  have hM : M = O.subtype.mapMatrix M' := by ext i j; rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

theorem log2_le_level [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (D (f y)) ≤ O.valuation (f y))
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := subfield_closure_is_quotients f w hξ
  have coefficients_realizable_as_mvpolynomials : ∀ P : Polynomial K, O.valuation (D (P.eval₂ f w)) ≤ O.valuation (P.eval₂ f w) :=
    fun P => derivation_polynomial_eval_valuation_bound O f hw D hc hD P (hg P) fun i => (hf _).trans (hg P i)
  by_cases hQ : Q.eval₂ f w = 0
  · simp [hQ]
  have := derivation_quotient_valuation_bound_cone_valuation_derivations O D hQ (coefficients_realizable_as_mvpolynomials P) (coefficients_realizable_as_mvpolynomials Q)
  set ξ := P.eval₂ f w / Q.eval₂ f w
  rw [map_div₀]
  by_cases h0 : O.valuation ξ = 0
  · rw [h0, div_zero]
    exact zero_le
  · calc O.valuation (D ξ) / O.valuation ξ ≤ O.valuation ξ / O.valuation ξ := by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left this _
      _ = 1 := div_self h0

theorem derivation_log_valuation_bound_unit [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (f y) ≤ 1 → O.valuation (D (f y)) ≤ 1)
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) (h1 : O.valuation ξ = 1) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := subfield_closure_is_quotients f w hξ
  have hQ : Q.eval₂ f w ≠ 0 := by
    intro h
    rw [h, div_zero, map_zero] at h1
    exact zero_ne_one h1
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    rintro rfl
    exact hQ (Polynomial.eval₂_zero _ _)
  obtain ⟨k, hk, hmax⟩ := Q.support.exists_max_image (fun i => O.valuation (f (Q.coeff i)))
    (Polynomial.nonempty_support_iff.2 h_log_height_nonneg_2)
  have hd : Q.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  have hfd : f (Q.coeff k) ≠ 0 := (map_ne_zero f).2 hd
  have h_val_lt_one_11 : O.valuation (f (Q.coeff k)) ≠ 0 := (Valuation.ne_zero_iff _).2 hfd
  have aeval_height_bound_height_valuation_bounds : ∀ S : Polynomial K, (Polynomial.C (Q.coeff k)⁻¹ * S).eval₂ f w =
      (f (Q.coeff k))⁻¹ * S.eval₂ f w := by
    intro S
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_inv₀]
  have neg_varpi_le_xi : P.eval₂ f w / Q.eval₂ f w = (Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w /
      (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w := by
    rw [aeval_height_bound_height_valuation_bounds, aeval_height_bound_height_valuation_bounds, mul_div_mul_left _ _ (inv_ne_zero hfd)]
  rw [neg_varpi_le_xi] at h1 ⊢
  have one_minus_eps_commutes_with_ad : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * Q).coeff i)) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hi : i ∈ Q.support
    · calc _ ≤ (O.valuation (f (Q.coeff k)))⁻¹ * O.valuation (f (Q.coeff k)) :=
            mul_le_mul_right (hmax i hi) _
        _ = 1 := inv_mul_cancel₀ h_val_lt_one_11
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, map_zero, mul_zero]
      exact zero_le
  have h_q_plus_one_bound : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w) = 1 := by
    refine le_antisymm (polynomial_eval_valuation_bound O f hw _ one_minus_eps_commutes_with_ad) ?_
    have := hg (Polynomial.C (Q.coeff k)⁻¹ * Q) k
    rwa [Polynomial.coeff_C_mul, inv_mul_cancel₀ hd, map_one, map_one] at this
  have aeval_val_le_one : (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w ≠ 0 := by
    intro h
    rw [h, map_zero] at h_q_plus_one_bound
    exact zero_ne_one h_q_plus_one_bound
  have hP1 : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) = 1 := by
    rw [← div_mul_cancel₀ ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) aeval_val_le_one, map_mul, h1, h_q_plus_one_bound,
      one_mul]
  have hPc : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * P).coeff i)) ≤ 1 :=
    fun i => hP1 ▸ hg _ i
  have h_divisor_2 := derivation_polynomial_eval_valuation_bound O f hw D hc hD _ hPc fun i => hf _ (hPc i)
  have h_diff_on_aeval := derivation_polynomial_eval_valuation_bound O f hw D hc hD _ one_minus_eps_commutes_with_ad fun i => hf _ (one_minus_eps_commutes_with_ad i)
  rw [map_div₀, h1, div_one]
  exact derivation_quotient_valuation_unit_bound O D aeval_val_le_one h_q_plus_one_bound h1.le h_divisor_2 h_diff_on_aeval

end

section
variable {n : ℕ} {X Y : transcendence_cone_data n} (ι : Y.K →+* X.K) (R : dense_subspace_structure X) (a : X.K)

abbrev pair_shift : Y.K →+* R.Ω := (algebraMap X.K R.Ω).comp ι

def def_witt_product_neg_z (k : Fin n) : R.Ω := algebraMap X.K R.Ω (X.D k a / a)

def extend_derivations_to_adjoin (c : Matrix (Fin n) (Fin n) Y.K) : Fin (n + 1) → Derivation ℚ R.Ω R.Ω :=
  Fin.cons (α := fun _ => Derivation ℚ R.Ω R.Ω) (R.D 0) fun j =>
    ∑ k, pair_shift ι R (c j k) • (R.D k.succ - def_witt_product_neg_z R a k • R.D 0)

def change (c : Matrix (Fin n) (Fin n) Y.K) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.Ω :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → R.Ω) (Fin.cons (α := fun _ => R.Ω) 1 0)
    fun j => Fin.cons (α := fun _ => R.Ω) (-∑ k, pair_shift ι R (c j k) * def_witt_product_neg_z R a k)
      fun k => pair_shift ι R (c j k))

theorem cone_matrix_entry_succ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (x : R.Ω) :
    extend_derivations_to_adjoin ι R a c j.succ x = ∑ k, pair_shift ι R (c j k) * (R.D k.succ x - def_witt_product_neg_z R a k * R.D 0 x) := by
  simp only [extend_derivations_to_adjoin, Fin.cons_succ, sum_derivations_apply_cone_valuation_derivations, Derivation.smul_apply, Derivation.sub_apply,
    smul_eq_mul]

theorem cone_change_det_eq_map_det (c : Matrix (Fin n) (Fin n) Y.K) : (change ι R a c).det = pair_shift ι R c.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, RingHom.map_det]
  simp [change, Matrix.submatrix, RingHom.mapMatrix_apply, Matrix.map]

theorem cone_matrix_factorization (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    (Matrix.of fun i l => extend_derivations_to_adjoin ι R a c i (ξ l) / ξ l) =
      change ι R a c * Matrix.of fun i l => R.D i (ξ l) / ξ l := by
  ext i l
  induction i using Fin.cases with
  | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, change, extend_derivations_to_adjoin]
  | succ j =>
    rw [Matrix.of_apply, cone_matrix_entry_succ, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [change, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero]
    rw [Finset.sum_div, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem cone_wronskian_scaling (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    multiplicity_limsup (extend_derivations_to_adjoin ι R a c) ξ = pair_shift ι R c.det * multiplicity_limsup R.D ξ := by
  unfold multiplicity_limsup
  rw [cone_matrix_factorization, Matrix.det_mul, cone_change_det_eq_map_det]

theorem three_term_max_bound (F : Derivation ℚ Y.K Y.K) (y : Y.K) : F y = ∑ k, Y.D.repr F k * Y.D k y := by
  conv_lhs => rw [← Y.D.sum_repr F]
  rw [sum_derivations_apply_cone_valuation_derivations]
  simp [Derivation.smul_apply]

def fst_divisor_height (E : Fin n → Derivation ℚ Y.K Y.K) : Matrix (Fin n) (Fin n) Y.K :=
  Matrix.of fun j k => Y.D.repr (E j) k

theorem derivation_wronskian_det_formula (E : Fin n → Derivation ℚ Y.K Y.K) (v : Fin n → Y.K) :
    multiplicity_limsup E v = (fst_divisor_height E).det * multiplicity_limsup Y.D v := by
  unfold multiplicity_limsup
  rw [← Matrix.det_mul]
  congr 1
  ext j i
  simp [Matrix.mul_apply, fst_divisor_height, three_term_max_bound (E j), Finset.sum_div, mul_div_assoc]

end

end cone_valuation_comparison

theorem cone_valuation_comparison : implies_valuation_comparison := by
  intro hML effective_transfer_property_holds n X Y ι R a O hτ ha hG log_height_division_bound
  have hD : ∀ k y, ι (Y.D k y) = X.D k (ι y) := ((hML n X).1 Y ι hτ).1
  obtain ⟨hw1, height_one_integral_cond⟩ := hG
  have gauss_sum_quadratic : ∀ (P : Polynomial Y.K) i, O.valuation (cone_valuation_comparison.pair_shift ι R (P.coeff i)) ≤
      O.valuation (P.eval₂ (cone_valuation_comparison.pair_shift ι R) (R.u * algebraMap X.K R.Ω a)) := by
    intro P i
    have := height_one_integral_cond (P.map ι) i
    rwa [Polynomial.coeff_map, Polynomial.aeval_def, Polynomial.eval₂_map] at this
  have e0 : ∀ x : X.K, R.D 0 (algebraMap X.K R.Ω x) = 0 := R.euler.2
  have e1 : ∀ (k : Fin n) (x : X.K),
      R.D k.succ (algebraMap X.K R.Ω x) = algebraMap X.K R.Ω (X.D k x) :=
    fun k => (R.extend k).2
  have hw0 : R.D 0 (R.u * algebraMap X.K R.Ω a) = 1 * (R.u * algebraMap X.K R.Ω a) := by
    rw [Derivation.leibniz, e0, R.euler.1, smul_eq_mul, smul_eq_mul]
    ring
  have hws : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n),
      cone_valuation_comparison.extend_derivations_to_adjoin ι R a c j.succ (R.u * algebraMap X.K R.Ω a) =
        0 * (R.u * algebraMap X.K R.Ω a) := by
    intro c j
    rw [cone_valuation_comparison.cone_matrix_entry_succ, zero_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : cone_valuation_comparison.def_witt_product_neg_z R a k * algebraMap X.K R.Ω a =
        algebraMap X.K R.Ω (X.D k a) := by
      rw [cone_valuation_comparison.def_witt_product_neg_z, ← map_mul, div_mul_cancel₀ _ ha]
    rw [Derivation.leibniz, Derivation.leibniz, e0, e1, (R.extend k).1, R.euler.1, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (-(cone_valuation_comparison.pair_shift ι R (c j k) * R.u)) * hk
  have rational_in_zmultiples_implies_zero : ∀ y, R.D 0 (cone_valuation_comparison.pair_shift ι R y) = 0 := fun y => e0 (ι y)
  have bilinear_form_sub_left : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (y : Y.K),
      cone_valuation_comparison.extend_derivations_to_adjoin ι R a c j.succ (cone_valuation_comparison.pair_shift ι R y) =
        cone_valuation_comparison.pair_shift ι R (∑ k, c j k * Y.D k y) := by
    intro c j y
    rw [cone_valuation_comparison.cone_matrix_entry_succ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rational_in_zmultiples_implies_zero, mul_zero, sub_zero, map_mul]
    simp only [cone_valuation_comparison.pair_shift, RingHom.comp_apply, e1, hD]
  obtain ⟨⟨E, u, trunc_error_bound_2, hE⟩, ⟨E', u', h_transfer_witness, hu', h_k_exists_2⟩⟩ := effective_transfer_property_holds n Y _ log_height_division_bound
  have h_special_derivation : ∀ (F : Fin n → Derivation ℚ Y.K Y.K) (j : Fin n) (y : Y.K),
      ∑ k, cone_valuation_comparison.fst_divisor_height F j k * Y.D k y = F j y := by
    intro F j y
    rw [cone_valuation_comparison.three_term_max_bound (F j) y]
    rfl
  have key : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (v : Fin n → Y.K) (ξ : Fin (n + 1) → R.Ω),
      c.det * multiplicity_limsup Y.D v = 1 →
      (∀ i l, O.valuation (cone_valuation_comparison.extend_derivations_to_adjoin ι R a c i (ξ l) / ξ l) ≤ 1) →
      O.valuation (multiplicity_limsup R.D ξ) ≤
        O.valuation (algebraMap X.K R.Ω (ι (multiplicity_limsup Y.D v))) := by
    intro c v ξ hc h_p_divides
    have h1 := cone_valuation_comparison.cone_wronskian_scaling ι R a c ξ
    have h2 : multiplicity_limsup R.D ξ = cone_valuation_comparison.pair_shift ι R (multiplicity_limsup Y.D v) *
        multiplicity_limsup (cone_valuation_comparison.extend_derivations_to_adjoin ι R a c) ξ := by
      rw [h1, ← mul_assoc, ← map_mul, mul_comm (multiplicity_limsup Y.D v), hc, map_one, one_mul]
    have h3 : O.valuation (multiplicity_limsup (cone_valuation_comparison.extend_derivations_to_adjoin ι R a c) ξ) ≤ 1 := by
      unfold multiplicity_limsup
      exact cone_valuation_comparison.matrix_det_valuation_bound_cone_valuation_derivations O _ fun i l => h_p_divides i l
    rw [h2, map_mul]
    calc _ ≤ O.valuation (cone_valuation_comparison.pair_shift ι R (multiplicity_limsup Y.D v)) * 1 :=
          mul_le_mul_right h3 _
      _ = _ := mul_one _
  refine ⟨u, u', fun i => ?_, fun ξ hξ => ⟨?_, fun h1 => ?_⟩⟩
  · obtain ⟨h0, hm, hinv⟩ := cone_valuation_comparison.valuation_one_implies_unit_cone_valuation_derivations (hu' i)
    refine cone_valuation_comparison.alg_hom_val_one ((map_ne_zero (cone_valuation_comparison.pair_shift ι R)).2 h0)
      (ValuationSubring.mem_comap.1 hm) ?_
    have := ValuationSubring.mem_comap.1 hinv
    rwa [map_inv₀] at this
  · refine key (cone_valuation_comparison.fst_divisor_height E) u ξ ?_ fun i l => ?_
    · rw [← cone_valuation_comparison.derivation_wronskian_det_formula, trunc_error_bound_2]
    induction i using Fin.cases with
    | zero =>
      refine cone_valuation_comparison.log2_le_level O _ hw1 gauss_sum_quadratic (R.D 0) (c := 1) (by simp) hw0 (fun y => ?_)
        (hξ l)
      rw [rational_in_zmultiples_implies_zero, map_zero]
      exact zero_le
    | succ j =>
      refine cone_valuation_comparison.log2_le_level O _ hw1 gauss_sum_quadratic _ (c := 0) (by simp) (hws _ j) (fun y => ?_)
        (hξ l)
      rw [bilinear_form_sub_left, h_special_derivation]
      by_cases hy : y = 0
      · simp [hy]
      have h := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hE j y))
      rw [map_div₀, map_div₀] at h
      have fatou_component : O.valuation (cone_valuation_comparison.pair_shift ι R y) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
      calc _ = O.valuation (cone_valuation_comparison.pair_shift ι R (E j y)) /
              O.valuation (cone_valuation_comparison.pair_shift ι R y) * O.valuation (cone_valuation_comparison.pair_shift ι R y) :=
            (div_mul_cancel₀ _ fatou_component).symm
        _ ≤ 1 * O.valuation (cone_valuation_comparison.pair_shift ι R y) := mul_le_mul_left h _
        _ = _ := one_mul _
  · refine key (cone_valuation_comparison.fst_divisor_height E') u' ξ ?_ fun i l => ?_
    · rw [← cone_valuation_comparison.derivation_wronskian_det_formula, h_transfer_witness]
    induction i using Fin.cases with
    | zero =>
      refine cone_valuation_comparison.derivation_log_valuation_bound_unit O _ hw1 gauss_sum_quadratic (R.D 0) (c := 1) (by simp) hw0
        (fun y _ => ?_) (hξ l) (h1 l)
      rw [rational_in_zmultiples_implies_zero, map_zero]
      exact zero_le
    | succ j =>
      refine cone_valuation_comparison.derivation_log_valuation_bound_unit O _ hw1 gauss_sum_quadratic _ (c := 0) (by simp) (hws _ j)
        (fun y hy => ?_) (hξ l) (h1 l)
      rw [bilinear_form_sub_left, h_special_derivation]
      have hm : y ∈ O.comap (cone_valuation_comparison.pair_shift ι R) :=
        ValuationSubring.mem_comap.2 ((O.valuation_le_one_iff _).1 hy)
      exact (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (h_k_exists_2 j y hm))

end bounded_height_framework.height_bound_conjectures_2.Cone
