import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace lam_integral_main

open bounded_height_framework.V.extended_scheme_height_properties

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def ratio_pair (x : K) : Ω[K⁄L] := x⁻¹ • KaehlerDifferential.D L K x

lemma valuation_of_one_is_zero_valuation_and_integral_decomposition : ratio_pair L (1 : K) = 0 := by
  simp [ratio_pair]

lemma valuation_of_zero_is_zero_valuation_and_integral_decomposition : ratio_pair L (0 : K) = 0 := by
  simp [ratio_pair]

lemma valuation_mul_valuation_and_integral_decomposition {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : ratio_pair L (a * b) = ratio_pair L a + ratio_pair L b := by
  simp only [ratio_pair, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  rw [show a⁻¹ * b⁻¹ * a = b⁻¹ by rw [mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one],
    show a⁻¹ * b⁻¹ * b = a⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one], add_comm]

lemma valuation_inv_valuation_and_integral_decomposition {a : K} (ha : a ≠ 0) : ratio_pair L a⁻¹ = -ratio_pair L a := by
  have h := valuation_mul_valuation_and_integral_decomposition (L := L) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuation_of_one_is_zero_valuation_and_integral_decomposition] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma valuation_pow_nat_valuation_and_integral_decomposition {a : K} (ha : a ≠ 0) (n : ℕ) : ratio_pair L (a ^ n) = (n : K) • ratio_pair L a := by
  induction n with
  | zero => simp [valuation_of_one_is_zero_valuation_and_integral_decomposition]
  | succ n ih =>
    rw [pow_succ, valuation_mul_valuation_and_integral_decomposition (pow_ne_zero n ha) ha, ih, Nat.cast_succ, add_smul, one_smul]

lemma valuation_pow_int_valuation_and_integral_decomposition {a : K} (ha : a ≠ 0) (j : ℤ) : ratio_pair L (a ^ j) = (j : K) • ratio_pair L a := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact valuation_pow_nat_valuation_and_integral_decomposition ha n
  · rw [zpow_negSucc, valuation_inv_valuation_and_integral_decomposition (pow_ne_zero _ ha), valuation_pow_nat_valuation_and_integral_decomposition ha, Int.cast_negSucc, neg_smul]

lemma valuation_decomposition_via_uniformizer {O : ValuationSubring K} {π y : K} (h : uniformizer_with_discrete_value_group O π) (hy : y ≠ 0) :
    ∃ (j : ℤ) (w : K), O.valuation w = 1 ∧ ratio_pair L y = (j : K) • ratio_pair L π + ratio_pair L w := by
  obtain ⟨hu, hd⟩ := h
  have hπ : π ≠ 0 := hu.1
  obtain ⟨j, hj⟩ := hd y hy
  have h_val_ne_zero : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ
  have pi_j_ne_zero : π ^ j ≠ 0 := zpow_ne_zero j hπ
  refine ⟨j, y * (π ^ j)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀, map_zpow₀, hj, mul_inv_cancel₀ (zpow_ne_zero j h_val_ne_zero)]
  · have hw : y * (π ^ j)⁻¹ ≠ 0 := mul_ne_zero hy (inv_ne_zero pi_j_ne_zero)
    have hyw : y = π ^ j * (y * (π ^ j)⁻¹) := by
      rw [mul_left_comm, mul_inv_cancel₀ pi_j_ne_zero, mul_one]
    conv_lhs => rw [hyw]
    rw [valuation_mul_valuation_and_integral_decomposition pi_j_ne_zero hw, valuation_pow_int_valuation_and_integral_decomposition hπ]

variable (L) in
def lam (n : ℕ) (v : Fin n → K) : ExteriorAlgebra K Ω[K⁄L] :=
  ExteriorAlgebra.ιMulti K n fun i => ratio_pair L (v i)

lemma lam_succ_decomposition (n : ℕ) (v : Fin (n + 1) → K) :
    lam L (n + 1) v = ExteriorAlgebra.ι K (ratio_pair L (v 0)) * lam L n (fun i => v i.succ) := by
  rw [lam, ExteriorAlgebra.ιMulti_succ_apply]
  rfl

lemma scaled_wedge_equals_lam (n : ℕ) (c : K) (y : Fin n → K) :
    (((c / ∏ i, y i) • kaehler_differential_wedge L n y : ⋀[K]^n Ω[K⁄L]) : ExteriorAlgebra K Ω[K⁄L]) =
      c • lam L n y := by
  rw [Submodule.coe_smul, kaehler_differential_wedge, exteriorPower.ιMulti_apply_coe, lam, div_eq_mul_inv,
    ← Finset.prod_inv_distrib, mul_smul]
  congr 1
  simp only [ratio_pair]
  rw [AlternatingMap.map_smul_univ]

variable (L) in
def approx_condition_A (O O' : ValuationSubring K) (π : K) (n : ℕ) (x : ExteriorAlgebra K Ω[K⁄L]) : Prop :=
  ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin n → K) (g' : Fin t' → K)
    (u' : Fin t' → Fin (n + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
    (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧
    x = ∑ a, g a • (ExteriorAlgebra.ι K (ratio_pair L π) * lam L n (u a)) + ∑ a, g' a • lam L (n + 1) (u' a)

variable {O O' : ValuationSubring K} {π : K} {n : ℕ}

lemma zero_shift_leq_id : approx_condition_A L O O' π n 0 :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩

lemma shift_additive_bounds {x y : ExteriorAlgebra K Ω[K⁄L]} (hx : approx_condition_A L O O' π n x) (hy : approx_condition_A L O O' π n y) :
    approx_condition_A L O O' π n (x + y) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  obtain ⟨s, s', f, v, f', v', ceiling_quotient_formula, degree_formula_local_embedding_approximation, rfl⟩ := hy
  refine ⟨t + s, t' + s', Fin.append g f, Fin.append u v, Fin.append g' f', Fin.append u' v',
    ?_, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h1 a
    · simpa using ceiling_quotient_formula a
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h2 a
    · simpa using degree_formula_local_embedding_approximation a
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

lemma integral_decomposition_smul {c : K} (hc : c ∈ O') {x : ExteriorAlgebra K Ω[K⁄L]} (hx : approx_condition_A L O O' π n x) :
    approx_condition_A L O O' π n (c • x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  refine ⟨t, t', fun a => c * g a, u, fun a => c * g' a, u',
    fun a => ⟨mul_mem hc (h1 a).1, (h1 a).2⟩, fun a => ⟨mul_mem hc (h2 a).1, (h2 a).2⟩, ?_⟩
  simp only [smul_add, Finset.smul_sum, smul_smul]

lemma integral_decomposition_finset_sum {ι : Type} (s : Finset ι) (x : ι → ExteriorAlgebra K Ω[K⁄L])
    (hx : ∀ a ∈ s, approx_condition_A L O O' π n (x a)) : approx_condition_A L O O' π n (∑ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_shift_leq_id
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact shift_additive_bounds (hx a (Finset.mem_insert_self a s))
      (ih fun b hb => hx b (Finset.mem_insert_of_mem hb))

lemma integral_decomposition_mul_lam (h : uniformizer_with_discrete_value_group O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    approx_condition_A L O O' π m (ExteriorAlgebra.ι K (ratio_pair L y) * lam L m u) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [valuation_of_zero_is_zero_valuation_and_integral_decomposition] using (zero_shift_leq_id : approx_condition_A L O O' π m 0)
  obtain ⟨j, w, hw, hdl⟩ := valuation_decomposition_via_uniformizer (L := L) h hy
  refine ⟨1, 1, ![(j : K)], ![u], ![1], ![Fin.cons w u], ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    exact ⟨intCast_mem O' j, hu⟩
  · intro a
    fin_cases a
    refine ⟨one_mem O', fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, lam_succ_decomposition]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, one_smul, hdl, map_add,
      map_smul, add_mul, smul_mul_assoc]

lemma lam_mul_ext_gen_is_integral (h : uniformizer_with_discrete_value_group O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    approx_condition_A L O O' π (m + 1)
      (ExteriorAlgebra.ι K (ratio_pair L y) * (ExteriorAlgebra.ι K (ratio_pair L π) * lam L m u)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [valuation_of_zero_is_zero_valuation_and_integral_decomposition] using (zero_shift_leq_id : approx_condition_A L O O' π (m + 1) 0)
  obtain ⟨j, w, hw, hdl⟩ := valuation_decomposition_via_uniformizer (L := L) h hy
  refine ⟨1, 0, ![-1], ![Fin.cons w u], Fin.elim0, Fin.elim0, ?_, fun a => a.elim0, ?_⟩
  · intro a
    fin_cases a
    refine ⟨neg_mem (one_mem O'), fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, lam_succ_decomposition]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul, hdl,
      map_add, map_smul, add_mul, smul_mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
      smul_zero, zero_add]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := K) (ratio_pair L w) (ratio_pair L π)),
      neg_mul]

lemma integral_ext_mul_gen (h : uniformizer_with_discrete_value_group O π) (y : K) {x : ExteriorAlgebra K Ω[K⁄L]}
    (hx : approx_condition_A L O O' π n x) : approx_condition_A L O O' π (n + 1) (ExteriorAlgebra.ι K (ratio_pair L y) * x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine shift_additive_bounds (integral_decomposition_finset_sum _ _ fun a _ => ?_) (integral_decomposition_finset_sum _ _ fun a _ => ?_)
  · rw [mul_smul_comm]
    exact integral_decomposition_smul (h1 a).1 (lam_mul_ext_gen_is_integral h y n (u a) (h1 a).2)
  · rw [mul_smul_comm]
    exact integral_decomposition_smul (h2 a).1 (integral_decomposition_mul_lam h y (n + 1) (u' a) (h2 a).2)

lemma lam_is_integral (h : uniformizer_with_discrete_value_group O π) : ∀ (p : ℕ) (y : Fin (p + 1) → K), approx_condition_A L O O' π p (lam L (p + 1) y)
  | 0, y => by
    rw [lam_succ_decomposition]
    exact integral_decomposition_mul_lam h (y 0) 0 _ (fun i => i.elim0)
  | p + 1, y => by
    rw [lam_succ_decomposition]
    exact integral_ext_mul_gen h (y 0) (lam_is_integral h p _)

end lam_integral_main

theorem lam_integral_main : matrix_split_data := by
  intro L K _ _ _ p O O' π ω h nonvanishing_log_representation
  obtain ⟨t, c, y, hc, rfl⟩ := nonvanishing_log_representation
  have h_approx_cond_2 : lam_integral_main.approx_condition_A L O O' π p
      ((submodule_2 L (fun a => c a / ∏ i, y a i) y : ⋀[K]^(p + 1) Ω[K⁄L]) :
        ExteriorAlgebra K Ω[K⁄L]) := by
    simp only [submodule_2, Submodule.coe_sum, lam_integral_main.scaled_wedge_equals_lam]
    exact lam_integral_main.integral_decomposition_finset_sum _ _ fun a _ =>
      lam_integral_main.integral_decomposition_smul (hc a) (lam_integral_main.lam_is_integral h p (y a))
  obtain ⟨t, t', g, u, g', u', h1, h2, he⟩ := h_approx_cond_2
  refine ⟨t, t', g, u, g', u', h1, h2, ?_⟩
  apply Subtype.ext
  rw [he]
  simp only [submodule_2, Submodule.coe_add, Submodule.coe_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [show π * ∏ i, u a i = ∏ i, (Fin.cons π (u a) : Fin (p + 1) → K) i by
      rw [Fin.prod_cons], lam_integral_main.scaled_wedge_equals_lam, lam_integral_main.lam_succ_decomposition]
    simp only [Fin.cons_zero, Fin.cons_succ]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [lam_integral_main.scaled_wedge_equals_lam]

end bounded_height_framework.schanuel_main
