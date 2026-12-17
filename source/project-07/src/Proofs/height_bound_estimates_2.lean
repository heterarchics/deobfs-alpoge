module
public import Proofs.iterated_derivation_integrality
import Proofs.valuation_height_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.height_iterate_bounds
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

variable {F : Type} [Field F] [NumberField F]

theorem height_sum_bound_height_iterate_bounds {ι : Type*} (s : Finset ι) (g : ι → F) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, ht (g i) + s.card * Real.log 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := ht_add_le_valuation_height_bounds_5 (g a) (∑ i ∈ s, g i)
    push_cast
    linarith

theorem height_product_bound_height_iterate_bounds {ι : Type*} (s : Finset ι) (g : ι → F) :
    ht (∏ i ∈ s, g i) ≤ ∑ i ∈ s, ht (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := ht_mul_le_valuation_height_bounds_5 (g a) (∏ i ∈ s, g i)
    linarith

theorem ht_matrix_det_bound {r : ℕ} (X : Matrix (Fin r) (Fin r) F) {C : ℝ}
    (hX : ∀ i j, ht (X i j) ≤ C) : ht X.det ≤ r.factorial * (r * C + Real.log 2) := by
  rw [Matrix.det_apply]
  refine (height_sum_bound_height_iterate_bounds _ _).trans ?_
  have log_height_bound_2 : ∀ σ : Equiv.Perm (Fin r), ht (Equiv.Perm.sign σ • ∏ i, X (σ i) i) ≤ r * C := by
    intro σ
    have aeval_scaling_homogeneous_norm_and_integral_dependence : ht (Equiv.Perm.sign σ • ∏ i, X (σ i) i) = ht (∏ i, X (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
    refine (height_product_bound_height_iterate_bounds _ _).trans ?_
    calc ∑ i, ht (X (σ i) i) ≤ ∑ _i : Fin r, C := Finset.sum_le_sum fun i _ => hX _ _
      _ = r * C := by simp
  calc ∑ σ, ht (Equiv.Perm.sign σ • ∏ i, X (σ i) i) +
        ((Finset.univ : Finset (Equiv.Perm (Fin r))).card : ℝ) * Real.log 2
      ≤ ∑ _σ : Equiv.Perm (Fin r), ((r : ℝ) * C) +
        ((Finset.univ : Finset (Equiv.Perm (Fin r))).card : ℝ) * Real.log 2 := by
        gcongr with σ; exact log_height_bound_2 σ
    _ = r.factorial * (r * C + Real.log 2) := by
        simp [Finset.card_univ, Fintype.card_perm]; ring

theorem kernel_basis_height_bound {ρ κ : Type} [Fintype κ] (M : Matrix ρ κ F) (C : ℝ)
    (hC : 0 ≤ C) (hM : ∀ a b, ht (M a b) ≤ C) :
    ∃ v : κ → κ → F, (∀ k, M.mulVec (v k) = 0) ∧
      (∀ x, M.mulVec x = 0 → x ∈ Submodule.span F (Set.range v)) ∧
      ∀ k l, ht (v k l) ≤ (Fintype.card κ).factorial * (Fintype.card κ * C + 1) := by
  classical
  set N := Fintype.card κ with hN
  let S : ℕ → Prop := fun r => ∃ (f : Fin r → ρ) (c : Fin r → κ), (M.submatrix f c).det ≠ 0
  have hinj : ∀ {r : ℕ} (f : Fin r → ρ) (c : Fin r → κ), (M.submatrix f c).det ≠ 0 →
      Function.Injective c := by
    intro r f c h i j hij
    by_contra kernel_nonzero
    exact h (Matrix.det_zero_of_column_eq kernel_nonzero (fun k => by simp [Matrix.submatrix_apply, hij]))
  have h_s_le_bound : ∀ r, S r → r ≤ N := by
    rintro r ⟨f, c, h⟩
    simpa using Fintype.card_le_of_injective c (hinj f c h)
  have hS0 : S 0 := ⟨Fin.elim0, Fin.elim0, by simp⟩
  set r := Nat.findGreatest S N with hr
  have map_r_eq_s : S r := Nat.findGreatest_spec (P := S) (Nat.zero_le N) hS0
  have hmax : ¬ S (r + 1) := by
    intro h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) (h_s_le_bound _ h) h
  have hrN : r ≤ N := h_s_le_bound r map_r_eq_s
  obtain ⟨f, c, hΔ⟩ := map_r_eq_s
  have hc := hinj f c hΔ
  set A := M.submatrix f c with hA
  set Δ := A.det with delta_def
  let u : κ → Fin r → F := fun k => A.cramer (fun i => M (f i) k)
  let v : κ → κ → F := fun k => if k ∈ Set.range c then 0 else
      Δ • (Pi.single k (1 : F) : κ → F) - ∑ i, u k i • (Pi.single (c i) (1 : F) : κ → F)
  have det_bound_divisibility : ∀ X : Matrix (Fin r) (Fin r) F, (∀ i j, ht (X i j) ≤ C) →
      ht X.det ≤ N.factorial * (N * C + 1) := by
    intro X hX
    refine (ht_matrix_det_bound X hX).trans ?_
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hf : (r.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hrN
    have hr' : (r : ℝ) ≤ N := by exact_mod_cast hrN
    have : (r : ℝ) * C + Real.log 2 ≤ N * C + 1 := by nlinarith
    have h0 : 0 ≤ (r : ℝ) * C + Real.log 2 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
    calc (r.factorial : ℝ) * (r * C + Real.log 2) ≤ N.factorial * (r * C + Real.log 2) :=
          mul_le_mul_of_nonneg_right hf h0
      _ ≤ N.factorial * (N * C + 1) := mul_le_mul_of_nonneg_left this (by positivity)
  have hu : ∀ k i, ht (u k i) ≤ N.factorial * (N * C + 1) := by
    intro k i
    simp only [u, Matrix.cramer_apply]
    refine det_bound_divisibility _ fun a b => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hM _ _
    · exact hM _ _
  have h_eval_property : ∀ k, k ∉ Set.range c → ∀ a,
      M.mulVec (v k) a = Δ * M a k - ∑ i, u k i * M a (c i) := by
    intro k hk a
    simp only [v]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    simp [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum, mul_comm]
  have existence_of_differentiable_determinant_function : ∀ k, M.mulVec (v k) = 0 := by
    intro k
    by_cases hk : k ∈ Set.range c
    · simp only [v]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk), Matrix.mulVec_zero]
    funext a
    rw [h_eval_property k hk a, Pi.zero_apply]
    have : Invertible A := A.invertibleOfIsUnitDet (IsUnit.mk0 _ hΔ)
    let e : Fin (r + 1) ≃ Fin r ⊕ Unit :=
      (finSuccEquiv r).trans (Equiv.optionEquivSumPUnit.{0} (Fin r))
    let prodLift_x : Fin r ⊕ Unit → ρ := Sum.elim f fun _ => a
    let sup_map_matrix : Fin r ⊕ Unit → κ := Sum.elim c fun _ => k
    set b : Fin r → F := fun i => M (f i) k with hb
    set homogeneous_approximation : Matrix (Fin r) Unit F := Matrix.of fun i _ => b i with b_le_approximation
    set bounded_degree_nonvanishing : Matrix Unit (Fin r) F := Matrix.of fun _ j => M a (c j) with index_membership
    set hensel_lift_main : Matrix Unit Unit F := Matrix.of fun _ _ => M a k with h_sum_le_height
    have h0 : (M.submatrix (prodLift_x ∘ e) (sup_map_matrix ∘ e)).det = 0 := by
      by_contra h
      exact hmax ⟨prodLift_x ∘ e, sup_map_matrix ∘ e, h⟩
    have h1 : (M.submatrix (prodLift_x ∘ e) (sup_map_matrix ∘ e)).det = (M.submatrix prodLift_x sup_map_matrix).det := by
      rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self]
    have h2 : M.submatrix prodLift_x sup_map_matrix = Matrix.fromBlocks A homogeneous_approximation bounded_degree_nonvanishing hensel_lift_main := by
      ext (i | i) (j | j) <;> rfl
    have h3 : (hensel_lift_main - bounded_degree_nonvanishing * ⅟A * homogeneous_approximation).det = (hensel_lift_main - bounded_degree_nonvanishing * ⅟A * homogeneous_approximation) () () :=
      Matrix.det_unique _
    have hinv : A⁻¹.mulVec b = Δ⁻¹ • u k := by
      have hu' : u k = A.adjugate.mulVec b := Matrix.cramer_eq_adjugate_mulVec A b
      rw [hu', Matrix.inv_def, Ring.inverse_eq_inv']
      funext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, delta_def]
    have h4 : (hensel_lift_main - bounded_degree_nonvanishing * ⅟A * homogeneous_approximation) () () =
        M a k - ∑ i, M a (c i) * (A⁻¹.mulVec b) i := by
      rw [Matrix.invOf_eq_nonsing_inv]
      simp only [Matrix.sub_apply, Matrix.mul_apply, h_sum_le_height, index_membership, b_le_approximation, Matrix.of_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [h1, h2, Matrix.det_fromBlocks₁₁, h3, h4, hinv] at h0
    have h5 : Δ * (M a k - ∑ i, M a (c i) * (Δ⁻¹ • u k) i) =
        Δ * M a k - ∑ i, u k i * M a (c i) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [← h5]
    exact h0
  refine ⟨v, existence_of_differentiable_determinant_function, ?_, ?_⟩
  ·
    intro x hx
    have hvx : ∀ l, l ∉ Set.range c → (∑ k, (x k / Δ) • v k) l = x l := by
      intro l hl
      have hs : ∀ i, (Pi.single (c i) (1 : F) : κ → F) l = 0 := fun i =>
        Pi.single_eq_of_ne (fun h => hl ⟨i, h.symm⟩) _
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp only [v]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hl)]
        simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, hs,
          Pi.single_eq_same, mul_zero, Finset.sum_const_zero, sub_zero, mul_one]
        field_simp
      · intro k _ exists_compatible_beta
        by_cases hk : k ∈ Set.range c
        · simp only [v]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
          simp
        · simp only [v]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
          simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, hs,
            Pi.single_eq_of_ne (Ne.symm exists_compatible_beta), mul_zero, Finset.sum_const_zero, sub_zero]
      · simp
    set w := x - ∑ k, (x k / Δ) • v k with hw
    have h_sup_w_pos : M.mulVec w = 0 := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_sum, hx]
      simp [Matrix.mulVec_smul, existence_of_differentiable_determinant_function]
    have h_w_formula : ∀ l, l ∉ Set.range c → w l = 0 := fun l hl => by
      simp only [hw, Pi.sub_apply, hvx l hl, sub_self]
    have hwc : (fun i => w (c i)) = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero hΔ
      funext i'
      have h := congrFun h_sup_w_pos (f i')
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h ⊢
      simp only [hA, Matrix.submatrix_apply]
      rw [← h, ← Finset.sum_image (s := Finset.univ) (g := c)
        (f := fun l => M (f i') l * w l) (fun i _ j _ hij => hc hij)]
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
      rw [h_w_formula l fun ⟨i, hi⟩ => hl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩), mul_zero]
    have hw0 : w = 0 := by
      funext l
      by_cases hl : l ∈ Set.range c
      · obtain ⟨i, rfl⟩ := hl; exact congrFun hwc i
      · exact h_w_formula l hl
    have hxe : x = ∑ k, (x k / Δ) • v k := sub_eq_zero.mp hw0
    rw [hxe]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  ·
    intro k l
    by_cases hk : k ∈ Set.range c
    · simp only [v]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk), Pi.zero_apply, ht_zero_valuation_height_bounds_5]
      positivity
    simp only [v]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    by_cases hlk : l = k
    · subst hlk
      have : ∀ i, (Pi.single (c i) (1 : F) : κ → F) l = 0 := fun i =>
        Pi.single_eq_of_ne (fun h => hk ⟨i, h.symm⟩) _
      simp only [this, mul_zero, Finset.sum_const_zero, sub_zero, Pi.single_eq_same, mul_one]
      exact det_bound_divisibility A fun i j => hM _ _
    · rw [Pi.single_eq_of_ne hlk, mul_zero, zero_sub, ht_neg_valuation_height_bounds_5]
      by_cases hl : l ∈ Set.range c
      · obtain ⟨i₀, rfl⟩ := hl
        rw [Finset.sum_eq_single i₀]
        · simp only [Pi.single_eq_same, mul_one]; exact hu k i₀
        · intro i _ hi
          rw [Pi.single_eq_of_ne (fun h => hi (hc h.symm)), mul_zero]
        · simp
      · have : ∀ i, (Pi.single (c i) (1 : F) : κ → F) l = 0 := fun i =>
          Pi.single_eq_of_ne (fun h => hl ⟨i, h.symm⟩) _
        simp only [this, mul_zero, Finset.sum_const_zero, ht_zero_valuation_height_bounds_5]; positivity

theorem height_sum_bound_nat_index {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ht (f i) + s.card * Real.log 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := valuation_height_bounds_4.ht_add_le_valuation_height_bounds_5 (f a) (∑ i ∈ s, f i)
    push_cast
    linarith

theorem polynomial_product_coeff_height_bound {p q : F[X]} {D : ℕ} {C₁ C₂ : ℝ} (hp : p.natDegree ≤ D)
    (hC₁ : ∀ j, ht (p.coeff j) ≤ C₁) (hC₂ : ∀ j, ht (q.coeff j) ≤ C₂)
    (c2_nonneg : 0 ≤ C₂) (m : ℕ) : ht ((p * q).coeff m) ≤ (D + 1) * (C₁ + C₂ + 1) := by
  have hsum : (p * q).coeff m = ∑ i ∈ Finset.range (D + 1),
      p.coeff i * (if i ≤ m then q.coeff (m - i) else 0) := by
    conv_lhs => rw [p.as_sum_range' (D + 1) (Nat.lt_succ_of_le hp)]
    simp_rw [← C_mul_X_pow_eq_monomial]
    rw [Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [hsum]
  refine (height_sum_bound_nat_index _ _).trans ?_
  have log_height_bound_2 : ∀ i ∈ Finset.range (D + 1),
      ht (p.coeff i * (if i ≤ m then q.coeff (m - i) else 0)) ≤ C₁ + C₂ := by
    intro i _
    refine (valuation_height_bounds_4.ht_mul_le_valuation_height_bounds_5 _ _).trans (add_le_add (hC₁ i) ?_)
    split_ifs
    · exact hC₂ _
    · simpa using c2_nonneg
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h1 := Finset.sum_le_sum log_height_bound_2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  rw [Finset.card_range]
  push_cast at h1 ⊢
  nlinarith

theorem bivariate_coeff_height_from_vertex_height {P : F[X][X]} {H : ℝ} (h_height_bound_15 : max_coeff_nat_abs P ≤ H)
    (hH : 0 ≤ H) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ H := by
  classical
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · refine le_trans ?_ h_height_bound_15
      unfold max_coeff_nat_abs
      calc ht ((P.coeff i).coeff j) ≤ ∑ j' ∈ (P.coeff i).support, ht ((P.coeff i).coeff j') :=
            Finset.single_le_sum (f := fun j' => ht ((P.coeff i).coeff j'))
              (fun _ _ => valuation_height_bounds_4.height_nonneg_height_reduction_main_theorem _) hj
        _ ≤ _ := Finset.single_le_sum
              (f := fun i' => ∑ j' ∈ (P.coeff i').support, ht ((P.coeff i').coeff j'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => valuation_height_bounds_4.height_nonneg_height_reduction_main_theorem _) hi
    · rw [Polynomial.notMem_support_iff.mp hj, valuation_height_bounds_4.ht_zero_valuation_height_bounds_5]
      exact hH
  · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.coeff_zero, valuation_height_bounds_4.ht_zero_valuation_height_bounds_5]
    exact hH

theorem polynomial_division_height_bound {P : F[X][X]} (hP : P.Monic) {g : ℕ} {H : ℝ}
    (h_deg_le_2 : bounded_bivariate_polynomial P g) (h_height_bound_15 : ∀ i j, ht ((P.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) (k : ℕ) :
    ∀ (D : ℕ) (C : ℝ) (A : F[X][X]), (∀ j, P.natDegree + k ≤ j → A.coeff j = 0) →
      (∀ j, (A.coeff j).natDegree ≤ D) → (∀ i j, ht ((A.coeff i).coeff j) ≤ C) → 0 ≤ C →
      ∃ Q R : F[X][X], A = P * Q + R ∧ (∀ j, P.natDegree ≤ j → R.coeff j = 0) ∧
        (∀ j, (R.coeff j).natDegree ≤ D + k * g) ∧
        ∀ i j, ht ((R.coeff i).coeff j) ≤ ((D + k * g + 2 : ℕ) : ℝ) ^ k * (C + k * (H + 1)) := by
  induction k with
  | zero =>
    intro D C A hA hD hC _
    refine ⟨0, A, by simp, fun j hj => hA j (by simpa using hj), fun j => by simpa using hD j,
      fun i j => by simpa using hC i j⟩
  | succ k ih =>
    intro D C A hA hD hC valuation_compat_3
    set n := P.natDegree
    set c := A.coeff (n + k)
    set A' := A - Polynomial.C c * X ^ k * P with hA'
    have hcoeff : ∀ j, A'.coeff j = A.coeff j - c * (if k ≤ j then P.coeff (j - k) else 0) := by
      intro j
      rw [hA', coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    have h_decode_nonzero : ∀ j, n + k ≤ j → A'.coeff j = 0 := by
      intro j hj
      rw [hcoeff]
      simp only [show k ≤ j by omega, ↓reduceIte]
      rcases hj.lt_or_eq with hj | hj
      · rw [hA j (by omega), coeff_eq_zero_of_natDegree_lt (by omega : n < j - k)]
        simp
      · subst hj
        rw [show n + k - k = n by omega, hP.coeff_natDegree, mul_one]
        exact sub_self _
    have hz : ∀ j i, ht ((if k ≤ j then P.coeff (j - k) else 0).coeff i) ≤ H := by
      intro j i
      split_ifs
      · exact h_height_bound_15 _ _
      · simpa using hH
    have h_fixed_point_2 : ∀ j, (if k ≤ j then P.coeff (j - k) else (0 : F[X])).natDegree ≤ g := by
      intro j
      split_ifs
      · exact h_deg_le_2.2 _
      · simp
    have h_entropy_bound_4 : c.natDegree ≤ D := hD _
    have hD' : ∀ j, (A'.coeff j).natDegree ≤ D + g := by
      intro j
      rw [hcoeff]
      refine (natDegree_sub_le _ _).trans (max_le ((hD j).trans (by omega)) ?_)
      exact natDegree_mul_le.trans (add_le_add h_entropy_bound_4 (h_fixed_point_2 j))
    have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hC' : ∀ i j, ht ((A'.coeff i).coeff j) ≤ (D + 2) * (C + H + 1) := by
      intro i j
      rw [hcoeff, coeff_sub]
      refine (valuation_height_bounds_4.ht_sub_le _ _).trans ?_
      have h1 := hC i j
      have h2 := polynomial_product_coeff_height_bound (p := c) h_entropy_bound_4 (fun j => hC _ j) (hz i) hH j
      nlinarith
    obtain ⟨Q, R, hQR, r_nonneg, h_nm, main_result_ref⟩ :=
      ih (D + g) ((D + 2) * (C + H + 1)) A' h_decode_nonzero hD' hC' (by positivity)
    refine ⟨Q + Polynomial.C c * X ^ k, R, ?_, r_nonneg, fun j => (h_nm j).trans (le_of_eq (by ring)),
      fun i j => (main_result_ref i j).trans ?_⟩
    · have : A = A' + Polynomial.C c * X ^ k * P := (sub_add_cancel A _).symm
      rw [this, hQR]
      ring
    · have hX : D + g + k * g + 2 = D + (k + 1) * g + 2 := by ring
      rw [hX]
      set Y : ℝ := ((D + (k + 1) * g + 2 : ℕ) : ℝ)
      have h_bound_plus_kappa : (D : ℝ) + 2 ≤ Y := by
        simp only [Y]
        push_cast
        nlinarith [(Nat.cast_nonneg (k + 1 : ℕ) : (0 : ℝ) ≤ _), (Nat.cast_nonneg g : (0 : ℝ) ≤ _)]
      have h_r_bound_le_qy : (1 : ℝ) ≤ Y := by
        have : (0 : ℝ) ≤ D := Nat.cast_nonneg _
        linarith
      have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have opaque_X_property_from_group_data : (D + 2) * (C + H + 1) + k * (H + 1) ≤ Y * (C + ((k + 1 : ℕ) : ℝ) * (H + 1)) := by
        push_cast
        have h1 : (D + 2) * (C + H + 1) ≤ Y * (C + H + 1) :=
          mul_le_mul_of_nonneg_right h_bound_plus_kappa (by positivity)
        have h2 : (k : ℝ) * (H + 1) ≤ Y * (k * (H + 1)) := by
          have : 0 ≤ (k : ℝ) * (H + 1) := by positivity
          nlinarith
        nlinarith
      calc Y ^ k * ((D + 2) * (C + H + 1) + k * (H + 1))
          ≤ Y ^ k * (Y * (C + ((k + 1 : ℕ) : ℝ) * (H + 1))) :=
            mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (by positivity)
        _ = Y ^ (k + 1) * (C + ((k + 1 : ℕ) : ℝ) * (H + 1)) := by ring

theorem power_relation_reduction {P A : F[X][X]} (hP : P.Monic) {g : ℕ} {H C : ℝ} (h_deg_le_2 : bounded_bivariate_polynomial P g)
    (h_height_bound_15 : max_coeff_nat_abs P ≤ H) (g_analytic_at : bounded_bivariate_polynomial A g) (hAC : ∀ i j, ht ((A.coeff i).coeff j) ≤ C)
    (hH : 0 ≤ H) (hC : 0 ≤ C) :
    ∃ Q R : F[X][X], A = P * Q + R ∧ (∀ j, P.natDegree ≤ j → R.coeff j = 0) ∧
      (∀ j, (R.coeff j).natDegree ≤ (g + 1) ^ 2) ∧
      ∀ i j, ht ((R.coeff i).coeff j) ≤ (g + 2) ^ (4 * (g + 2) ^ 2) * (1 + H + C) := by
  obtain ⟨Q, R, hQR, r_nonneg, h_nm, main_result_ref⟩ := polynomial_division_height_bound hP h_deg_le_2
    (bivariate_coeff_height_from_vertex_height h_height_bound_15 hH) hH (g + 1) g C A
    (fun j hj => coeff_eq_zero_of_natDegree_lt (by have := g_analytic_at.1; omega)) g_analytic_at.2 hAC hC
  refine ⟨Q, R, hQR, r_nonneg, fun j => (h_nm j).trans (by nlinarith), fun i j => (main_result_ref i j).trans ?_⟩
  set Y : ℝ := (g : ℝ) + 2
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    simp only [Y]
    linarith
  have hb : ((g + (g + 1) * g + 2 : ℕ) : ℝ) ≤ Y ^ 2 := by
    simp only [Y]
    push_cast
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ _)]
  have corollary_Q : (0 : ℝ) ≤ ((g + (g + 1) * g + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((g + (g + 1) * g + 2 : ℕ) : ℝ) ^ (g + 1) ≤ Y ^ (2 * (g + 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ corollary_Q hb _
  have h2 : C + ((g + 1 : ℕ) : ℝ) * (H + 1) ≤ Y * (1 + H + C) := by
    simp only [Y]
    push_cast
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ _)]
  have h3 : Y ^ (2 * (g + 1) + 1) ≤ Y ^ (4 * (g + 2) ^ 2) :=
    pow_le_pow_right₀ h_r_bound_le_qy (by nlinarith)
  have hpos : 0 ≤ C + ((g + 1 : ℕ) : ℝ) * (H + 1) := by positivity
  calc ((g + (g + 1) * g + 2 : ℕ) : ℝ) ^ (g + 1) * (C + ((g + 1 : ℕ) : ℝ) * (H + 1))
      ≤ Y ^ (2 * (g + 1)) * (Y * (1 + H + C)) :=
        mul_le_mul h1 h2 hpos (by positivity)
    _ = Y ^ (2 * (g + 1) + 1) * (1 + H + C) := by ring
    _ ≤ Y ^ (4 * (g + 2) ^ 2) * (1 + H + C) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H + C) := rfl

theorem ht_sum_le_sum_ht_plus_log2 {α : Type} (s : Finset α) (a : α → F) :
    ht (∑ i ∈ s, a i) ≤ ∑ i ∈ s, ht (a i) + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have := ht_add_le_valuation_height_bounds_5 (a i) (∑ j ∈ s, a j)
    push_cast
    linarith

theorem polynomial_product_degree_height_bound {ι : Type} (s : Finset ι) (B : ι → F[X]) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (total_coeff_degree : ∀ i, (B i).natDegree ≤ g) (h_approx_bound_10 : ∀ i j, ht ((B i).coeff j) ≤ H) :
    (∏ i ∈ s, B i).natDegree ≤ s.card * g ∧
      ∀ m, ht ((∏ i ∈ s, B i).coeff m) ≤ ((g : ℝ) + 2) ^ (s.card + 1) * (H + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun m => ?_⟩
    simp only [Finset.prod_empty, coeff_one]
    split_ifs
    · rw [ht_one_valuation_height_bounds_5]; positivity
    · rw [ht_zero_valuation_height_bounds_5]; positivity
  | insert i s hi ih =>
    obtain ⟨h1_2, ih_result_4⟩ := ih
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine ⟨?_, fun m => ?_⟩
    · calc _ ≤ (B i).natDegree + (∏ j ∈ s, B j).natDegree := natDegree_mul_le
        _ ≤ (s.card + 1) * g := by nlinarith [total_coeff_degree i]
    · have h1 := polynomial_product_coeff_height_bound (D := g) (total_coeff_degree i) (h_approx_bound_10 i) ih_result_4 (by positivity) m
      set X : ℝ := ((g : ℝ) + 2) ^ (s.card + 1)
      have hX : (g : ℝ) + 2 ≤ X := le_self_pow₀ (by linarith) (by omega)
      have hp : ((g : ℝ) + 2) ^ (s.card + 1 + 1) = ((g : ℝ) + 2) * X := by rw [pow_succ]; ring
      rw [hp]
      calc _ ≤ ((g : ℝ) + 1) * (H + X * (H + 1) + 1) := by exact_mod_cast h1
        _ ≤ _ := by nlinarith

theorem numeric_inequality_for_height_estimates {N frobenius_element : ℕ} {C0 H : ℝ} (hN : N ≤ frobenius_element) (valuation_compat_3 : 0 ≤ C0) (hH : 0 ≤ H) :
    (N : ℝ) * (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) + N ≤
      frobenius_element * (C0 + frobenius_element.factorial * (frobenius_element * C0 + 1) + 1) * (1 + H) := by
  have term_tavyeb : (N : ℝ) ≤ frobenius_element := by exact_mod_cast hN
  have hf : (N.factorial : ℝ) ≤ frobenius_element.factorial := by exact_mod_cast Nat.factorial_le hN
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have rational_in_zmultiples_implies_zero : (0 : ℝ) ≤ N.factorial := Nat.cast_nonneg _
  have h1 : (N.factorial : ℝ) * (N * (C0 * (1 + H)) + 1) ≤
      N.factorial * (N * C0 + 1) * (1 + H) := by
    have : (N : ℝ) * (C0 * (1 + H)) + 1 ≤ (N * C0 + 1) * (1 + H) := by nlinarith
    calc _ ≤ (N.factorial : ℝ) * ((N * C0 + 1) * (1 + H)) := mul_le_mul_of_nonneg_left this rational_in_zmultiples_implies_zero
      _ = _ := by ring
  have h2 : (N : ℝ) * (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) + N ≤
      N * (C0 + N.factorial * (N * C0 + 1) + 1) * (1 + H) := by
    have := mul_le_mul_of_nonneg_left h1 valuation_bound_submodule_2
    nlinarith
  refine h2.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  apply mul_le_mul term_tavyeb _ (by positivity) (by positivity)
  gcongr

end valuation_height_bounds_4.heights_valuations_kahler.height_iterate_bounds
