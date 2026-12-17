import Proofs.witt_vector_filtration_12
import Proofs.poly_coefficient_norm_bounds
import Proofs.witt_vector_filtration_6
import Proofs.mv_polynomial_l1_norm

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open Matrix bounded_height_framework.One
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent bounded_rational_expression bounded_poly_closure_properties_holds)

section
variable {L ι : Type} [Field L] {n : ℕ}

private theorem nonarchimedean_abs_value_finite_sum_bound {α : Type} {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (s : Finset α) (f : α → L)
    {X : ℝ} (hX : 0 ≤ X) (h : ∀ a ∈ s, w (f a) ≤ X) : w (∑ a ∈ s, f a) ≤ X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hX
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hw _ _).trans (max_le (h a (Finset.mem_insert_self a s))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

private theorem determinant_factorial_bound (w : AbsoluteValue L ℝ) {m : ℕ} (A : Matrix (Fin m) (Fin m) L)
    (hA : ∀ a b, w (A a b) ≤ 1) : w A.det ≤ m.factorial ∧ (IsNonarchimedean w → w A.det ≤ 1) := by
  have term : ∀ σ : Equiv.Perm (Fin m), w (((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, A (σ i) i) ≤ 1 :=
      fun σ => by
    have hs : w ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [map_mul, hs, one_mul, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => w.nonneg _) fun i _ => hA _ _
  rw [det_apply']
  refine ⟨(w.sum_le _ _).trans ?_, fun hw => nonarchimedean_abs_value_finite_sum_bound hw _ _ zero_le_one fun σ _ => term σ⟩
  refine (Finset.sum_le_card_nsmul _ _ 1 fun σ _ => term σ).trans ?_
  simp [Fintype.card_perm]

private theorem submatrix_det_polynomial_representation (M : Matrix ι (Fin n) L) {m : ℕ} (hm : m ≤ n) (r : Fin m → ι)
    (f : Fin m → Fin n) :
    ∃ P : MvPolynomial (ι × Fin n) ℤ, main_estimates_and_descent ((n + 1) ^ 2) P ∧
      MvPolynomial.aeval (fun q : ι × Fin n => M q.1 q.2) P = (M.submatrix r f).det := by
  classical
  let A : Matrix (Fin m) (Fin m) (MvPolynomial (ι × Fin n) ℤ) :=
      Matrix.of fun a b => MvPolynomial.X (r a, f b)
  obtain ⟨-, -, hX, -, -, -, -, -, -, -, -, -, -, det_bound_divisibility, -, -, -⟩ :=
    bounded_poly_closure_properties_holds (ι × Fin n) (Fin m) 1 0 0 0
  obtain ⟨mono, -⟩ := bounded_poly_closure_properties_holds (ι × Fin n) (Fin m) (m * (1 + m)) ((n + 1) ^ 2) A.det 0
  refine ⟨A.det, mono ?_ (by simpa using det_bound_divisibility A fun a b => hX _), ?_⟩
  · have := Nat.mul_le_mul hm (Nat.add_le_add_left hm 1)
    nlinarith
  · rw [AlgHom.map_det]
    congr 1
    ext a b
    simp [A]

private theorem lead_as_poly_eval (M : Matrix ι (Fin n) L) (r : Fin n → ι) (j : Fin (n + 1)) :
    ∃ P : MvPolynomial (ι × Fin n) ℤ, main_estimates_and_descent ((n + 1) ^ 2) P ∧
      MvPolynomial.aeval (fun q : ι × Fin n => M q.1 q.2) P = lead M r j :=
  submatrix_det_polynomial_representation M j.is_le _ _

private theorem evaluation_of_sl2_at_point (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (h : ∀ i, lead M τ i ≠ 0) :
    ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
        (∀ i k, k < i → B i k = 0) ∧
      (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
      (∀ l i, Y l i * lead M τ i.succ = next_lead_determinant M τ i l) ∧ ∀ a i, a < i → Y (τ a) i = 0 := by
  classical
  choose c h₁ h₂ h₃ using fun i : Fin n => exists_triu_vector M τ i (h i.castSucc)
  let C : Matrix (Fin n) (Fin n) L := fun j i => c i j
  let d : Fin n → L := fun i => lead M τ i.succ / lead M τ i.castSucc
  have hd : ∀ i, d i ≠ 0 := fun i => div_ne_zero (h _) (h _)
  have hC : C.IsUpperTriangular := fun i j hji => h₂ j i hji
  have f_z : IsUnit C.det := by
    rw [det_of_isUpperTriangular hC, Finset.prod_eq_one fun i _ => h₁ i]
    exact isUnit_one
  have _inst : Invertible C := C.invertibleOfIsUnitDet f_z
  have h_coeff_bound_6 : C⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hC
  have diag : ∀ i, C⁻¹ i i = 1 := fun i => by
    have e := congrFun (congrFun (C.nonsing_inv_mul f_z) i) i
    rw [mul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), one_apply_eq] at e
    · simpa [C, h₁] using e
    · rcases lt_or_gt_of_ne hj with hj | hj
      · rw [h_coeff_bound_6 hj, zero_mul]
      · rw [show C j i = 0 from hC hj, mul_zero]
  refine ⟨M * C * diagonal fun i => (d i)⁻¹, diagonal d * C⁻¹, ?_, fun i k hki => ?_, fun i => ?_,
    fun l i => ?_, fun a i hai => ?_⟩
  · rw [Matrix.mul_assoc (M * C), ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      show (fun i => (d i)⁻¹ * d i) = fun _ => (1 : L) from funext fun i => inv_mul_cancel₀ (hd i),
          diagonal_one,
      Matrix.one_mul, mul_nonsing_inv_cancel_right _ _ f_z]
  · rw [diagonal_mul, h_coeff_bound_6 hki, mul_zero]
  · rw [diagonal_mul, diag, mul_one]
    exact div_mul_cancel₀ _ (h _)
  · rw [mul_diagonal, mul_apply, triangular_row_identity M τ i (h₁ i) (h₂ i) (h₃ i) l]
    simp only [C, d]
    field_simp
    rw [mul_right_comm, mul_div_cancel_right₀ _ (h _)]
  · rw [mul_diagonal, mul_apply]
    simp only [C]
    rw [h₃ i a hai, zero_mul]

private theorem submatrix_product_compatibility {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L}
    (hM : M = Y * B) {m : ℕ}
    (hm : m ≤ n) (r : Fin m → ι) (f : Fin m → Fin n)
    (h : ∀ a b (p : Fin n), m ≤ p → Y (r a) p * B p (f b) = 0) :
    M.submatrix r f = Y.submatrix r (Fin.castLE hm) * B.submatrix (Fin.castLE hm) f := by
  ext a b
  rw [hM, submatrix_apply, mul_apply, mul_apply]
  exact (sum_truncation_equality hm _ fun p hp => h a b p hp).symm

private theorem unit_diagonal_submatrix_det_one {Y : Matrix ι (Fin n) L} {τ : Fin n → ι} (h_r_bound_le_qy : ∀ i, Y (τ i) i = 1)
    (log_height_nonneg : ∀ a i, a < i → Y (τ a) i = 0) {m : ℕ} (hm : m ≤ n) :
    (Y.submatrix (τ ∘ Fin.castLE hm) (Fin.castLE hm)).det = 1 := by
  rw [det_of_isLowerTriangular _ fun a b hab => ?_]
  · exact Finset.prod_eq_one fun a _ => h_r_bound_le_qy _
  · exact log_height_nonneg _ _ (Fin.lt_def.2 (by simpa using hab))

private theorem lead_minor_factorization {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L} (hM : M = Y * B)
    (hB : ∀ i k, k < i → B i k = 0) (r : Fin n → ι) (j : Fin (n + 1)) :
    lead M r j = (Y.submatrix (r ∘ Fin.castLE j.is_le) (Fin.castLE j.is_le)).det *
      ∏ b : Fin j, B (Fin.castLE j.is_le b) (Fin.castLE j.is_le b) := by
  rw [lead, submatrix_product_compatibility hM j.is_le _ _ fun a b p hp =>
      mul_eq_zero_of_right _ (hB p _ (Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega))),
    det_mul, det_of_isUpperTriangular (M := B.submatrix _ _) fun a b hab =>
      hB _ _ (Fin.lt_def.2 (by simpa using hab))]
  rfl

private theorem pivot_determinant_identity {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L}
    {τ : Fin n → ι}
    (hM : M = Y * B) (hB : ∀ i k, k < i → B i k = 0) (h_r_bound_le_qy : ∀ i, Y (τ i) i = 1)
    (log_height_nonneg : ∀ a i, a < i → Y (τ a) i = 0) (i k : Fin n) :
    lead M τ i.castSucc * B i k =
      (M.submatrix (τ ∘ Fin.castLE i.2) (Function.update (Fin.castLE i.2) (Fin.last i) k)).det := by
  classical
  rw [submatrix_product_compatibility hM i.2 (τ ∘ Fin.castLE i.2)
      (Function.update (Fin.castLE i.2) (Fin.last i) k) fun a b p hp =>
      mul_eq_zero_of_left (log_height_nonneg _ _ (Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega))) _,
    det_mul, unit_diagonal_submatrix_det_one h_r_bound_le_qy log_height_nonneg, one_mul, det_of_isUpperTriangular fun a b hab => ?_,
        Fin.prod_univ_castSucc,
    lead_minor_factorization hM hB, unit_diagonal_submatrix_det_one h_r_bound_le_qy log_height_nonneg, one_mul]
  · simp only [submatrix_apply, Function.update_of_ne (Fin.castSucc_lt_last _).ne,
        Function.update_self]
    rfl
  · have hb : b ≠ Fin.last i := (lt_of_lt_of_le hab (Fin.le_last a)).ne
    simp only [submatrix_apply, Function.update_of_ne hb]
    exact hB _ _ (Fin.lt_def.2 (by simpa using hab))

private theorem geometric_sum_two_pow (a : Fin n) :
    ∑ j ∈ Finset.univ.filter (· < a), (2 : ℝ) ^ (j : ℕ) = 2 ^ (a : ℕ) - 1 := by
  have ha := a.2
  rw [Finset.sum_filter]
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (a : ℕ) then (2 : ℝ) ^ j else 0),
      ← Finset.sum_filter,
    show (Finset.range n).filter (· < (a : ℕ)) = Finset.range a by ext j; simp; omega,
    geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

private theorem triangular_factor_entry_bound {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L} {τ : Fin n → ι}
    (hM : M = Y * B)
    (h_r_bound_le_qy : ∀ i, Y (τ i) i = 1) (log_height_nonneg : ∀ a i, a < i → Y (τ a) i = 0) {w : AbsoluteValue L ℝ}
    (hY : ∀ l i, w (Y l i) ≤ 1) (k : Fin n) {X : ℝ} (hX : ∀ l, w (M l k) ≤ X) (a : Fin n) :
    w (B a k) ≤ 2 ^ (a : ℕ) * X ∧ (IsNonarchimedean w → w (B a k) ≤ X) := by
  classical
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  have schwarz_form_and_metric_smoothness : 0 ≤ X := (w.nonneg _).trans (hX (τ a))
  have single : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < a), Y (τ a) j * B j k = B a k := by
    rw [Finset.sum_eq_single_of_mem a (by simp) fun j hj h_val_lt_one => ?_, h_r_bound_le_qy, one_mul]
    rw [log_height_nonneg _ _ (lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm h_val_lt_one)), zero_mul]
  have key : B a k = M (τ a) k + -∑ j ∈ Finset.univ.filter (· < a), Y (τ a) j * B j k := by
    rw [hM, mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < a), single]
    ring
  have log_height_bound : ∀ j ∈ Finset.univ.filter (· < a), w (Y (τ a) j * B j k) ≤ 2 ^ (j : ℕ) * X ∧
      (IsNonarchimedean w → w (Y (τ a) j * B j k) ≤ X) := fun j hj => by
    have hj := ih j (Finset.mem_filter.1 hj).2
    rw [map_mul]
    exact ⟨(mul_le_of_le_one_left (w.nonneg _) (hY _ _)).trans hj.1,
      fun hw => (mul_le_of_le_one_left (w.nonneg _) (hY _ _)).trans (hj.2 hw)⟩
  rw [key]
  refine ⟨(w.add_le _ _).trans ?_, fun hw => (hw _ _).trans (max_le (hX _) ?_)⟩
  · rw [w.map_neg]
    have hs := (w.sum_le _ _).trans (Finset.sum_le_sum fun j hj => (log_height_bound j hj).1)
    rw [← Finset.sum_mul, geometric_sum_two_pow] at hs
    linarith [hX (τ a)]
  · rw [w.map_neg]
    exact nonarchimedean_abs_value_finite_sum_bound hw _ _ schwarz_form_and_metric_smoothness fun j hj => (log_height_bound j hj).2 hw

end

theorem galois_invariant_approximation_instance : irreducible_decomposition := by
  intro L ι _ n M τ h
  obtain ⟨Y, B, hM, hB, h_l1_norm_height, eval_option_bound, log_height_nonneg⟩ := evaluation_of_sl2_at_point M τ h
  have h_r_bound_le_qy : ∀ i, Y (τ i) i = 1 := fun i =>
    mul_right_cancel₀ (h i.succ) (((eval_option_bound (τ i) i).trans (diagonal_equals_lead M τ i)).trans (one_mul _).symm)
  have factorial_bound_by_exponential : ∀ m ≤ n, (m.factorial : ℝ) ≤ 2 ^ n ^ 2 := fun m hm => by
    have h1 := (Nat.factorial_le hm).trans (Nat.factorial_le_pow n)
    have h2 : n ^ n ≤ 2 ^ n ^ 2 := by
      rw [sq, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    exact_mod_cast h1.trans h2
  refine ⟨Y, B, hM, hB, h_l1_norm_height, fun l i => ?_, fun i k => ?_, fun w hw c hc => ?_⟩
  · obtain ⟨a, ha, hae⟩ := lead_as_poly_eval M (Function.update (τ : Fin n → ι) i l) i.succ
    obtain ⟨b, hb, hbe⟩ := lead_as_poly_eval M τ i.succ
    refine ⟨a, b, ha, hb, by rw [hbe]; exact h _, ?_⟩
    rw [hbe, hae, mul_comm]
    exact eval_option_bound l i
  · obtain ⟨a, ha, hae⟩ := submatrix_det_polynomial_representation M i.2 (τ ∘ Fin.castLE i.2)
      (Function.update (Fin.castLE i.2) (Fin.last i) k)
    obtain ⟨b, hb, hbe⟩ := lead_as_poly_eval M τ i.castSucc
    refine ⟨a, b, ha, hb, by rw [hbe]; exact h _, ?_⟩
    rw [hbe, hae]
    exact pivot_determinant_identity hM hB h_r_bound_le_qy log_height_nonneg i k
  · have h_chain_a_bound : ∀ l i, w (Y l i) ≤ 1 := fun l i =>
      le_of_mul_le_mul_right (by rw [one_mul, ← map_mul, eval_option_bound l i]; exact hw i l) (w.pos (h i.succ))
    have c1 : 1 ≤ c := hc.elim (fun hc => le_trans (one_le_pow₀ one_le_two) hc) And.left
    refine ⟨h_chain_a_bound, fun k X hX i => ?_, fun τ' j => ?_⟩
    · obtain ⟨h₁, h₂⟩ := triangular_factor_entry_bound hM h_r_bound_le_qy log_height_nonneg h_chain_a_bound k hX i
      have schwarz_form_and_metric_smoothness : 0 ≤ X := (w.nonneg _).trans (hX (τ i))
      rcases hc with hc | ⟨-, hw'⟩
      · refine h₁.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hc) schwarz_form_and_metric_smoothness)
        exact pow_le_pow_right₀ one_le_two (i.2.le.trans (Nat.le_self_pow two_ne_zero n))
      · exact (h₂ hw').trans (le_mul_of_one_le_left schwarz_form_and_metric_smoothness c1)
    · rw [lead_minor_factorization hM hB τ' j, lead_minor_factorization hM hB τ j, unit_diagonal_submatrix_det_one h_r_bound_le_qy log_height_nonneg, one_mul, map_mul]
      refine mul_le_mul_of_nonneg_right ?_ (w.nonneg _)
      obtain ⟨h₁, h₂⟩ := determinant_factorial_bound w (Y.submatrix (τ' ∘ Fin.castLE j.is_le) (Fin.castLE j.is_le))
        fun a b => h_chain_a_bound _ _
      rcases hc with hc | ⟨-, hw'⟩
      · exact h₁.trans ((factorial_bound_by_exponential j j.is_le).trans hc)
      · exact (h₂ hw').trans c1

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)

namespace cubic_lower_bound

variable {F : Type} [Field F]

theorem aeval_split_sum_elim {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_split_vars_hom c x P = aeval (Sum.elim c x) P := by
  rw [eval_split_vars_hom, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_subst_composition {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_subst_commute_jacobian_degree_bounds {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_R {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = eval_split_vars_hom c x (pderiv (Sum.inr l) q) := by
  rw [pderiv_subst_commute_jacobian_degree_bounds, aeval_subst_composition, aeval_split_sum_elim]

theorem cramer_rule_ring_hom {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (b : ι → R) (v : ι → S)
    (h : (f.mapMatrix M).mulVec v = f ∘ b) (l : ι) :
    f M.det * v l = f (M.updateCol l b).det := by
  have key : (f.mapMatrix M).cramer (f ∘ b) = (f.mapMatrix M).det • v := by
    rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hl := congrFun key l
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hl
  rw [RingHom.map_det, RingHom.map_det, ← hl, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_updateCol]

theorem degree_bound_ite_constant {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    main_estimates_and_descent g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  · simpa using polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (σ := τ) (g := g) (m := 0) (by simp)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : system_data σ r)

def jacobian_like_matrix : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l =>
    Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def unit_vector_injection (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

omit [Fintype σ] in
theorem eval_pair_satisfies_target {g : ℕ} (hS : 𝓛.size_parameter_class g) (a l : σ ⊕ Fin r) :
    main_estimates_and_descent (2 * g) (jacobian_like_matrix 𝓛 a l) := by
  rcases a with j | i
  · exact degree_bound_ite_constant _ _
  · exact polynomial_l1_norm_height.degree_pderiv (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem eval_sigma_component_satisfies_target (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    main_estimates_and_descent (2 * g) (unit_vector_injection 𝓛 i a) := by
  rcases a with j | i'
  · exact degree_bound_ite_constant _ _
  · simpa [unit_vector_injection] using degree_bound_ite_constant (τ := 𝓛.γ ⊕ (σ ⊕ Fin r)) (2 * g) False

variable {𝓛} {c : 𝓛.γ → F} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
  {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

theorem kernel_triviality_of_matrix (h_extra_6 : etale_point_data 𝓛 c x V A) (u : σ ⊕ Fin r → F)
    (hu : ((eval_split_vars_hom c x).mapMatrix (jacobian_like_matrix 𝓛)).mulVec u = 0) : u = 0 := by
  have hσ : ∀ j, u (.inl j) = 0 := fun j => by
    have h := congrFun hu (.inl j)
    simpa [jacobian_like_matrix, Matrix.mulVec, dotProduct, apply_ite] using h
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => eval_split_vars_hom c x (pderiv (.inr (.inr m)) (𝓛.ρ i)) with left_kernel_of_one_minus_eps
  have det_bound_divisibility : J.det ≠ 0 := by
    have h := h_extra_6.h_det_ne_zero_3
    rw [jacobian_matrix_outside_set, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [left_kernel_of_one_minus_eps, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.coe_toRingHom]
    rw [aeval_pderiv_R]
  have boolean_component_weight : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hu (.inr i)
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, jacobian_like_matrix,
      Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, Fintype.sum_sum_type, hσ, mul_zero,
      Finset.sum_const_zero, zero_add] at h
    simpa [left_kernel_of_one_minus_eps, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility boolean_component_weight
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

theorem determinant_nonzero_aeval_subst_cramer_jacobian (h_extra_6 : etale_point_data 𝓛 c x V A) : eval_split_vars_hom c x (jacobian_like_matrix 𝓛).det ≠ 0 := by
  intro h0
  rw [RingHom.map_det] at h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hu0 (kernel_triviality_of_matrix h_extra_6 u hu)

theorem matrix_mulVec_V_identity (h_extra_6 : etale_point_data 𝓛 c x V A) (i : σ) :
    ((eval_split_vars_hom c x).mapMatrix (jacobian_like_matrix 𝓛)).mulVec (V i) = eval_split_vars_hom c x ∘ unit_vector_injection 𝓛 i := by
  funext a
  rcases a with j | i'
  · simp [Matrix.mulVec, dotProduct, jacobian_like_matrix, unit_vector_injection, apply_ite, h_extra_6.dual i j]
  · simpa [Matrix.mulVec, dotProduct, jacobian_like_matrix, unit_vector_injection] using h_extra_6.tangent i i'

end cubic_lower_bound

open cubic_lower_bound in
theorem auxiliary_polynomial_vanishing_implies_unique_witness_height_bound : cubic_lower_bound := by
  intro F _ _ s r g 𝓛 c x V A hS hg h_extra_6 a l
  have hsize : card (Fin s ⊕ Fin r) * (2 * g + card (Fin s ⊕ Fin r)) ≤ (g + 1) ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 : (s + r) * (2 * g + (s + r)) ≤ g * (3 * g) :=
      Nat.mul_le_mul hg (by omega)
    have h2 : (g + 1) ^ 3 = g * (3 * g) + (g ^ 3 + 3 * g + 1) := by ring
    exact h1.trans (h2 ▸ Nat.le_add_right _ _)
  refine ⟨((jacobian_like_matrix 𝓛).updateCol l (unit_vector_injection 𝓛 a)).det, (jacobian_like_matrix 𝓛).det, ?_, ?_, ?_, ?_⟩
  · refine polynomial_l1_norm_height.height_le_mono hsize (polynomial_l1_norm_height.gheight_matrix_det _ fun i j => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact eval_sigma_component_satisfies_target 𝓛 g a i
    · exact eval_pair_satisfies_target 𝓛 hS i j
  · exact polynomial_l1_norm_height.height_le_mono hsize
      (polynomial_l1_norm_height.gheight_matrix_det _ fun i j => eval_pair_satisfies_target 𝓛 hS i j)
  · rw [← aeval_split_sum_elim]
    exact determinant_nonzero_aeval_subst_cramer_jacobian h_extra_6
  · rw [← aeval_split_sum_elim, ← aeval_split_sum_elim]
    exact cramer_rule_ring_hom _ _ _ _ (matrix_mulVec_V_identity h_extra_6 a) l

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
namespace matrix_vector_injectivity

variable {F : Type} [Field F] {s r : ℕ}

theorem mulVec_injective_matrix_vector_injectivity (x : Fin s ⊕ Fin r → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (hx : ∀ l, x l ≠ 0)
    (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) :
    Function.Injective (scaled_matrix_by_vector x V).mulVec := by
  intro a b h
  funext j
  have h' := congrFun h (.inl j)
  simp only [Matrix.mulVec, dotProduct, scaled_matrix_by_vector, hV, ite_div, one_div, zero_div, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact mul_left_cancel₀ (inv_ne_zero (hx _)) h'

theorem vecMul_div_eq_mul (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (C : Matrix (Fin s) (Fin s) F) (a : Fin s) (l : Fin s ⊕ Fin r) :
    Matrix.vecMul (fun b => C b a) V l / x l = (scaled_matrix_by_vector x V * C) l a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, scaled_matrix_by_vector, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

end matrix_vector_injectivity

open matrix_vector_injectivity in
theorem matrix_reduction_implies_extension_exists : matrix_vector_injectivity := by
  intro exists_orthogonal_nilpotent_element F _ _ k s r x V Φ S J _ hx hV h_val_bound_4 hns
  obtain ⟨C, L, hC, hmono, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hsum, finite_order_impl⟩ := exists_orthogonal_nilpotent_element F (Fin s ⊕ Fin r) s (scaled_matrix_by_vector x V) Φ S
    (mulVec_injective_matrix_vector_injectivity x V hx hV) fun w => ⟨(h_val_bound_4 w).1, (h_val_bound_4 w).2.1, (h_val_bound_4 w).2.2.1⟩
  refine ⟨scaled_matrix_by_vector x V * C, L, ⟨⟨C, hC, rfl⟩, hmono, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hsum, finite_order_impl⟩, fun a => ?_⟩
  by_contra hle
  replace hle := not_lt.mp hle
  refine hns ⟨fun b => C b a, fun h0 => hC (Matrix.det_eq_zero_of_column_eq_zero a
    fun b => congrFun h0 b), fun w => (h_val_bound_4 w).2.2.2 _ fun l => ?_, fun w l => ?_⟩
  · have h_sum_elim_eq : (fun l => Matrix.vecMul (fun b => C b a) V l / x l) =
        fun l => (scaled_matrix_by_vector x V * C) l a := funext (vecMul_div_eq_mul x V C a)
    rw [h_sum_elim_eq]
    exact (homogeneous_poly_eval_bound_galois_valuation_analytic_structure l a).1 w
  · rw [vecMul_div_eq_mul]
    exact ((homogeneous_poly_eval_bound_galois_valuation_analytic_structure l a).2 w).trans (Real.exp_le_exp.mpr hle)

end bounded_height_framework.witt_vector_valuation_filtration

end
