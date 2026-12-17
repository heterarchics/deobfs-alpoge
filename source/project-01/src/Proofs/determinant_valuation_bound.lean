import Mathlib
import Proofs.matrix_log_determinant_bound
import Proofs.poly_eval_span_filtration

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Matrix

namespace X

variable {L : Type} [Field L]

lemma det_bound_by_factorial_and_row_norms {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) :
    v M.det ≤ const_nat_is_pred v (Fintype.card ι).factorial * ∏ i, nonunit_iff_has_zero v M i :=
  det_bound_by_perm_products v M _ (Finset.prod_nonneg fun i _ => row_max_norm_nonneg v M i)
    (fun σ => Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => row_max_norm_bounds_entries v M i (σ i)))

lemma factorial_positive (v : AbsoluteValue L ℝ) (n : ℕ) : 0 < const_nat_is_pred v n.factorial :=
  lt_of_lt_of_le one_pos (abs_val_nat_ge_one v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)))

lemma factorial_upper_bound_matrix_determinant_height_bounds (v : AbsoluteValue L ℝ) (n : ℕ) :
    const_nat_is_pred v n.factorial ≤ n.factorial := by
  by_cases ratio_le_sum_cross : IsNonarchimedean ⇑v
  · rw [nonarchimedean_abs_val_nat_eq_one ratio_le_sum_cross]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  · rw [archimedean_abs_val_nat_eq_n ratio_le_sum_cross]

lemma log_factorial_lower_bound_on {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log (const_nat_is_pred v (Fintype.card ι).factorial) ≤ is_constructible_predicate v M := by
  have hP : 0 < ∏ i, nonunit_iff_has_zero v M i := Finset.prod_pos fun i _ => row_max_norm_pos_nonsingular v M hM i
  have hc := factorial_positive v (Fintype.card ι)
  have h := Real.log_le_log (v.pos hM) (det_bound_by_factorial_and_row_norms v M)
  rw [Real.log_mul hc.ne' hP.ne',
    Real.log_prod (fun i _ => (row_max_norm_pos_nonsingular v M hM i).ne')] at h
  unfold is_constructible_predicate
  linarith

lemma log_n_factorial_lower_bound_on {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log ((Fintype.card ι).factorial : ℝ) ≤ is_constructible_predicate v M :=
  le_trans (neg_le_neg (Real.log_le_log (factorial_positive v _) (factorial_upper_bound_matrix_determinant_height_bounds v _)))
    (log_factorial_lower_bound_on v M hM)

lemma nonarchimedean_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : AbsoluteValue L ℝ} (ratio_le_sum_cross : IsNonarchimedean ⇑v) (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    0 ≤ is_constructible_predicate v M := by
  have h := log_factorial_lower_bound_on v M hM
  rwa [nonarchimedean_abs_val_nat_eq_one ratio_le_sum_cross, Real.log_one, neg_zero] at h

lemma integer_module_rank_bound {E α : Type} [AddCommGroup E] [Module L E] [Module.Finite L E]
    (W : Submodule L E) (F : α → E) (hF : Submodule.span L (Set.range F) = W) (n : ℕ)
    (hn : Module.finrank L W = n) :
    ∃ c : Fin n → α, LinearIndependent L (F ∘ c) ∧ Submodule.span L (Set.range (F ∘ c)) = W := by
  obtain ⟨κ', a, _, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' L F
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = n := by
    rw [← finrank_span_eq_card hli, homogeneous_submodule_as_span, hF, hn]
  let e : Fin n ≃ κ' := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, hli.comp e e.injective, ?_⟩
  rw [← hF, ← homogeneous_submodule_as_span]
  congr 1
  exact e.surjective.range_comp (F ∘ a)

theorem log_ratio_bound_via {r r' : ℕ} (v : AbsoluteValue L ℝ) (M M' : Matrix (Fin r) (Fin r) L)
    (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ) (hM : M.det ≠ 0)
    (hM' : M'.det ≠ 0) (hT : ∀ d, T.mulVec d = 0 → d = 0)
    (bounded_lie_approx : M * S = diagonal la * (M * T)) (hm_intro_var : M' * S = diagonal la' * (M' * T))
    (ha : 0 < a) (hla : ∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i))
    (h_le_result : ∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤ is_constructible_predicate v M + is_constructible_predicate v M' + 2 * Real.log (bounding_sequence v r) := by
  classical
  have hcf := factorial_positive v r
  have h_factorial_le_bound : const_nat_is_pred v r.factorial ≤ bounding_sequence v r := by
    rw [factorial_power_identity]
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp
    · exact le_mul_of_one_le_right hcf.le (one_le_pow₀ (abs_val_nat_ge_one v hpos))
  rcases Nat.eq_zero_or_pos r' with h0 | hk
  · subst h0
    have h1 := hla ∅ (by simp)
    have h2 := h_le_result ∅ (by simp)
    rw [Finset.prod_empty] at h1 h2
    have l_ne_one := Real.log_le_log ha h1
    rw [Real.log_one] at l_ne_one
    have path_extension_with_constraints := Real.log_nonneg h2
    have hD := log_factorial_lower_bound_on v M hM
    have hD' := log_factorial_lower_bound_on v M' hM'
    have hk := Real.log_le_log hcf h_factorial_le_bound
    rw [Fintype.card_fin] at hD hD'
    linarith
  · have hcol : ∀ (N : Matrix (Fin r) (Fin r') L) (d : Fin r' → L),
        (∑ b, d b • fun l => N l b) = N.mulVec d := by
      intro N d
      funext l
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have h_indep_14 : LinearIndependent L (fun b : Fin r' => fun l : Fin r => T l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have h := hT d (by rw [← hcol]; exact hd)
        exact fun i => congrFun h i
    have h_r_le_r_prime : r' ≤ r := by simpa using h_indep_14.fintype_card_le_finrank
    have h_la_ne_zero : ∀ i, la i ≠ 0 := by
      intro i hi
      obtain ⟨J, left_kernel_of_one_minus_eps, height_sum_bound_4⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
        (n := r' - 1) (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega)
      have h_not_mem : i ∉ J := fun h => by simpa using left_kernel_of_one_minus_eps h
      have hc : (insert i J).card = r' := by
        rw [Finset.card_insert_of_notMem h_not_mem, height_sum_bound_4]
        omega
      have h := hla _ hc
      rw [Finset.prod_insert h_not_mem, hi, map_zero, zero_mul] at h
      linarith
    have lin_indep_map : LinearIndependent L (fun b : Fin r' => fun l : Fin r => S l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have hSd : S.mulVec d = 0 := by rw [← hcol]; exact hd
        have h1 : (diagonal la * (M * T)).mulVec d = 0 := by
          rw [← bounded_lie_approx, ← Matrix.mulVec_mulVec, hSd, Matrix.mulVec_zero]
        have h2 : (M * T).mulVec d = 0 := by
          funext i
          have h3 := congrFun h1 i
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply] at h3
          exact (mul_eq_zero.mp h3).resolve_left (h_la_ne_zero i)
        rw [← Matrix.mulVec_mulVec] at h2
        have h4 := hT d (Matrix.eq_zero_of_mulVec_eq_zero hM h2)
        exact fun i => congrFun h4 i
    have h := height_comparison_framework.valuation_shifted_count v M M' S T hM hM' lin_indep_map h_indep_14 la la'
      (by rw [Matrix.mul_assoc]; exact bounded_lie_approx) (by rw [Matrix.mul_assoc]; exact hm_intro_var) a a' ha
      (by rw [Fintype.card_fin]; exact hk) (by rw [Fintype.card_fin]; exact hla)
      (by rw [Fintype.card_fin]; exact h_le_result)
    rwa [Fintype.card_fin] at h

end X

open NumberField in
theorem place_wise_height_bound {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    (∀ S : Finset (FinitePlace L),
      ∑ w ∈ S, X.is_constructible_predicate w.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) ∧
    (∀ v : InfinitePlace L,
      X.is_constructible_predicate v.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) := by
  classical
  set torus_section : ℝ := Real.log ((Fintype.card ι).factorial : ℝ) with restrict_def_2
  have diophantine_approximation_height_bound_3 : 0 ≤ torus_section := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have height_bound_bilinear : ∀ i, M i ≠ 0 := fun i h =>
    hM (Matrix.det_eq_zero_of_row_eq_zero i (fun l => by simp [h]))
  let E : Set (FinitePlace L) :=
    (⋃ p ∈ ({p : ι × ι | M p.1 p.2 ≠ 0} : Set (ι × ι)),
      Function.mulSupport (fun w : FinitePlace L => w.1 (M p.1 p.2))) ∪
    Function.mulSupport (fun w : FinitePlace L => w.1 M.det)
  have hE : E.Finite := by
    refine Set.Finite.union ?_ (FinitePlace.hasFiniteMulSupport hM)
    exact Set.Finite.biUnion (Set.toFinite _) (fun p hp => FinitePlace.hasFiniteMulSupport hp)
  have scale_selection_trivial : ∀ w ∉ E, ∀ i, X.nonunit_iff_has_zero w.1 M i = 1 := by
    intro w hw i
    obtain ⟨integral_operator_analytic, h_last_bound_2⟩ : ∃ l, M i l ≠ 0 := Function.ne_iff.mp (height_bound_bilinear i)
    have : Nonempty ι := ⟨integral_operator_analytic⟩
    have house_one_le_one_house_function_and_theta_polynomials : ∀ l, M i l ≠ 0 → w.1 (M i l) = 1 := by
      intro l hl
      by_contra h
      exact hw (Or.inl (Set.mem_biUnion (x := (i, l)) hl h))
    apply le_antisymm
    · apply ciSup_le
      intro l
      by_cases hl : M i l = 0
      · simp [hl]
      · exact (house_one_le_one_house_function_and_theta_polynomials l hl).le
    · exact (house_one_le_one_house_function_and_theta_polynomials integral_operator_analytic h_last_bound_2).symm.le.trans (X.row_max_norm_bounds_entries w.1 M i integral_operator_analytic)
  have hh : ∀ T : Finset (FinitePlace L), E ⊆ ↑T → ∀ i, Height.logHeight (M i) =
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.nonunit_iff_has_zero v.1 M i) +
        ∑ w ∈ T, Real.log (X.nonunit_iff_has_zero w.1 M i) := by
    intro T hT i
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (height_bound_bilinear i)]
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply]
    have hsub : Function.mulSupport (fun w : FinitePlace L => ⨆ l, w.val (M i l)) ⊆ ↑T := by
      intro w hw
      by_contra h_w_mem_t
      exact hw (scale_selection_trivial w (fun h => h_w_mem_t (hT h)) i)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    have hpi : ∀ v : InfinitePlace L, 0 < ⨆ l, v.val (M i l) :=
      fun v => X.row_max_norm_pos_nonsingular v.1 M hM i
    have hpf : ∀ w : FinitePlace L, 0 < ⨆ l, w.val (M i l) :=
      fun w => X.row_max_norm_pos_nonsingular w.1 M hM i
    have hA : (∏ v : InfinitePlace L, (⨆ l, v.val (M i l)) ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (hpi v) _).ne'
    have hB : (∏ w ∈ T, ⨆ l, w.val (M i l)) ≠ 0 := (Finset.prod_pos fun w _ => hpf w).ne'
    rw [Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (hpi v) _).ne'),
      Real.log_prod (fun w _ => (hpf w).ne')]
    simp only [Real.log_pow]
    rfl
  have hpf : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (v.1 M.det) +
        ∑ w ∈ T, Real.log (w.1 M.det) = 0 := by
    intro T hT
    have h := NumberField.prod_abs_eq_one hM
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply] at h
    have hsub : Function.mulSupport (fun w : FinitePlace L => w.val M.det) ⊆ ↑T :=
      fun w hw => hT (Or.inr hw)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at h
    have hA : (∏ v : InfinitePlace L, v.val M.det ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (v.1.pos hM) _).ne'
    have hB : (∏ w ∈ T, w.val M.det) ≠ 0 := (Finset.prod_pos fun w _ => w.1.pos hM).ne'
    have h2 := congrArg Real.log h
    rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (v.1.pos hM) _).ne'),
      Real.log_prod (fun w _ => (w.1.pos hM).ne')] at h2
    simp only [Real.log_pow] at h2
    exact h2
  have key : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ i, Height.logHeight (M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.is_constructible_predicate v.1 M + ∑ w ∈ T, X.is_constructible_predicate w.1 M := by
    intro T hT
    have h0 := hpf T hT
    have e1 : ∑ i, ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.nonunit_iff_has_zero v.1 M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.nonunit_iff_has_zero v.1 M i) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    have e2 : ∑ i, ∑ w ∈ T, Real.log (X.nonunit_iff_has_zero w.1 M i) = ∑ w ∈ T, ∑ i, Real.log (X.nonunit_iff_has_zero w.1 M i) :=
      Finset.sum_comm
    calc ∑ i, Height.logHeight (M i)
        = ∑ i, (∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.nonunit_iff_has_zero v.1 M i) +
            ∑ w ∈ T, Real.log (X.nonunit_iff_has_zero w.1 M i)) := Finset.sum_congr rfl fun i _ => hh T hT i
      _ = ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.nonunit_iff_has_zero v.1 M i) +
            ∑ w ∈ T, ∑ i, Real.log (X.nonunit_iff_has_zero w.1 M i) := by rw [Finset.sum_add_distrib, e1, e2]
      _ = _ := by
          simp only [X.is_constructible_predicate, mul_sub, Finset.sum_sub_distrib]
          linarith
  have h_constructible : ∀ w : FinitePlace L, 0 ≤ X.is_constructible_predicate w.1 M := fun w =>
    X.nonarchimedean_nonneg (fun x y => FinitePlace.add_le w x y) M hM
  have h_place_bound_5 : ∀ v : InfinitePlace L, -torus_section ≤ X.is_constructible_predicate v.1 M := fun v =>
    X.log_n_factorial_lower_bound_on v.1 M hM
  have h_summable_norm : ∑ v : InfinitePlace L, (v.mult : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have ideal_restriction_norm_bound : -(Module.finrank ℚ L * torus_section) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * X.is_constructible_predicate v.1 M := by
    have h : ∑ v : InfinitePlace L, (v.mult : ℝ) * (-torus_section) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.is_constructible_predicate v.1 M :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_place_bound_5 v) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, h_summable_norm] at h
    linarith
  refine ⟨fun S => ?_, fun v0 => ?_⟩
  · have hT : E ⊆ ↑(S ∪ hE.toFinset) := by
      intro w hw
      simp [hw]
    have hk := key _ hT
    have hST : ∑ w ∈ S, X.is_constructible_predicate w.1 M ≤ ∑ w ∈ S ∪ hE.toFinset, X.is_constructible_predicate w.1 M :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun w _ _ => h_constructible w)
    linarith
  · have hk := key hE.toFinset (by intro w hw; simpa using hw)
    have valuation_subring_integral : 0 ≤ ∑ w ∈ hE.toFinset, X.is_constructible_predicate w.1 M := Finset.sum_nonneg fun w _ => h_constructible w
    have cons_le_sum_pairs : (v0.mult : ℝ) * (X.is_constructible_predicate v0.1 M + torus_section) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.is_constructible_predicate v.1 M + torus_section) :=
      Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * (X.is_constructible_predicate v.1 M + torus_section))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [h_place_bound_5 v])) (Finset.mem_univ v0)
    have exp_nilpotent_intertiner : ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.is_constructible_predicate v.1 M + torus_section) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.is_constructible_predicate v.1 M + Module.finrank ℚ L * torus_section := by
      rw [← h_summable_norm, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hm1 : (1 : ℝ) ≤ v0.mult := InfinitePlace.one_le_mult
    have hnn : 0 ≤ X.is_constructible_predicate v0.1 M + torus_section := by linarith [h_place_bound_5 v0]
    have h3 : X.is_constructible_predicate v0.1 M + torus_section ≤ (v0.mult : ℝ) * (X.is_constructible_predicate v0.1 M + torus_section) :=
      le_mul_of_one_le_left hnn hm1
    linarith

theorem zeta_theta_valuation_subring {L valuation_ring_structure ι : Type} [Field L] [Fintype ι] (V V' : Submodule L (valuation_ring_structure → L))
    (g : ι → valuation_ring_structure → L) (Z Z' : Finset valuation_ring_structure) (h_exp_v_ge_one : V' ≤ V)
    (hg : Submodule.span L (Set.range g) = V)
    (h_transform_inv_cancel : ∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) :
    ∃ (z z' : Fin (rank_in_subset V Z) ↪ valuation_ring_structure) (c : Fin (rank_in_subset V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
      (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧
      (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
      ∀ (v : AbsoluteValue L ℝ) (s t : valuation_ring_structure → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
        (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
        (∀ I : Finset (Fin (rank_in_subset V Z)), I.card = rank_in_subset V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
        (∀ I : Finset (Fin (rank_in_subset V Z)), I.card = rank_in_subset V' Z →
          ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
          Real.log a - Real.log a' ≤ X.is_constructible_predicate v (Matrix.of fun i l => g (c l) (z i)) +
            X.is_constructible_predicate v (Matrix.of fun i l => g (c l) (z' i)) + 2 * Real.log (X.bounding_sequence v (rank_in_subset V Z)) := by
  classical
  set h_measurable_3 : (valuation_ring_structure → L) →ₗ[L] (Z → L) := LinearMap.funLeft L L (Subtype.val : Z → valuation_ring_structure) with h_linear_indep
  have h_eval_eq_12 : ∀ (φ : valuation_ring_structure → L) (x : Z), h_measurable_3 φ x = φ x.1 := fun φ x => rfl
  have hgV : ∀ a, g a ∈ V := fun a => by rw [← hg]; exact Submodule.subset_span ⟨a, rfl⟩
  have aeval_homogeneous_scaling_independence_valuation : ∀ (d : Fin (rank_in_subset V Z) → L) (c : Fin (rank_in_subset V Z) → ι) (p : valuation_ring_structure),
      (∑ l, d l • g (c l)) p = ∑ l, g (c l) p * d l := by
    intro d c p
    simp [Finset.sum_apply, mul_comm]
  obtain ⟨c, h_lin_indep_7, term_rmjocg⟩ := X.integer_module_rank_bound (V.map h_measurable_3) (fun a => h_measurable_3 (g a)) (by
      rw [← hg, Submodule.map_span]
      congr 1
      ext y
      simp) (rank_in_subset V Z) rfl
  have hypothesis_name : ∀ φ ∈ V, ∃ d : Fin (rank_in_subset V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      φ p = ∑ l, g (c l) p * d l := by
    intro φ hφ
    have hmem : h_measurable_3 φ ∈ Submodule.span L (Set.range ((fun a => h_measurable_3 (g a)) ∘ c)) := by
      rw [term_rmjocg]
      exact Submodule.mem_map_of_mem hφ
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hmem
    refine ⟨d, ?_⟩
    have hψ : (φ - ∑ l, d l • g (c l)) ∈ V :=
      V.sub_mem hφ (V.sum_mem fun l _ => V.smul_mem _ (hgV (c l)))
    have h_z_nonneg : ∀ z ∈ Z, (φ - ∑ l, d l • g (c l)) z = 0 := by
      intro z hz
      have h1 := congrFun hd ⟨z, hz⟩
      rw [Finset.sum_apply] at h1
      simp only [Pi.smul_apply, Function.comp_apply, h_eval_eq_12, smul_eq_mul] at h1
      rw [Pi.sub_apply, aeval_homogeneous_scaling_independence_valuation, sub_eq_zero, ← h1]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have h_weighted_sum_ne_zero := (h_transform_inv_cancel _ hψ).mp h_z_nonneg
    intro p hp
    have h0 : (φ - ∑ l, d l • g (c l)) p = 0 := hp.elim (h_z_nonneg p) (h_weighted_sum_ne_zero p)
    rw [Pi.sub_apply, aeval_homogeneous_scaling_independence_valuation, sub_eq_zero] at h0
    exact h0
  have h_linear_independence : ∀ d : Fin (rank_in_subset V Z) → L, (∀ x : Z, ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    have h := (Fintype.linearIndependent_iff.mp h_lin_indep_7) d (by
      funext x
      rw [Finset.sum_apply]
      simpa [h_eval_eq_12, mul_comm] using hd x)
    funext l
    exact h l
  have h_independence_2 : ∀ d : Fin (rank_in_subset V Z) → L, (∀ x : Z', ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    apply h_linear_independence
    have hψ : (∑ l, d l • g (c l)) ∈ V := V.sum_mem fun l _ => V.smul_mem _ (hgV (c l))
    have h' := (h_transform_inv_cancel _ hψ).mpr (fun z hz => (aeval_homogeneous_scaling_independence_valuation d c z).trans (hd ⟨z, hz⟩))
    intro x
    exact (aeval_homogeneous_scaling_independence_valuation d c x.1).symm.trans (h' x.1 x.2)
  obtain ⟨off_diagonal_block, z_decomposition, det_bound_divisibility⟩ :=
    X.exists_nonsingular_eval_matrix (fun (x : Z) (l : Fin (rank_in_subset V Z)) => g (c l) x.1) h_linear_independence
  obtain ⟨h_det_2, hdet_eq, hdet'⟩ :=
    X.exists_nonsingular_eval_matrix (fun (x : Z') (l : Fin (rank_in_subset V Z)) => g (c l) x.1) h_independence_2
  let z : Fin (rank_in_subset V Z) ↪ valuation_ring_structure := ⟨fun i => (off_diagonal_block i).1, Subtype.val_injective.comp z_decomposition⟩
  let z' : Fin (rank_in_subset V Z) ↪ valuation_ring_structure := ⟨fun i => (h_det_2 i).1, Subtype.val_injective.comp hdet_eq⟩
  obtain ⟨σ, sigma_surjective, -⟩ := X.integer_module_rank_bound (V'.map h_measurable_3) (fun φ : V' => h_measurable_3 φ.1) (by
      conv_rhs => rw [← Submodule.span_eq V']
      rw [Submodule.map_span]
      congr 1
      ext y
      simp) (rank_in_subset V' Z) rfl
  refine ⟨z, z', c, fun i => (off_diagonal_block i).2, fun i => (h_det_2 i).2, det_bound_divisibility, hdet', ?_⟩
  intro v s t a a' hst ht ha hla h_le_result
  have hS : ∀ b : Fin (rank_in_subset V' Z), ∃ d : Fin (rank_in_subset V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (s * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => hypothesis_name _ (hst _ (σ b).2).1
  have hT : ∀ b : Fin (rank_in_subset V' Z), ∃ d : Fin (rank_in_subset V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (t * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => hypothesis_name _ (hst _ (σ b).2).2
  choose multi_convolution_from_vector h_sum_in_span using hS
  choose formal_derivative_coeffwise h_moller_2 using hT
  let cost_structure : Matrix (Fin (rank_in_subset V Z)) (Fin (rank_in_subset V' Z)) L := Matrix.of fun l b => multi_convolution_from_vector b l
  let bounded_degree_condition_witness_weighted_valuation : Matrix (Fin (rank_in_subset V Z)) (Fin (rank_in_subset V' Z)) L := Matrix.of fun l b => formal_derivative_coeffwise b l
  have h_p_divides : ∀ (w : Fin (rank_in_subset V Z) → valuation_ring_structure), (∀ i, w i ∈ Z ∨ w i ∈ Z') → ∀ i b,
      ((Matrix.of fun i l => g (c l) (w i)) * cost_structure) i b = s (w i) * (σ b).1 (w i) ∧
      ((Matrix.of fun i l => g (c l) (w i)) * bounded_degree_condition_witness_weighted_valuation) i b = t (w i) * (σ b).1 (w i) := by
    intro w hw i b
    constructor
    · rw [Matrix.mul_apply]
      exact (h_sum_in_span b (w i) (hw i)).symm
    · rw [Matrix.mul_apply]
      exact (h_moller_2 b (w i) (hw i)).symm
  have hdiag : ∀ (w : Fin (rank_in_subset V Z) → valuation_ring_structure), (∀ i, w i ∈ Z ∨ w i ∈ Z') → (∀ i, t (w i) ≠ 0) →
      (Matrix.of fun i l => g (c l) (w i)) * cost_structure = Matrix.diagonal (fun i => s (w i) / t (w i)) *
        ((Matrix.of fun i l => g (c l) (w i)) * bounded_degree_condition_witness_weighted_valuation) := by
    intro w hw hwt
    ext i b
    rw [Matrix.diagonal_mul, (h_p_divides w hw i b).1, (h_p_divides w hw i b).2, div_mul_eq_mul_div,
      eq_div_iff (hwt i)]
    ring
  have injective_t : ∀ d, bounded_degree_condition_witness_weighted_valuation.mulVec d = 0 → d = 0 := by
    intro d hd
    have h_sum_in_v : (∑ b, d b • (σ b).1) ∈ V' := V'.sum_mem fun b _ => V'.smul_mem _ (σ b).2
    have psi_lt_bound : ∀ i, (∑ b, d b • (σ b).1) (z i) = 0 := by
      intro i
      have h1 : ((Matrix.of fun i l => g (c l) (z i)) * bounded_degree_condition_witness_weighted_valuation).mulVec d = 0 := by
        rw [← Matrix.mulVec_mulVec, hd, Matrix.mulVec_zero]
      have h2 := congrFun h1 i
      have h3 : ((Matrix.of fun i l => g (c l) (z i)) * bounded_degree_condition_witness_weighted_valuation).mulVec d i =
          t (z i) * (∑ b, d b • (σ b).1) (z i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by
          rw [(h_p_divides z (fun i => Or.inl (off_diagonal_block i).2) i b).2]
          ring
      rw [h3, Pi.zero_apply] at h2
      exact (mul_eq_zero.mp h2).resolve_left (ht i).1
    obtain ⟨e, he⟩ := hypothesis_name _ (h_exp_v_ge_one h_sum_in_v)
    have he0 : e = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      exact (he (off_diagonal_block i).1 (Or.inl (off_diagonal_block i).2)).symm.trans (psi_lt_bound i)
    have h_sum_eq_zero : h_measurable_3 (∑ b, d b • (σ b).1) = 0 := by
      funext x
      rw [h_eval_eq_12, he x.1 (Or.inl x.2), he0]
      simp
    have h := (Fintype.linearIndependent_iff.mp sigma_surjective) d (by
      refine Eq.trans ?_ h_sum_eq_zero
      rw [map_sum]
      simp only [map_smul, Function.comp_apply])
    funext b
    exact h b
  exact X.log_ratio_bound_via v (Matrix.of fun i l => g (c l) (z i)) (Matrix.of fun i l => g (c l) (z' i)) cost_structure bounded_degree_condition_witness_weighted_valuation
    _ _ a a' det_bound_divisibility hdet' injective_t (hdiag z (fun i => Or.inl (off_diagonal_block i).2) (fun i => (ht i).1))
    (hdiag z' (fun i => Or.inr (h_det_2 i).2) (fun i => (ht i).2)) ha hla h_le_result

end height_comparison_framework
