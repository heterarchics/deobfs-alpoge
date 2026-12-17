module
public import Proofs.schmidt_subspace_height
public import Proofs.poly_eval_height_bound
public import Proofs.normalized_height_finite_places
public import Proofs.sup_height_coordinate_bound
public import Proofs.number_field_embedding_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Height

variable {K : Type} [Field K] [NumberField K]

private theorem height_equals_mul_height {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    height_product_height_and_lattice_definitions x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

private theorem normalized_height_equals_log_height_over_degree {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    degree_weight_finsupp x = logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [degree_weight_finsupp, height_equals_mul_height hx, logHeight_eq_log_mulHeight]

private theorem singleton_vector_normalized_height (a : K) :
    height_with_unity_prepended ![a] = logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have kernel_nonzero : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  change degree_weight_finsupp ![1, a] = _
  rw [normalized_height_equals_log_height_over_degree kernel_nonzero, logHeight₁_eq_logHeight, logHeight_swap]

private theorem sum_pos_log_finite_places_le_log_height (x : K) :
    ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

private theorem zero_vector {n : ℕ} : degree_weight_finsupp (0 : Fin n → K) = 0 := by
  have hI : ∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (0 : Fin n → K) = 0 := fun w => by
    unfold infinite_place_sup_norm_height_and_lattice_definitions
    simp [Real.iSup_const_zero]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h0 : height_product_height_and_lattice_definitions (0 : Fin n → K) = 0 := by
    unfold height_product_height_and_lattice_definitions
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hI w]; exact zero_pow InfinitePlace.mult_ne_zero),
      zero_mul]
  rw [degree_weight_finsupp, h0, Real.log_zero, zero_div]

private theorem le_logHeight_div_finrank {n : ℕ} (x : Fin n → K) :
    degree_weight_finsupp x ≤ logHeight x / (Module.finrank ℚ K : ℝ) := by
  by_cases hx : x = 0
  · rw [hx, zero_vector]
    exact div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  · exact (normalized_height_equals_log_height_over_degree hx).le

private theorem logHeight_pi_mulSingle_le_logHeight1 {m : ℕ} (l : Fin m) (a : K) :
    logHeight (Pi.mulSingle l a : Fin m → K) ≤ logHeight₁ a := by
  have h : (Pi.mulSingle l a : Fin m → K) = ![a, 1] ∘ fun j => if j = l then 0 else 1 := by
    funext j
    by_cases hj : j = l
    · subst hj
      simp
    · simp [Pi.mulSingle_apply, hj]
  rw [h, logHeight₁_eq_logHeight]
  exact logHeight_comp_le _ _

private theorem logHeight_finset_prod_le_sum {m : ℕ} (s : Finset (Fin m)) (f : Fin m → Fin m → K) :
    logHeight (∏ l ∈ s, f l) ≤ ∑ l ∈ s, logHeight (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (logHeight_mul_le _ _).trans (by linarith)

private theorem nonneg_height_and_lattice_definitions_6 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) : 0 ≤ combined_height e α P := by
  unfold combined_height
  have h1 := nonneg_quantity (K := K) α
  have h2 : 0 ≤ ∑ i, height_with_unity_prepended (fun j : Fin (e + 1) => (P i).coeff j) :=
    Finset.sum_nonneg fun i _ => nonneg_quantity _
  linarith

private theorem le_height_and_lattice_definitions_2 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    height_with_unity_prepended α ≤ height_bound_expression_height_and_lattice_definitions e α P k := by
  unfold height_bound_expression_height_and_lattice_definitions combined_height
  have h1 : 0 ≤ ∑ i, height_with_unity_prepended (fun j : Fin (e + 1) => (P i).coeff j) :=
    Finset.sum_nonneg fun i _ => nonneg_quantity _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h2 : 0 ≤ (e : ℝ) * Real.log ((k : ℝ) + 1) := mul_nonneg he (Real.log_nonneg (by linarith))
  have h3 : 0 ≤ Real.log ((e : ℝ) + 1) := Real.log_nonneg (by linarith)
  linarith

private theorem nonneg_height_and_lattice_definitions_5 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    0 ≤ height_bound_expression_height_and_lattice_definitions e α P k :=
  (nonneg_quantity α).trans (le_height_and_lattice_definitions_2 α P k)

private theorem upper_bound_height_and_lattice_definitions_2 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    height_bound_expression_height_and_lattice_definitions e α P k ≤
      (1 + e) * (1 + combined_height e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1) := by
  have h0 := nonneg_height_and_lattice_definitions_6 (e := e) α P
  have hdisc := log_discriminant_nonneg_height_bound_system (K := K)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have he : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity)
    linarith
  have hm : 0 ≤ (e : ℝ) * (combined_height e α P + Real.log |(discr K : ℝ)|) := mul_nonneg he0 (by linarith)
  unfold height_bound_expression_height_and_lattice_definitions
  nlinarith

private theorem eval_le {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hP : ∀ i, (P i).natDegree ≤ e) (k : ℕ) (i : Fin n) :
    height_with_unity_prepended ![(P i).eval (k : K)] ≤ height_bound_expression_height_and_lattice_definitions e α P k := by
  have h := polynomial_evaluation_height_bound_holds K e (P i) (hP i) (k : ℤ)
  simp only [Int.cast_natCast] at h
  rw [Nat.abs_cast] at h
  have hc : height_with_unity_prepended (fun j : Fin (e + 1) => (P i).coeff j) ≤ combined_height e α P := by
    unfold combined_height
    have h1 := nonneg_quantity (K := K) α
    have h2 : height_with_unity_prepended (fun j : Fin (e + 1) => (P i).coeff j) ≤
        ∑ i', height_with_unity_prepended (fun j : Fin (e + 1) => (P i').coeff j) :=
      Finset.single_le_sum (f := fun i' => height_with_unity_prepended (fun j : Fin (e + 1) => (P i').coeff j))
        (fun i' _ => nonneg_quantity _) (Finset.mem_univ i)
    linarith
  unfold height_bound_expression_height_and_lattice_definitions
  linarith

private theorem lower_bound_via_L_function {supported_by_K_only : ℕ → ℕ} (hL : multiplicative_order_height_bound supported_by_K_only) {n : ℕ} (hn : 2 ≤ n)
    {α : Fin n → K} (hα : multiplicative_independence_height_and_lattice_definitions α) :
    1 ≤ (supported_by_K_only (Module.finrank ℚ K) : ℝ) * degree_weight_finsupp α := by
  have kernel_nonzero : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h1 := hL K _ rfl (α ⟨0, by omega⟩ / α ⟨1, by omega⟩) (div_ne_zero (hα.1 _) (hα.1 _))
    (hα.2 _ _ kernel_nonzero)
  have h2 := (height_function_properties_main K).2.2.2.1 n α ⟨0, by omega⟩ ⟨1, by omega⟩ (hα.1 _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

private theorem of_bound_2 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hP : ∀ i, (P i).natDegree ≤ e) (hα0 : α ≠ 0) (k m : ℕ) (ι : Fin m → Fin n) :
    degree_weight_finsupp (weighted_polynomial_evaluation α P ι k) ≤ k * degree_weight_finsupp α + m * height_bound_expression_height_and_lattice_definitions e α P k := by
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hy : weighted_polynomial_evaluation α P ι k = (fun l => (P (ι l)).eval (k : K)) * (α ∘ ι) ^ k := by
    funext l
    simp [weighted_polynomial_evaluation]
  have h1 : logHeight (weighted_polynomial_evaluation α P ι k) ≤
      logHeight (fun l => (P (ι l)).eval (k : K)) + k * logHeight α := by
    rw [hy]
    refine (logHeight_mul_le _ _).trans ?_
    rw [logHeight_pow]
    have := logHeight_comp_le ι α
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have h3 : ∀ l, logHeight₁ ((P (ι l)).eval (k : K)) ≤
      (Module.finrank ℚ K : ℝ) * height_bound_expression_height_and_lattice_definitions e α P k := fun l => by
    have h := eval_le α P hP k (ι l)
    rw [singleton_vector_normalized_height, div_le_iff₀ hD] at h
    linarith
  have h2 : logHeight (fun l => (P (ι l)).eval (k : K)) ≤
      m * ((Module.finrank ℚ K : ℝ) * height_bound_expression_height_and_lattice_definitions e α P k) := by
    calc logHeight (fun l => (P (ι l)).eval (k : K))
        = logHeight (∏ l, Pi.mulSingle l ((P (ι l)).eval (k : K))) := by
          rw [Finset.univ_prod_mulSingle]
      _ ≤ ∑ l, logHeight (Pi.mulSingle l ((P (ι l)).eval (k : K)) : Fin m → K) :=
          logHeight_finset_prod_le_sum _ _
      _ ≤ ∑ l, logHeight₁ ((P (ι l)).eval (k : K)) :=
          Finset.sum_le_sum fun l _ => logHeight_pi_mulSingle_le_logHeight1 l _
      _ ≤ ∑ _l : Fin m, (Module.finrank ℚ K : ℝ) * height_bound_expression_height_and_lattice_definitions e α P k :=
          Finset.sum_le_sum fun l _ => h3 l
      _ = m * ((Module.finrank ℚ K : ℝ) * height_bound_expression_height_and_lattice_definitions e α P k) := by simp
  have h5 := le_logHeight_div_finrank (weighted_polynomial_evaluation α P ι k)
  have reduction_coordinate_height_dichotomy : logHeight (weighted_polynomial_evaluation α P ι k) / (Module.finrank ℚ K : ℝ) ≤
      k * (logHeight α / (Module.finrank ℚ K : ℝ)) + m * height_bound_expression_height_and_lattice_definitions e α P k := by
    rw [div_le_iff₀ hD]
    have e1 : ((k : ℝ) * (logHeight α / (Module.finrank ℚ K : ℝ)) + m * height_bound_expression_height_and_lattice_definitions e α P k) *
        (Module.finrank ℚ K : ℝ) =
        k * logHeight α + m * ((Module.finrank ℚ K : ℝ) * height_bound_expression_height_and_lattice_definitions e α P k) := by
      rw [add_mul, mul_assoc (k : ℝ), div_mul_cancel₀ _ hD.ne']
      ring
    rw [e1]
    linarith
  rw [normalized_height_equals_log_height_over_degree hα0]
  linarith

private theorem k_le_L_times_height_sum {supported_by_K_only : ℕ → ℕ} (hL : multiplicative_order_height_bound supported_by_K_only) {n e : ℕ} {α : Fin n → K}
    {P : Fin n → Polynomial K} (hα : multiplicative_independence_height_and_lattice_definitions α) (hP : ∀ i, (P i).natDegree ≤ e)
    {k m : ℕ} {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (hz : ∀ l, (P (ι l)).eval (k : K) ≠ 0) (hm : 2 ≤ m) :
    (k : ℝ) ≤ supported_by_K_only (Module.finrank ℚ K) * (degree_weight_finsupp (weighted_polynomial_evaluation α P ι k) + 2 * height_bound_expression_height_and_lattice_definitions e α P k) := by
  have hH := height_function_properties_main K
  obtain ⟨l₀, l₁, hl⟩ : ∃ l₀ l₁ : Fin m, l₀ ≠ l₁ := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have kernel_nonzero : ι l₀ ≠ ι l₁ := fun h => hl (hι h)
  have ha₀ := hα.1 (ι l₀)
  have ha₁ := hα.1 (ι l₁)
  have hz₀ := hz l₀
  have hz₁ := hz l₁
  have hγ := hL K _ rfl (α (ι l₀) / α (ι l₁)) (div_ne_zero ha₀ ha₁) (hα.2 _ _ kernel_nonzero)
  have house_pow_le_pow_house : height_with_unity_prepended ![(α (ι l₀) / α (ι l₁)) ^ k] = k * height_with_unity_prepended ![α (ι l₀) / α (ι l₁)] := by
    rw [singleton_vector_normalized_height, singleton_vector_normalized_height, logHeight₁_pow, mul_div_assoc]
  have hy₁ : weighted_polynomial_evaluation α P ι k l₁ ≠ 0 := mul_ne_zero hz₁ (pow_ne_zero _ ha₁)
  have heq : (α (ι l₀) / α (ι l₁)) ^ k = (weighted_polynomial_evaluation α P ι k l₀ / weighted_polynomial_evaluation α P ι k l₁) *
      ((P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K)) := by
    simp only [weighted_polynomial_evaluation]
    rw [div_pow]
    field_simp
  have log_height_division_bound : height_with_unity_prepended ![(P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K)] ≤
      height_with_unity_prepended ![(P (ι l₁)).eval (k : K)] + height_with_unity_prepended ![(P (ι l₀)).eval (k : K)] := by
    have hinv : height_with_unity_prepended ![((P (ι l₀)).eval (k : K))⁻¹] = height_with_unity_prepended ![(P (ι l₀)).eval (k : K)] := by
      rw [singleton_vector_normalized_height, singleton_vector_normalized_height, logHeight₁_inv]
    rw [div_eq_mul_inv, ← hinv]
    exact hH.1 _ _
  have v_le_bound_expr : (k : ℝ) * height_with_unity_prepended ![α (ι l₀) / α (ι l₁)] ≤
      degree_weight_finsupp (weighted_polynomial_evaluation α P ι k) + 2 * height_bound_expression_height_and_lattice_definitions e α P k := by
    rw [← house_pow_le_pow_house, heq]
    have h1 := hH.1 (weighted_polynomial_evaluation α P ι k l₀ / weighted_polynomial_evaluation α P ι k l₁)
      ((P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K))
    have h2 := hH.2.2.2.1 m (weighted_polynomial_evaluation α P ι k) l₀ l₁ hy₁
    have h3 := eval_le α P hP k (ι l₀)
    have h4 := eval_le α P hP k (ι l₁)
    linarith
  have hc : (0 : ℝ) ≤ supported_by_K_only (Module.finrank ℚ K) := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc (k : ℝ) = k * 1 := (mul_one _).symm
    _ ≤ k * ((supported_by_K_only (Module.finrank ℚ K) : ℝ) * height_with_unity_prepended ![α (ι l₀) / α (ι l₁)]) :=
        mul_le_mul_of_nonneg_left hγ hk
    _ = (supported_by_K_only (Module.finrank ℚ K) : ℝ) * (k * height_with_unity_prepended ![α (ι l₀) / α (ι l₁)]) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left v_le_bound_expr hc

private theorem finite_place_separation_bound {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hα : ∀ i, α i ≠ 0) (hP : ∀ i, (P i).natDegree ≤ e) {k m : ℕ} (ι : Fin m → Fin n)
    (hz : ∀ l, (P (ι l)).eval (k : K) ≠ 0) :
    ∃ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (weighted_polynomial_evaluation α P ι k l) ≠ v (weighted_polynomial_evaluation α P ι k l')) → v ∈ T) ∧
        Real.log (product_abs_norms_finite_places T) ≤ 4 * (Module.finrank ℚ K : ℝ) * m * height_bound_expression_height_and_lattice_definitions e α P k := by
  classical
  have hH := height_function_properties_main K
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let g : Fin m ⊕ Fin m → K := Sum.elim (fun l => α (ι l)) fun l => (P (ι l)).eval (k : K)
  have hg : ∀ q, g q ≠ 0 := by
    rintro (l | l)
    · exact hα (ι l)
    · exact hz l
  have hfin : {v : FinitePlace K | ∃ q, v (g q) ≠ 1}.Finite := by
    have hU : {v : FinitePlace K | ∃ q, v (g q) ≠ 1} =
        ⋃ q, Function.mulSupport fun v : FinitePlace K => v (g q) := by
      ext v
      simp [Function.mem_mulSupport]
    rw [hU]
    exact Set.finite_iUnion fun q => FinitePlace.hasFiniteMulSupport (hg q)
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rintro v ⟨l, l', hll⟩
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ l, v (weighted_polynomial_evaluation α P ι k l) = 1 := fun l => by
      have h_alpha_eq := hcon (Sum.inl l)
      have h_eval_vanishes := hcon (Sum.inr l)
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h_alpha_eq h_eval_vanishes
      simp only [weighted_polynomial_evaluation, map_mul, map_pow, h_alpha_eq, h_eval_vanishes, one_pow, mul_one]
    exact hll (by rw [h1 l, h1 l'])
  · let f : Fin m ⊕ Fin m → FinitePlace K → ℝ := fun q v =>
      if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0
    have l_pos : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      fun v => Real.log_natCast_nonneg _
    have rational_in_zmultiples_implies_zero : ∀ q v, 0 ≤ f q v := fun q v => by
      by_cases h : v (g q) ≠ 1
      · simp only [f, if_pos h]
        exact l_pos v
      · simp only [f, if_neg h]
        exact le_rfl
    have hsupp : ∀ q, Function.support (f q) ⊆ (hfin.toFinset : Set (FinitePlace K)) :=
      fun q v boolean_component_weight => by
        rw [Function.mem_support] at boolean_component_weight
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra hcon
        apply boolean_component_weight
        have h1 : v (g q) = 1 := by
          by_contra h
          exact hcon ⟨q, h⟩
        simp [f, h1]
    have hq : ∀ q, (∑ᶠ v, f q v) ≤ 2 * (Module.finrank ℚ K : ℝ) * height_bound_expression_height_and_lattice_definitions e α P k := fun q => by
      have h5 := hH.2.2.2.2 (g q) (hg q)
      rw [div_le_iff₀ hD] at h5
      have hgq : height_with_unity_prepended ![g q] ≤ height_bound_expression_height_and_lattice_definitions e α P k := by
        rcases q with l | l
        · exact (coordinate_height_le_total_height K n α (ι l)).trans (le_height_and_lattice_definitions_2 α P k)
        · exact eval_le α P hP k (ι l)
      have reduction_coordinate_height_dichotomy : ∑ᶠ v, f q v ≤ 2 * height_with_unity_prepended ![g q] * (Module.finrank ℚ K : ℝ) := h5
      nlinarith
    have h_log_abs_norm : Real.log (product_abs_norms_finite_places hfin.toFinset) =
        ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      unfold product_abs_norms_finite_places
      rw [Real.log_prod]
      intro v _
      exact Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
    rw [h_log_abs_norm]
    calc ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
        ≤ ∑ v ∈ hfin.toFinset, ∑ q, f q v := Finset.sum_le_sum fun v boolean_component_weight => by
          rw [Set.Finite.mem_toFinset] at boolean_component_weight
          obtain ⟨q, integral_valued_implies_bounded_denominator⟩ := boolean_component_weight
          calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) = f q v := by
                simp only [f, if_pos integral_valued_implies_bounded_denominator]
            _ ≤ ∑ q', f q' v :=
                Finset.single_le_sum (f := fun q' => f q' v) (fun q' _ => rational_in_zmultiples_implies_zero q' v) (Finset.mem_univ q)
      _ = ∑ q, ∑ v ∈ hfin.toFinset, f q v := Finset.sum_comm
      _ = ∑ q, ∑ᶠ v, f q v :=
          Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (hsupp q)).symm
      _ ≤ ∑ _q : Fin m ⊕ Fin m, 2 * (Module.finrank ℚ K : ℝ) * height_bound_expression_height_and_lattice_definitions e α P k :=
          Finset.sum_le_sum fun q _ => hq q
      _ = 4 * (Module.finrank ℚ K : ℝ) * m * height_bound_expression_height_and_lattice_definitions e α P k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring

private theorem finite_place_value_lower_bound (v : FinitePlace K) {a : K} (ha : a ≠ 0) :
    Real.exp (-((Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![a])) ≤ v a := by
  classical
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hinv : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hfin : (Function.mulSupport fun v' : FinitePlace K => v' a⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport hinv
  have hsupp : Function.support (fun v' : FinitePlace K => Real.posLog (v' a⁻¹)) ⊆
      ((insert v hfin.toFinset : Finset (FinitePlace K)) : Set (FinitePlace K)) := by
    intro v' hv'
    rw [Function.mem_support] at hv'
    rw [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
      Function.mem_mulSupport]
    right
    intro h1
    exact hv' (by rw [h1, Real.posLog_one])
  have hs : Real.posLog (v a⁻¹) ≤ ∑ᶠ v' : FinitePlace K, Real.posLog (v' a⁻¹) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    exact Finset.single_le_sum (f := fun v' : FinitePlace K => Real.posLog (v' a⁻¹))
      (fun _ _ => Real.posLog_nonneg) (Finset.mem_insert_self v _)
  have hh : ∑ᶠ v' : FinitePlace K, Real.posLog (v' a⁻¹) ≤ logHeight₁ a := by
    rw [← logHeight₁_inv a]
    exact sum_pos_log_finite_places_le_log_height a⁻¹
  have he : logHeight₁ a = (Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![a] := by
    rw [singleton_vector_normalized_height]
    field_simp
  have h1 : Real.log (v a⁻¹) = -Real.log (v a) := by rw [map_inv₀, Real.log_inv]
  have h2 : Real.log (v a⁻¹) ≤ Real.posLog (v a⁻¹) := by
    rw [Real.posLog_apply]
    exact le_max_right _ _
  have nonvanishing_log_representation : -((Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![a]) ≤ Real.log (v a) := by linarith
  calc Real.exp (-((Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![a])) ≤ Real.exp (Real.log (v a)) :=
        Real.exp_le_exp.mpr nonvanishing_log_representation
    _ = v a := Real.exp_log hva

theorem auxiliary_height_estimate_main : auxiliary_height_estimate := by
  intro supported_by_K_only hL K _ _ n e d hd hn α P hα hP k m ι hι hz
  subst hd
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hα0 : α ≠ 0 := fun h => hα.1 ⟨0, by omega⟩ (by rw [h]; rfl)
  refine ⟨lower_bound_via_L_function hL hn hα, of_bound_2 α P hP hα0 k m ι,
    fun hm => k_le_L_times_height_sum hL hα hP hι hz hm, finite_place_separation_bound α P hα.1 hP ι hz,
    fun w l => ?_, fun v l => ?_, nonneg_height_and_lattice_definitions_5 α P k, upper_bound_height_and_lattice_definitions_2 α P k⟩
  · have h := number_field_embedding_lower_bound_instance K w.embedding _ (hz l)
    rw [InfinitePlace.norm_embedding_eq] at h
    refine le_trans (Real.exp_le_exp.mpr ?_) h
    exact neg_le_neg (mul_le_mul_of_nonneg_left (eval_le α P hP k (ι l)) hD.le)
  · refine le_trans (Real.exp_le_exp.mpr ?_) (finite_place_value_lower_bound v (hz l))
    exact neg_le_neg (mul_le_mul_of_nonneg_left (eval_le α P hP k (ι l)) hD.le)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
