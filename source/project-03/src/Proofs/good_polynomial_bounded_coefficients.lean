module
public import Proofs.doubled_poly_filtration

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

namespace hensel_witt_truncation

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι)

def witt_vector_ideal_def (γ : ℝ) : Set (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) :=
  {F | ∃ B : V.dependent → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
    (∀ i, B i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 γ) ∧ F = ∑ i, B i * (V.kernel_eval_hom p i).coeff 1}

omit [Fintype ι] in
theorem zero_in_bounded_set (γ : ℝ) : 0 ∈ witt_vector_ideal_def p V γ :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

omit [Fintype ι] in
theorem bounded_set_closed_addition {γ : ℝ} {F G : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (hF : F ∈ witt_vector_ideal_def p V γ) (hG : G ∈ witt_vector_ideal_def p V γ) :
    F + G ∈ witt_vector_ideal_def p V γ := by
  obtain ⟨B, hB, rfl⟩ := hF
  obtain ⟨B', hB', rfl⟩ := hG
  exact ⟨B + B', fun i => Submodule.add_mem _ (hB i) (hB' i),
    by simp [add_mul, Finset.sum_add_distrib]⟩

omit [Fintype ι] in
theorem bounded_set_monotone_bound {γ γ' : ℝ} (h : γ ≤ γ') {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (hF : F ∈ witt_vector_ideal_def p V γ) : F ∈ witt_vector_ideal_def p V γ' := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨B, fun i => ball_radius_monotone (hB i) h, rfl⟩

omit [Fintype ι] in
theorem bounded_set_mul_bound_additive {γ γ' : ℝ} {G F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (hG : G ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ') (hF : F ∈ witt_vector_ideal_def p V γ) :
    G * F ∈ witt_vector_ideal_def p V (γ' + γ) := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨fun i => G * B i, fun i => norm_set_mul hG (hB i), by simp [Finset.mul_sum, mul_assoc]⟩

def frame_condition_D (s N : ℕ) (Q : MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) : Prop :=
  ∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ s ∧ (Q.coeff m).totalDegree ≤ N

omit [Fintype ι] in
theorem frame_condition_D.mono {s s' N N' : ℕ}
    {Q : MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))}
    (h : frame_condition_D p V s N Q) (hs : s ≤ s') (hN : N ≤ N') : frame_condition_D p V s' N' Q :=
  fun m hm => ⟨(h m hm).1, (h m hm).2.1.trans hs, (h m hm).2.2.trans hN⟩

omit [Fintype ι] in
theorem frame_condition_D.add {s N : ℕ} {Q Q' : MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))}
    (h : frame_condition_D p V s N Q) (h' : frame_condition_D p V s N Q') : frame_condition_D p V s N (Q + Q') := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  · by_cases hm' : m ∈ Q'.support
    · exact ⟨(h m hm).1, (h m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm).2.2 (h' m hm').2.2)⟩
    · rw [notMem_support_iff.1 hm', add_zero]
      exact h m hm
  · by_cases hm' : m ∈ Q.support
    · exact ⟨(h' m hm).1, (h' m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm').2.2 (h' m hm).2.2)⟩
    · rw [notMem_support_iff.1 hm', zero_add]
      exact h' m hm

omit [Fintype ι] in
theorem frame_condition_D.mul {s s' N N' : ℕ}
    {Q Q' : MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))}
    (h : frame_condition_D p V s N Q) (h' : frame_condition_D p V s' N' Q') :
    frame_condition_D p V (s + s') (N + N') (Q * Q') := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul Q Q' hm)
  refine ⟨fun j hj => by simp [(h a ha).1 j hj, (h' b hb).1 j hj], ?_, ?_⟩
  · rw [map_add]
    exact Nat.add_le_add (h a ha).2.1 (h' b hb).2.1
  · rw [coeff_mul]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
    by_cases hx1 : x.1 ∈ Q.support
    · by_cases hx2 : x.2 ∈ Q'.support
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (h _ hx1).2.2 (h' _ hx2).2.2)
      · rw [notMem_support_iff.1 hx2, mul_zero, totalDegree_zero]
        exact Nat.zero_le _
    · rw [notMem_support_iff.1 hx1, zero_mul, totalDegree_zero]
      exact Nat.zero_le _

omit [Fintype ι] in
theorem good_poly_const (g : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    frame_condition_D p V 0 g.totalDegree (C g) := by
  intro m hm
  obtain rfl : m = 0 := by
    by_contra kernel_nonzero
    exact mem_support_iff.1 hm (by simp [coeff_C, Ne.symm kernel_nonzero])
  exact ⟨fun _ _ => rfl, by simp, by simp [coeff_C]⟩

omit [Fintype ι] in
theorem good_poly_indep_var {l : ι} (hl : l ∉ V.dependent) :
    frame_condition_D p V 1 0 (X l : MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := by
  intro m hm
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  refine ⟨fun j hj => ?_, by simp, ?_⟩
  · have hlj : l ≠ j := fun h => hl (h ▸ hj)
    simp [hlj]
  · simp

omit [Fintype ι] in
theorem good_poly_eval_bound {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))}
    (h : frame_condition_D p V s N Q) :
    eval2_to_doubled_mv_polynomial _ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((N : ℝ) / p + s) := by
  rw [frobenius_expand_monomial]
  refine Submodule.sum_mem _ fun m hm => ?_
  refine ball_radius_monotone (norm_set_mul (frobenius_in_filtration p _ _) (witt_monomial_in_filtration p _ m)) ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((Q.coeff m).totalDegree : ℝ) ≤ N := by exact_mod_cast (h m hm).2.2
  have h2 : ((m.degree : ℕ) : ℝ) ≤ s := by exact_mod_cast (h m hm).2.1
  have h3 : ((Q.coeff m).totalDegree : ℝ) / p ≤ N / p := div_le_div_of_nonneg_right h1 hp0.le
  linarith

def approximable_hensel_witt_truncation (s N : ℕ) (κ : ℝ) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) : Prop :=
  ∃ Q, frame_condition_D p V s N Q ∧ V.dependent_discriminant_mod_p p ^ s * F - eval2_to_doubled_mv_polynomial _ Q ∈ witt_vector_ideal_def p V κ

omit [Fintype ι] in
theorem approximable_hensel_witt_truncation.weight_dominate {s N N' : ℕ} {κ κ' : ℝ} {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (h : approximable_hensel_witt_truncation p V s N κ F) (hN : N ≤ N') (hκ : κ ≤ κ') : approximable_hensel_witt_truncation p V s N' κ' F := by
  obtain ⟨Q, hQ, hF⟩ := h
  exact ⟨Q, frame_condition_D.mono p V hQ le_rfl hN, bounded_set_monotone_bound p V hκ hF⟩

omit [Fintype ι] in
theorem approximable_one : approximable_hensel_witt_truncation p V 0 0 0 1 := by
  refine ⟨C 1, frame_condition_D.mono p V (good_poly_const p V 1) le_rfl (by simp), ?_⟩
  simpa [eval2_to_doubled_mv_polynomial] using zero_in_bounded_set p V 0

omit [Fintype ι] [DecidableEq ι] in
theorem eval_const_eq_map (K : Type) [CommRing K] (g : MvPolynomial ι K) :
    eval2_to_doubled_mv_polynomial K (C g) = aeval_to_doubled_mv_polynomial K g := by
  simp [eval2_to_doubled_mv_polynomial]

omit [Fintype ι] [DecidableEq ι] in
theorem indep_var_in_ball (l : ι) :
    (X (embed_index_gaussian_theta_transformations l) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 / p) := by
  have h := frobenius_in_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l)
  simpa [aeval_to_doubled_mv_polynomial] using h

omit [Fintype ι] [DecidableEq ι] in
theorem dep_var_in_ball (l : ι) :
    (X (second_variable_pair l) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
  have h := witt_monomial_in_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Finsupp.single l 1)
  simpa [monomial_to_doubled_polynomial, Finsupp.prod_single_index] using h

omit [Fintype ι] in
theorem vandermonde_in_ball :
    V.dependent_discriminant_mod_p p ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 V.Δ.totalDegree := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [delta_frobenius_pth_power]
  refine ball_radius_monotone (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (frobenius_in_filtration p _ _) p) ?_
  have : (((map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) V.Δ).totalDegree : ℕ) : ℝ) ≤
      V.Δ.totalDegree := by exact_mod_cast total_degree_le_map_total_degree _ _
  rw [mul_div_assoc', div_le_iff₀ hp0]
  nlinarith

omit [Fintype ι] in
theorem approximable_hensel_witt_truncation.approximable_mul_indep_var {s N : ℕ} {κ : ℝ} {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (h : approximable_hensel_witt_truncation p V s N κ F) (l : ι) :
    approximable_hensel_witt_truncation p V s (N + 1) (κ + 1 / p) (X (embed_index_gaussian_theta_transformations l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (X l) * Q,
    frame_condition_D.mono p V (frame_condition_D.mul p V (good_poly_const p V (X l)) hQ) (by omega) (by simp; omega),
    ?_⟩
  have e : V.dependent_discriminant_mod_p p ^ s * (X (embed_index_gaussian_theta_transformations l) * F) - eval2_to_doubled_mv_polynomial _ (C (X l) * Q) =
      X (embed_index_gaussian_theta_transformations l) * (V.dependent_discriminant_mod_p p ^ s * F - eval2_to_doubled_mv_polynomial _ Q) := by
    rw [map_mul, eval_const_eq_map]
    simp only [aeval_to_doubled_mv_polynomial, aeval_X]
    ring
  rw [e, add_comm κ]
  exact bounded_set_mul_bound_additive p V (indep_var_in_ball p l) hF

omit [Fintype ι] in
theorem approximable_hensel_witt_truncation.approximable_mul_dep_var {s N M : ℕ} {κ infinite_place_coefficient_data R : ℝ}
    {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)} (h : approximable_hensel_witt_truncation p V s N κ F) (hκ : 0 ≤ κ)
    (h_second_component_7 : 0 ≤ infinite_place_coefficient_data) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (hL : frame_condition_D p V 1 M L)
    (hI : V.dependent_discriminant_mod_p p * X (second_variable_pair l) - eval2_to_doubled_mv_polynomial _ L ∈ witt_vector_ideal_def p V infinite_place_coefficient_data)
    (hR : (N : ℝ) / p + s ≤ R) :
    approximable_hensel_witt_truncation p V (s + 1) (M + N) (κ + (infinite_place_coefficient_data + V.Δ.totalDegree + 1 + R))
      (X (second_variable_pair l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨L * Q, frame_condition_D.mono p V (frame_condition_D.mul p V hL hQ) (by omega) le_rfl, ?_⟩
  have e : V.dependent_discriminant_mod_p p ^ (s + 1) * (X (second_variable_pair l) * F) - eval2_to_doubled_mv_polynomial _ (L * Q) =
      (V.dependent_discriminant_mod_p p * X (second_variable_pair l)) * (V.dependent_discriminant_mod_p p ^ s * F - eval2_to_doubled_mv_polynomial _ Q) +
        eval2_to_doubled_mv_polynomial _ Q * (V.dependent_discriminant_mod_p p * X (second_variable_pair l) - eval2_to_doubled_mv_polynomial _ L) := by
    rw [map_mul]
    ring
  rw [e]
  have h_ne_zero_right : (0 : ℝ) ≤ V.Δ.totalDegree := by positivity
  have r_nonneg : (0 : ℝ) ≤ R := le_trans (by positivity) hR
  refine bounded_set_closed_addition p V (bounded_set_monotone_bound p V ?_
    (bounded_set_mul_bound_additive p V (norm_set_mul (vandermonde_in_ball p V) (dep_var_in_ball p l)) hF))
    (bounded_set_monotone_bound p V ?_ (bounded_set_mul_bound_additive p V (good_poly_eval_bound p V hQ) hI))
  · linarith
  · linarith

omit [Fintype ι] in
theorem approximable_hensel_witt_truncation.height_shift_x {s N : ℕ} {κ : ℝ} {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (h : approximable_hensel_witt_truncation p V s N κ F) :
    approximable_hensel_witt_truncation p V (s + 1) (p * V.Δ.totalDegree + N) (V.Δ.totalDegree + κ) F := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) V.Δ ^ p) * Q,
    frame_condition_D.mono p V (frame_condition_D.mul p V (good_poly_const p V _) hQ) (by omega) ?_, ?_⟩
  · refine Nat.add_le_add_right ((totalDegree_pow _ _).trans ?_) _
    exact Nat.mul_le_mul_left _ (total_degree_le_map_total_degree _ _)
  · have e : V.dependent_discriminant_mod_p p ^ (s + 1) * F -
        eval2_to_doubled_mv_polynomial _ (C (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) V.Δ ^ p) * Q) =
        V.dependent_discriminant_mod_p p * (V.dependent_discriminant_mod_p p ^ s * F - eval2_to_doubled_mv_polynomial _ Q) := by
      rw [map_mul, eval_const_eq_map, map_pow, ← delta_frobenius_pth_power]
      ring
    rw [e]
    exact bounded_set_mul_bound_additive p V (vandermonde_in_ball p V) hF

omit [Fintype ι] in
theorem frame_condition_D.int_neg_primrec {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))}
    (h : frame_condition_D p V s N Q) : frame_condition_D p V s N (-Q) := by
  intro m hm
  rw [support_neg] at hm
  rw [coeff_neg, totalDegree_neg]
  exact h m hm

omit [Fintype ι] in
theorem frame_condition_D.finsum_x {s N : ℕ} {α : Type} (t : Finset α)
    (f : α → MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (h : ∀ a ∈ t, frame_condition_D p V s N (f a)) : frame_condition_D p V s N (∑ a ∈ t, f a) :=
  Finset.sum_induction f (frame_condition_D p V s N) (fun _ _ => frame_condition_D.add p V)
    (fun m hm => by simp at hm) h

omit [Fintype ι] in
theorem approximable_hensel_witt_truncation.monomial_mul_preserves {s N : ℕ} {κ : ℝ} {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (h : approximable_hensel_witt_truncation p V s N κ F) (l : ι) (e : ℕ) :
    approximable_hensel_witt_truncation p V s (N + e) (κ + e / p) (X (embed_index_gaussian_theta_transformations l) ^ e * F) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have h1 := approximable_hensel_witt_truncation.approximable_mul_indep_var p V ih l
    rw [pow_succ', mul_assoc]
    refine approximable_hensel_witt_truncation.weight_dominate p V h1 (by omega) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem approximable_hensel_witt_truncation.iterated_monomial_mul {s N M : ℕ} {κ infinite_place_coefficient_data R : ℝ}
    {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)} (h : approximable_hensel_witt_truncation p V s N κ F) (hκ : 0 ≤ κ)
    (h_second_component_7 : 0 ≤ infinite_place_coefficient_data) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (hL : frame_condition_D p V 1 M L)
    (hI : V.dependent_discriminant_mod_p p * X (second_variable_pair l) - eval2_to_doubled_mv_polynomial _ L ∈ witt_vector_ideal_def p V infinite_place_coefficient_data) (e : ℕ)
    (hR : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R) :
    approximable_hensel_witt_truncation p V (s + e) (N + e * M) (κ + e * (infinite_place_coefficient_data + V.Δ.totalDegree + 1 + R))
      (X (second_variable_pair l) ^ e * F) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have r_nonneg : 0 ≤ R := le_trans (by positivity) hR
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have hR' : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R := by
      refine le_trans ?_ hR
      have : ((N + e * M : ℕ) : ℝ) ≤ ((N + (e + 1) * M : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : N + e * M ≤ N + (e + 1) * M)
      have := div_le_div_of_nonneg_right this hp0.le
      push_cast at this ⊢
      linarith
    have hκ' : 0 ≤ κ + e * (infinite_place_coefficient_data + V.Δ.totalDegree + 1 + R) := by positivity
    have h1 := approximable_hensel_witt_truncation.approximable_mul_dep_var (R := R) p V (ih hR') hκ' h_second_component_7 l L hL hI
      (by push_cast at hR' ⊢; linarith)
    rw [pow_succ', mul_assoc, show s + (e + 1) = s + e + 1 by omega]
    refine approximable_hensel_witt_truncation.weight_dominate p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem approximable_hensel_witt_truncation.iterate_hensel_witt_truncation {s N : ℕ} {κ : ℝ} {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (h : approximable_hensel_witt_truncation p V s N κ F) (t : ℕ) :
    approximable_hensel_witt_truncation p V (s + t) (N + t * (p * V.Δ.totalDegree)) (κ + t * V.Δ.totalDegree) F := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := approximable_hensel_witt_truncation.height_shift_x p V ih
    rw [show s + (t + 1) = s + t + 1 by omega]
    refine approximable_hensel_witt_truncation.weight_dominate p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem zero_satisfies_hensel_witt_truncation (s N : ℕ) (κ : ℝ) : approximable_hensel_witt_truncation p V s N κ 0 := by
  refine ⟨0, fun m hm => by simp at hm, ?_⟩
  simpa using zero_in_bounded_set p V κ

omit [Fintype ι] in
theorem approximable_hensel_witt_truncation.add {s N : ℕ} {κ : ℝ} {F G : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (hF : approximable_hensel_witt_truncation p V s N κ F) (hG : approximable_hensel_witt_truncation p V s N κ G) : approximable_hensel_witt_truncation p V s N κ (F + G) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  obtain ⟨Q', hQ', h2⟩ := hG
  refine ⟨Q + Q', frame_condition_D.add p V hQ hQ', ?_⟩
  have e : V.dependent_discriminant_mod_p p ^ s * (F + G) - eval2_to_doubled_mv_polynomial _ (Q + Q') =
      (V.dependent_discriminant_mod_p p ^ s * F - eval2_to_doubled_mv_polynomial _ Q) + (V.dependent_discriminant_mod_p p ^ s * G - eval2_to_doubled_mv_polynomial _ Q') := by
    rw [map_add]
    ring
  rw [e]
  exact bounded_set_closed_addition p V h1 h2

omit [Fintype ι] in
theorem approximable_hensel_witt_truncation.degree_bound_smul {s N : ℕ} {κ : ℝ} {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (hF : approximable_hensel_witt_truncation p V s N κ F) (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : approximable_hensel_witt_truncation p V s N κ (C c * F) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  refine ⟨C (C c) * Q, frame_condition_D.mono p V (frame_condition_D.mul p V (good_poly_const p V (C c)) hQ)
    (by omega) (by simp), ?_⟩
  have e : V.dependent_discriminant_mod_p p ^ s * (C c * F) - eval2_to_doubled_mv_polynomial _ (C (C c) * Q) =
      C c * (V.dependent_discriminant_mod_p p ^ s * F - eval2_to_doubled_mv_polynomial _ Q) := by
    rw [map_mul, eval_const_eq_map]
    simp only [aeval_to_doubled_mv_polynomial, aeval_C, algebraMap_eq]
    ring
  rw [e]
  have hc : (C c : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 0 := by
    have h2 := frobenius_in_filtration (ι := ι) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C c)
    simpa [aeval_to_doubled_mv_polynomial] using h2
  simpa using bounded_set_mul_bound_additive p V hc h1

def second_component_weight (a : grid_index_type (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => 2) => v.1.2) a

def complement_component_weight (a : grid_index_type (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => 2) => 1 - v.1.2) a

omit [Fintype ι] [DecidableEq ι] in
theorem valuation_decomposition_hensel_witt_truncation (a : grid_index_type (fun _ : ι => 2)) :
    field_extension_degree p 1 a = (complement_component_weight a : ℝ) / p + second_component_weight a := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction with
  | zero => simp [field_extension_degree, complement_component_weight, second_component_weight]
  | single_add v e a _ _ ih =>
    have h1 : field_extension_degree p 1 (Finsupp.single v e + a) = field_extension_degree p 1 (Finsupp.single v e) + field_extension_degree p 1 a :=
      map_add _ _ _
    have e1 : second_component_weight (Finsupp.single v e + a) = e * v.1.2 + second_component_weight a := by
      rw [second_component_weight, second_component_weight, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : complement_component_weight (Finsupp.single v e + a) = e * (1 - v.1.2) + complement_component_weight a := by
      rw [complement_component_weight, complement_component_weight, map_add, Finsupp.weight_single, smul_eq_mul]
    have eval_rename_sum_inr_eq_aeval_map : field_extension_degree p 1 (Finsupp.single v e) = e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ 2) := by
      rw [field_extension_degree, Finsupp.weight_single, nsmul_eq_mul]
      simp [monomial_weight]
    rw [h1, ih, e1, e2, eval_rename_sum_inr_eq_aeval_map]
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    · push_cast
      field_simp
      ring

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_power_identity_hensel_witt_truncation (g : MvPolynomial ι ℤ) :
    map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) g) =
      aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) g ^ p) := by
  induction g using MvPolynomial.induction_on with
  | C n =>
    have hn : ((n : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) ^ p = n := by
      rw [← frobenius_def, map_intCast]
    simp [aeval_to_doubled_mv_polynomial, hn]
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, add_pow_char, map_add]
  | mul_X f l hf =>
    rw [map_mul, map_mul, hf, mul_pow, map_mul]
    congr 1
    simp [map_stab, teichm_ller_lift, aeval_to_doubled_mv_polynomial, embed_index_gaussian_theta_transformations]

end hensel_witt_truncation

end bounded_height_framework.gaussian_theta_transformations
