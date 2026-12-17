import Proofs.matrix_det_nullspace

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.W.submodule_span_and_algebraicity
open MvPolynomial Matrix Pointwise
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

abbrev neighborhood_structure := Submodule algebraic_closure_Q_in_C ℂ
def V {κ : Type} (t : κ → ℂ) : neighborhood_structure := Submodule.span algebraic_closure_Q_in_C (insert 1 (Set.range t))
def closure_transfer_across_spans (z : ℂ) : neighborhood_structure := Submodule.span algebraic_closure_Q_in_C {z}
theorem principal_span_mul (z w : ℂ) : closure_transfer_across_spans (z * w) = closure_transfer_across_spans z * closure_transfer_across_spans w := by
  rw [closure_transfer_across_spans, closure_transfer_across_spans, closure_transfer_across_spans, Submodule.span_mul_span, Set.singleton_mul_singleton]
theorem span_le_of_mem {z : ℂ} {U : neighborhood_structure} : closure_transfer_across_spans z ≤ U ↔ z ∈ U := by
  exact Submodule.span_singleton_le_iff_mem _ _
theorem principal_span_pow (z : ℂ) (n : ℕ) : closure_transfer_across_spans (z ^ n) = closure_transfer_across_spans z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]; rfl
  | succ n ih => rw [pow_succ, pow_succ, principal_span_mul, ih]
theorem nat_poly_bound_growth_bound_predicates {U : neighborhood_structure} (h : 1 ∈ U) {a b : ℕ} (hab : a ≤ b) : U ^ a ≤ U ^ b := by
  exact pow_le_pow_right' (Submodule.one_le.2 h) hab
theorem one_mem_V {κ : Type} (t : κ → ℂ) : 1 ∈ V t := by
  exact Submodule.subset_span (Set.mem_insert _ _)
theorem mem_V_of_t {κ : Type} (t : κ → ℂ) (i : κ) : t i ∈ V t := by
  exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
theorem mem_filtration_prod {ι : Type} (U : neighborhood_structure) (s : Finset ι) (f : ι → ℂ) (d : ι → ℕ) (h : ∀ i ∈ s, f i ∈ U ^ d i) :
    ∏ i ∈ s, f i ∈ U ^ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Submodule.one_le.1 (le_refl (1 : neighborhood_structure))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add]
    exact Submodule.mul_mem_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eval_in_V_pow {κ : Type} (t : κ → ℂ) (D : ℕ) (p : MvPolynomial κ ℂ) (h : p.totalDegree ≤ D) (hc : ∀ μ, p.coeff μ ∈ algebraic_closure_Q_in_C) :
    eval t p ∈ V t ^ D := by
  rw [eval_eq]
  refine Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ (⟨_, hc μ⟩ : algebraic_closure_Q_in_C) ?_
  exact nat_poly_bound_growth_bound_predicates (one_mem_V t) ((le_totalDegree hμ).trans h)
    (mem_filtration_prod _ _ _ μ fun i _ => Submodule.pow_mem_pow _ (mem_V_of_t t i) _)
theorem of_eq_projection {κ : Type} (t : κ → ℂ) (D : ℕ) (c : ℂ) (h : c ∈ V t ^ D) :
    ∃ p : MvPolynomial κ algebraic_closure_Q_in_C, p.totalDegree ≤ D ∧ aeval t p = c := by
  let T : ℕ → neighborhood_structure := fun D => (restrictTotalDegree κ algebraic_closure_Q_in_C D).map (aeval t : MvPolynomial κ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] ℂ).toLinearMap
  have h1 : V t ≤ T 1 := Submodule.span_le.2 (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (aeval t)⟩
    · exact ⟨X i, (mem_restrictTotalDegree _ _ _).2 (by simp), aeval_X t i⟩)
  have h2 : ∀ D, V t ^ D ≤ T D := fun D => by
    induction D with
    | zero => rw [pow_zero, Submodule.one_le]; exact ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (aeval t)⟩
    | succ D ih =>
      rw [pow_succ, Submodule.mul_le]
      intro m hm n hn
      obtain ⟨p, hp, rfl⟩ := ih hm
      obtain ⟨q, hq, rfl⟩ := h1 hn
      exact ⟨p * q, (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul p q).trans (add_le_add
        ((mem_restrictTotalDegree _ _ _).1 hp) ((mem_restrictTotalDegree _ _ _).1 hq))), map_mul (aeval t) p q⟩
  obtain ⟨p, hp, e⟩ := h2 D h
  exact ⟨p, (mem_restrictTotalDegree _ _ _).1 hp, e⟩

def is_algebraic_over_submodule (W : neighborhood_structure) (Q : ℕ) (f : ℂ) : Prop := ∃ G : Polynomial ℂ, G ≠ 0 ∧ G.natDegree ≤ Q ∧ (∀ m, G.coeff m ∈ W) ∧ G.eval f = 0
theorem theta3_eq_iff_orbit {κ : Type} (t : κ → ℂ) (Q : ℕ) (f : ℂ) : triangular_group_structure Q t f ↔ is_algebraic_over_submodule (V t ^ Q) Q f := by
  constructor
  · rintro ⟨R, h0, h1, h2, h3⟩
    exact ⟨R.map (eval t), h0, Polynomial.natDegree_map_le.trans h1,
      fun m => by rw [Polynomial.coeff_map]; exact eval_in_V_pow t Q _ (h2 m).1 (h2 m).2, by rw [Polynomial.eval_map, h3]⟩
  · rintro ⟨G, h0, h1, h2, h3⟩
    choose p hp he using fun m => of_eq_projection t Q _ (h2 m)
    let R : Polynomial (MvPolynomial κ ℂ) := ∑ m ∈ Finset.range (Q + 1), Polynomial.monomial m (map algebraic_closure_Q_in_C.subtype (p m))
    have hc : ∀ m, R.coeff m = if m ∈ Finset.range (Q + 1) then map algebraic_closure_Q_in_C.subtype (p m) else 0 := fun m => by
      simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    have hR : R.map (eval t) = G := Polynomial.ext fun m => by
      rw [Polynomial.coeff_map, hc]
      split_ifs with h
      · rw [eval_map]; exact he m
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega)]
    refine ⟨R, hR ▸ h0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm => by rw [hc, if_neg (by simp; omega)],
      fun m => ?_, by rw [← Polynomial.eval_map, hR, h3]⟩
    rw [hc]
    split_ifs
    · exact ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hp m), fun μ => by rw [coeff_map]; exact (_ : algebraic_closure_Q_in_C).2⟩
    · exact ⟨by simp, fun μ => by simp⟩

theorem approximate_function {W : neighborhood_structure} {Q : ℕ} {f : ℂ} (h : is_algebraic_over_submodule W Q f) : ∃ (l : ℂ) (s : Finset ℂ), l ≠ 0 ∧ l ∈ W ∧ s.card ≤ Q ∧ 1 ∈ s ∧
    closure_transfer_across_spans (l * f) * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) ≤ W * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) := by
  classical
  obtain ⟨G, h0, h1, h2, h3⟩ := h
  have hn : 0 < G.natDegree := Polynomial.natDegree_pos_of_eval₂_root h0 (RingHom.id ℂ) h3 fun _ h => h
  have hm : ∀ j < G.natDegree, f ^ j ∈ Submodule.span algebraic_closure_Q_in_C (((Finset.range G.natDegree).image (f ^ ·) : Finset ℂ) : Set ℂ) :=
    fun j hj => Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
  refine ⟨G.leadingCoeff, (Finset.range G.natDegree).image (f ^ ·), Polynomial.leadingCoeff_ne_zero.2 h0, h2 _,
    Finset.card_image_le.trans (by simpa using h1), Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, pow_zero f⟩, ?_⟩
  rw [closure_transfer_across_spans, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, rfl, u, hu, rfl⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  have hj' := Finset.mem_range.1 hj
  show G.leadingCoeff * f * f ^ j ∈ _
  rw [mul_assoc, ← pow_succ']
  by_cases h : j + 1 < G.natDegree
  · exact Submodule.mul_mem_mul (h2 _) (hm _ h)
  · rw [show j + 1 = G.natDegree by omega]
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at h3
    rw [Polynomial.leadingCoeff, eq_neg_of_add_eq_zero_right h3]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm' => Submodule.mul_mem_mul (h2 _) (hm _ (Finset.mem_range.1 hm')))

theorem cone_module_from_family {W : neighborhood_structure} {Q : ℕ} {ι : Type} (x : ι → ℂ) (h : ∀ i, is_algebraic_over_submodule W Q (x i)) (T : Finset ι) :
    ∃ (l : ℂ) (s : Finset ℂ), l ≠ 0 ∧ l ∈ W ^ T.card ∧ s.card ≤ Q ^ T.card ∧ 1 ∈ s ∧ ∀ i ∈ T,
    closure_transfer_across_spans (l * x i) * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) ≤ W ^ T.card * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, {1}, one_ne_zero, by simpa using Submodule.one_le.1 (le_refl (1 : neighborhood_structure)), by simp, by simp, by simp⟩
  | insert i T hi ih =>
    obtain ⟨l, s, a0, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := ih
    obtain ⟨l', s', index_three, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := approximate_function (h i)
    rw [Finset.card_insert_of_notMem hi, pow_succ, pow_succ]
    refine ⟨l * l', s * s', mul_ne_zero a0 index_three, Submodule.mul_mem_mul a1 bound_iterated, Finset.card_mul_le.trans (Nat.mul_le_mul a2 k_leq_R_bound),
      by simpa using Finset.mul_mem_mul a3 card_le_two_pow_T, fun j hj => ?_⟩
    rw [Finset.coe_mul, ← Submodule.span_mul_span, mul_mul_mul_comm (W ^ _)]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [mul_assoc l, principal_span_mul, mul_mul_mul_comm]
      exact mul_le_mul' (mul_le_mul' (span_le_of_mem.2 a1) le_rfl) block_matrix_assembly
    · rw [mul_right_comm l, principal_span_mul, mul_mul_mul_comm]
      exact mul_le_mul' (a_le_t_minus_invR_times_J_with_Q j hj) (mul_le_mul' (span_le_of_mem.2 bound_iterated) le_rfl)

theorem ultrafilter_prod {A W U : neighborhood_structure} (h : A * U ≤ W * U) (n : ℕ) : A ^ n * U ≤ W ^ n * U := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc A ^ (n + 1) * U = A * (A ^ n * U) := by ring
      _ ≤ A * (W ^ n * U) := mul_le_mul' le_rfl ih
      _ = W ^ n * (A * U) := by ring
      _ ≤ W ^ n * (W * U) := mul_le_mul' le_rfl h
      _ = _ := by ring

theorem c_vertex_element (W : neighborhood_structure) (s : Finset ℂ) (z : ℂ) (h : z ∈ W * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ)) :
    ∃ c : ℂ → ℂ, (∀ u, c u ∈ W) ∧ z = ∑ u ∈ s, c u * u := by
  refine Submodule.mul_induction_on (C := fun z => ∃ c : ℂ → ℂ, (∀ u, c u ∈ W) ∧ z = ∑ u ∈ s, c u * u) h ?_ ?_
  · intro m hm n hn
    obtain ⟨g, -, rfl⟩ := Submodule.mem_span_finset.1 hn
    exact ⟨fun u => g u • m, fun u => W.smul_mem _ hm, by simp [Finset.mul_sum]⟩
  · rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', fun u => W.add_mem (hc u) (hc' u), by simp [add_mul, Finset.sum_add_distrib]⟩

theorem fin {W : neighborhood_structure} (h1 : 1 ∈ W) (l f : ℂ) (s : Finset ℂ) (p_adic_prime_nonzero : l ≠ 0) (s1 : 1 ∈ s)
    (ha : closure_transfer_across_spans l * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) ≤ W * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ))
    (hb : closure_transfer_across_spans (l * f) * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) ≤ W * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ)) :
    is_algebraic_over_submodule (W ^ (s.card * s.card)) s.card f := by
  classical
  have hm : ∀ m : Fin (s.card + 1), l ^ s.card * f ^ (m : ℕ) ∈ W ^ s.card * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) := fun m => by
    refine ultrafilter_prod (A := closure_transfer_across_spans l ⊔ closure_transfer_across_spans (l * f)) (by rw [Submodule.sup_mul]; exact sup_le ha hb) _ ?_
    rw [← mul_one (l ^ _ * _)]
    refine Submodule.mul_mem_mul ?_ (Submodule.subset_span s1)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 m.2)
    generalize (m : ℕ) = j at hd
    rw [hd, pow_add, pow_add, mul_right_comm, ← mul_pow]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (span_le_of_mem.1 le_sup_right) _) (Submodule.pow_mem_pow _ (span_le_of_mem.1 le_sup_left) _)
  choose c hc he using fun m => c_vertex_element _ _ _ (hm m)
  let a : s → Fin (s.card + 1) → ℂ := fun u m => c m u
  obtain ⟨r, I, hr, hk⟩ := matrix_determinant_and_nullspace.det_divides_d_power_n a
  have hr' : r ≤ s.card := hr.trans ((finrank_range_le_card a).trans (by simp))
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (Matrix.of a).mulVecLin) (by simp))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 x0
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := matrix_determinant_and_nullspace.one_point_case_split_teichmuller_lift_aggregation (hk x fun u => congrFun hx u) hj
  have vec_mul_matrix_col_expansion : ∀ m, v m ∈ W ^ (s.card * s.card) := fun m => by
    rcases v2 m with e | ⟨J, q, e⟩ <;> rw [e]
    · exact zero_mem _
    · have : matrix_determinant_and_nullspace.basis_product a I J ∈ W ^ (s.card * s.card) := by
        rw [matrix_determinant_and_nullspace.basis_product, det_apply]
        refine Submodule.sum_mem _ fun σ _ => ?_
        rw [Units.smul_def]
        refine zsmul_mem (nat_poly_bound_growth_bound_predicates h1 ?_ (mem_filtration_prod W _ _ (fun _ => s.card) fun i _ => hc _ _)) _
        simpa using Nat.mul_le_mul_right _ hr'
      rcases neg_one_pow_eq_or ℂ q with h | h <;> simpa [h] using this
  have co : ∀ m : Fin (s.card + 1), (Polynomial.ofFn (s.card + 1) v).coeff m = v m := fun m =>
    Polynomial.ofFn_coeff_eq_val_of_lt v m.2
  refine ⟨Polynomial.ofFn (s.card + 1) v, fun h => v0 (by rw [← co, h]; rfl),
    Nat.lt_succ_iff.1 (Polynomial.ofFn_natDegree_lt (by omega) v), fun m => ?_, ?_⟩
  · by_cases h : m < s.card + 1
    · exact (co ⟨m, h⟩).symm ▸ vec_mul_matrix_col_expansion _
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge v (not_lt.1 h)]; exact zero_mem _
  · rw [Polynomial.eval_eq_sum_range' (Polynomial.ofFn_natDegree_lt (by omega) v), Finset.sum_range]
    refine mul_left_cancel₀ (pow_ne_zero s.card p_adic_prime_nonzero) ?_
    simp only [co, Finset.mul_sum, mul_left_comm (l ^ _), he, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := congrArg (· * u) (v1 ⟨u, hu⟩)
    simp only [dotProduct, Finset.sum_mul, zero_mul, a] at this
    exact Eq.trans (Finset.sum_congr rfl fun m _ => by ring) this

theorem algebraic_degree_composition_submodule_span_and_algebraicity : algebraic_degree_composition_patching_and_fixed_points := by
  classical
  refine fun e => ⟨3 * e + 4, fun κ t x Q f hx hf => ?_⟩
  obtain ⟨l, s, a0, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := cone_module_from_family x (fun i => (theta3_eq_iff_orbit t Q _).1 (hx i)) Finset.univ
  obtain ⟨l', s', index_three, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := approximate_function ((theta3_eq_iff_orbit x Q f).1 hf)
  rw [Finset.card_univ, Fintype.card_fin] at a1 a2 a_le_t_minus_invR_times_J_with_Q
  have h1 : closure_transfer_across_spans l * V x * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) ≤ (V t ^ Q) ^ e * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, closure_transfer_across_spans, V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine span_le_of_mem.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (span_le_of_mem.2 (by simpa using a1)) le_rfl
    · exact a_le_t_minus_invR_times_J_with_Q i (Finset.mem_univ _)
  have h2 : ∀ z, closure_transfer_across_spans z * Submodule.span algebraic_closure_Q_in_C (s' : Set ℂ) ≤ V x ^ Q * Submodule.span algebraic_closure_Q_in_C (s' : Set ℂ) →
      closure_transfer_across_spans (l ^ Q * z) * Submodule.span algebraic_closure_Q_in_C ((s * s' : Finset ℂ) : Set ℂ) ≤
        ((V t ^ Q) ^ e) ^ Q * Submodule.span algebraic_closure_Q_in_C ((s * s' : Finset ℂ) : Set ℂ) := fun z hz => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span, principal_span_mul, principal_span_pow, mul_mul_mul_comm, ← mul_assoc (_ ^ Q)]
    refine (mul_le_mul' le_rfl hz).trans ?_
    rw [← mul_assoc, mul_right_comm (closure_transfer_across_spans l ^ Q), ← mul_pow]
    exact mul_le_mul' (ultrafilter_prod h1 Q) le_rfl
  have one_le_I_one : (1 : ℂ) ∈ ((V t ^ Q) ^ e) ^ Q := by
    rw [← pow_mul, ← pow_mul]; simpa using Submodule.pow_mem_pow _ (one_mem_V t) (Q * (e * Q))
  obtain ⟨G, g_at_base, g1, g2, eta2_over_eta3_cubed⟩ := fin one_le_I_one (l ^ Q * l') f (s * s') (mul_ne_zero (pow_ne_zero _ a0) index_three)
    (by simpa using Finset.mul_mem_mul a3 card_le_two_pow_T) (h2 _ (mul_le_mul' (span_le_of_mem.2 bound_iterated) le_rfl)) (by rw [mul_assoc]; exact h2 _ block_matrix_assembly)
  have n1 : (s * s').card ≤ (Q + 2) ^ (e + 1) := Finset.card_mul_le.trans (by
    rw [pow_succ]; exact Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_left (by omega) _)) (by omega))
  have shift_two : e ≤ (Q + 2) ^ e := (Nat.lt_pow_self (by omega)).le
  refine (theta3_eq_iff_orbit t _ f).2 ⟨G, g_at_base, g1.trans (n1.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun m => ?_, eta2_over_eta3_cubed⟩
  have analytic_zeta_polynomial_dependence_result := g2 m
  rw [← pow_mul, ← pow_mul, ← pow_mul] at analytic_zeta_polynomial_dependence_result
  refine nat_poly_bound_growth_bound_predicates (one_mem_V t) ?_ analytic_zeta_polynomial_dependence_result
  calc _ ≤ (Q + 2) * ((Q + 2) ^ e * ((Q + 2) * ((Q + 2) ^ (e + 1) * (Q + 2) ^ (e + 1)))) := by gcongr <;> omega
    _ = _ := by ring

end almost_complex_lattice_automorphic.W.submodule_span_and_algebraicity
