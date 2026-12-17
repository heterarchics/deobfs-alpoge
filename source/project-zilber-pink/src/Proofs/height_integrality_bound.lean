import Proofs.algebraic_independence_heights_2
import Proofs.height_function_axioms

set_option autoImplicit false
noncomputable section
namespace good_triples_height.K
open MvPolynomial Finset matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le)
open elliptic_torsion_conjecture (weighted_sum_sieve_parameters_and_approximation)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht)

theorem polynomial_vanishing_with_nonzero_coefficient {α β : Type} [Fintype α] [Fintype β] {R : ℕ} (hR : growth_param_conditions R) (hα : Fintype.card α ≤ R)
    (hβ : Fintype.card β ≤ R) {a : α → ℂ} {b : β → ℂ} {j : β} (h : ∀ (L : Type) [Field L] [Algebra ℂ L] (y : β → L),
      section_retraction_structure R (Sum.elim a b) (Sum.elim (fun i => algebraMap ℂ L (a i)) y) → y j = algebraMap ℂ L (b j)) :
    ∃ f : MvPolynomial (Option α) ℤ, integer_matrix_properties f (E 2 R) (2 ^ E 2 R) ∧ aeval (fun o => o.elim (b j) a) f = 0 ∧
      ∃ k, aeval a ((optionEquivLeft ℤ α f).coeff k) ≠ 0 := by
  by_contra! c
  have height_zero_real : 65536 ≤ R := hR
  obtain ⟨L, _, _, x, y, h1, h2⟩ := existence_bound_constant hR (a := fun o : Option α => o.elim (b j) a) (by simp; omega) hβ b
    (q' := RingHom.ker (aeval fun o : Option α => o.elim Polynomial.X fun i => Polynomial.C (a i)))
    ⟨RingHom.ker_isPrime _, fun P u => by
      have := comp_aeval_apply (fun o : Option α => o.elim Polynomial.X fun i => Polynomial.C (a i))
        (Polynomial.aeval (b j)) P
      rw [RingHom.mem_ker.1 u, map_zero] at this
      exact (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> simp)).trans this.symm, fun f u v => by
      refine (aeval_map_algebraMap ℂ _ f).trans ?_
      rw [option_eval_split, Polynomial.eval₂_eq_sum_range]
      exact sum_eq_zero fun k _ => mul_eq_zero_of_left ((comp_aeval_apply a (Polynomial.C : ℂ →+* _).toIntAlgHom _).symm.trans
        (by rw [c f u v k, map_zero])) _⟩
  have x1 : ∀ o v, x o = algebraMap ℂ L v ↔ o.elim Polynomial.X (fun i => Polynomial.C (a i)) = Polynomial.C v :=
    fun o v => by
      have := h2 (X o - C v)
      rwa [RingHom.mem_ker, map_sub, map_sub, aeval_X, aeval_X, aeval_C, aeval_C, sub_eq_zero, sub_eq_zero] at this
  have c0_prime_bound := h1.2 (X (.inl none) - X (.inr j)) (((integer_matrix_properties.X _).sub_2 (integer_matrix_properties.X _)).mono (by omega) (by
    rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))) (by simp)
  rw [map_sub, aeval_X, aeval_X, sub_eq_zero] at c0_prime_bound
  refine Polynomial.X_ne_C _ ((x1 none _).1 (c0_prime_bound.trans (h L y ?_)))
  convert h1.comp le_rfl (Sum.map some id) using 1
  · exact _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  · exact _root_.funext (Sum.rec (fun i => ((x1 (some i) _).2 rfl).symm) fun _ => rfl)

open IntermediateField in
theorem totalDegree_adjugate_le_four {k : Type} [Field k] [Algebra k ℂ] {D : ℕ} (s : Finset ℂ) (h : ∀ x ∈ s, IsIntegral k x ∧
    (minpoly k x).natDegree ≤ D) : Module.finrank k (adjoin k (s : Set ℂ)) ≤ D ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [coe_empty, adjoin_empty, IntermediateField.finrank_bot, card_empty, pow_zero]
  | insert x s hx ih =>
    rw [coe_insert, Set.insert_eq, adjoin_union, card_insert_of_notMem hx, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h x (mem_insert_self _ _)).1).trans_le
      (h x (mem_insert_self _ _)).2) (ih fun y v => h y (mem_insert_of_mem v)))

theorem ht_eq_sum {k : vector_field_and_frame_conditions} [NumberField k] {ι : Type} [Fintype ι] (y : ι → k) : ht y = ∑ i, weighted_sum_sieve_parameters_and_approximation (y i) := by
  simp only [ht, elliptic_torsion_conjecture.G.log_height_degree_scaling_proof k, ← mul_sum]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

theorem root_bound_via_coefficients {k : vector_field_and_frame_conditions} [NumberField k] {α : Type} [Fintype α] {Y T : ℕ} (y : α → k) {u : ℂ}
    {f : MvPolynomial (Option α) ℤ} (hα : Fintype.card α ≤ Y) (h1 : integer_matrix_properties f Y (2 ^ Y))
    (h2 : aeval (fun o : Option α => o.elim u fun i => (y i : ℂ)) f = 0)
    (h3 : ∃ n, aeval (fun i => (y i : ℂ)) ((optionEquivLeft ℤ α f).coeff n) ≠ 0)
    (hT : ((Y + 1) ^ 2 + 1) ^ Y * 2 ^ (Y + 1) ^ 2 ≤ T) :
    (IsIntegral k u ∧ (minpoly k u).natDegree ≤ Y) ∧ weighted_sum_sieve_parameters_and_approximation u ≤ T * (T * (ht y + 1) + 1) := by
  obtain ⟨m1, double_poly_map⟩ := coeff_existence_over_K h1 hα
  rw [option_eval_split] at h2
  have w_of_EE_identity : Y + 1 ≤ (Y + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  generalize optionEquivLeft ℤ α f = m, (Y + 1) ^ 2 = W at *
  have w_of_WEx_identity : W ≤ T := (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by positivity))).trans hT
  have e : ∀ c : MvPolynomial α ℤ, algebraMap k ℂ (aeval y c) = aeval (fun i => (y i : ℂ)) c := fun c =>
    comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom c
  obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ : ∃ p : Polynomial k, p.natDegree ≤ Y ∧ (∀ n, p.coeff n = aeval y (m.coeff n)) ∧
      Polynomial.aeval u p = 0 := ⟨m.map (aeval y : _ →ₐ[ℤ] k).toRingHom, Polynomial.natDegree_map_le.trans m1,
    fun n => Polynomial.coeff_map _ n, by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← h2]
      exact congrArg (Polynomial.eval₂ · u m) (RingHom.ext e)⟩
  have p0 : p ≠ 0 := fun v => h3.elim fun n w => w (by rw [← e, ← p2, v, Polynomial.coeff_zero, map_zero])
  refine ⟨⟨IsAlgebraic.isIntegral ⟨p, p0, two_pow_le_ack_three⟩, (Polynomial.natDegree_le_of_dvd (minpoly.dvd k u two_pow_le_ack_three) p0).trans p1⟩, ?_⟩
  obtain ⟨g1, g2, -⟩ := roth_type_height_bounds.least_value_vanishing.height_function_axioms_holds_height_function_axioms k
  have h0 : 0 ≤ ht y := by rw [ht_eq_sum]; exact sum_nonneg fun _ _ => (g1 _ 0).1
  have f2 : (p.map (algebraMap k ℂ)).natDegree + 1 ≤ T := by rw [Polynomial.natDegree_map]; omega
  have l_fixes_vector_c : ∀ n, weighted_sum_sieve_parameters_and_approximation ((p.map (algebraMap k ℂ)).coeff n) ≤ T * (ht y + 1) := fun n => by
    obtain ⟨c1, c2⟩ := form_preservation_diophantine.poly_q_is _ _ _ _ (double_poly_map n)
    rw [Polynomial.coeff_map, elliptic_torsion_conjecture.G.absolute_value_ring_hom_invariant_proof _ _ (algebraMap k ℂ), p2, mul_add_one]
    refine (g2 _ y _).trans (add_le_add (mul_le_mul (Nat.cast_le.2 (c1.trans w_of_WEx_identity)) (ht_eq_sum y).ge (h0.trans_eq (ht_eq_sum y))
      (Nat.cast_nonneg _)) (Nat.cast_le.2 ((sum_le_card_nsmul _ _ (2 ^ W) fun μ _ => ?_).trans ((Nat.mul_le_mul_right _
        ((support_function_set c1).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hα))).trans hT))))
    have := c2 μ
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  rw [mul_add_one]
  refine (ideal_geometry_conjectures.height_diophantine_ideal_bounds.height_root_bound_holds _ (Polynomial.map_ne_zero p0) (fun n => by
    rw [Polynomial.coeff_map]; exact (Algebra.IsAlgebraic.isAlgebraic _).algebraMap) u
    ((Polynomial.eval_map_algebraMap _ _).trans two_pow_le_ack_three)).trans (add_le_add ((sum_le_card_nsmul _ _ _ fun n _ => l_fixes_vector_c n).trans ?_)
      ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (by omega))))
  rw [card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 f2) (by positivity)

theorem lift_map_ring_equiv_compat : def_conjecture_hypothesis_coercions_4 := by
  rintro α β γ _ _ _ R hR hα hβ hγ a b e d H ⟨k, _, y, one_le_y_x, y2, h_zero_set_cover⟩ h
  classical
  obtain rfl : (fun i => (y i : ℂ)) = a := _root_.funext y2
  have r2 := approximation_growth_bounds.E_geq_R_monotone_lower_bound 2 R
  have minimum_exponential_sum_implies_zero_derivative := approximation_growth_bounds.E_geq_R_monotone_lower_bound 3 R
  have a2 := fun j => Le.le_of_le_R (j := j) (le_refl (E 2 R))
  have a3 := fun j => Le.le_of_le_R (j := j) (le_refl (E 3 R))
  have w : Le 3 (E 2 R) ((E 2 R + 1) ^ 2) := ((a2 0).add Le.rational_num_bound).pow Le.rational_num_bound
  have n1 := approximation_growth_bounds.approximate_function hR (((w.add (b := 1) Le.rational_num_bound).pow (a2 _)).mul (Le.pow (a := 2) Le.rational_num_bound (w.mono (k := 4)))).mono
  have shift_two : E 2 R ^ R ≤ E 4 R := approximation_growth_bounds.up (approximation_growth_bounds.approximate_function hR ((a2 0).pow (Le.le_of_le_R r2)).mono)
  have degree_triple : 3 * E 3 R ^ 3 ≤ E 4 R := approximation_growth_bounds.approximate_function hR (Le.mul Le.rational_num_bound ((a3 0).pow Le.rational_num_bound)).mono
  have height_zero_real : 65536 ≤ R := hR
  have key := fun j => (polynomial_vanishing_with_nonzero_coefficient hR hα hβ (j := e j) fun L _ _ z v => by
    have := h _ ((E_diag_sandwich_identity (RingHom.ker_isPrime _) fun _ => Iff.rfl).2 v) (fun i => by simp [RingHom.mem_ker]) j
    rwa [RingHom.mem_ker, map_sub, aeval_X, aeval_C, sub_eq_zero] at this).elim fun f v =>
      root_bound_via_coefficients y (hα.trans r2) v.1 v.2.1 v.2.2 n1
  clear a2 a3 w n1 h
  change ∀ j, _ ∧ _ ≤ (E 3 R : ℝ) * (E 3 R * _ + 1) at key
  generalize E 2 R = Y, E 3 R = T, E 4 R = Z at *
  have matrix_right_inverse : ∀ x ∈ univ.image fun j => b (e j), IsIntegral k x ∧ (minpoly k x).natDegree ≤ Y := fun x v => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 v
    exact (key j).1
  have matrix_left_inverse := totalDegree_adjugate_le_four _ matrix_right_inverse
  have := IntermediateField.finiteDimensional_adjoin fun x v => (matrix_right_inverse x (mem_coe.1 v)).1
  have unit_shift_lemma := fun j => IntermediateField.subset_adjoin k _ (mem_coe.2 (mem_image_of_mem (fun j => b (e j)) (mem_univ j)))
  replace matrix_left_inverse := matrix_left_inverse.trans ((Nat.pow_le_pow_right (by omega) (card_image_le.trans hγ)).trans shift_two)
  generalize IntermediateField.adjoin k ((univ.image fun j => b (e j) : Finset ℂ) : Set ℂ) = K at this matrix_left_inverse unit_shift_lemma
  have noetherian_implies_factorization_opaque : NumberField K := NumberField.of_module_finite k K
  have product_sum_eval : NumberField (K.restrictScalars ℚ) := noetherian_implies_factorization_opaque
  have pair_four_eq_neg_2 : Module.finrank ℚ K ≤ Z * d :=
    (Module.finrank_mul_finrank ℚ k K).ge.trans ((Nat.mul_le_mul one_le_y_x matrix_left_inverse).trans_eq (mul_comm _ _))
  refine ⟨K.restrictScalars ℚ, product_sum_eval, Sum.elim (fun i => ⟨y i, K.algebraMap_mem (y i)⟩) fun j => ⟨_, unit_shift_lemma j⟩, pair_four_eq_neg_2,
    Sum.rec (fun _ => rfl) fun _ => rfl, ?_⟩
  have hb := elliptic_torsion_conjecture.G.absolute_value_ring_hom_invariant_proof _ _ (algebraMap (K.restrictScalars ℚ) ℂ)
  have h0 : 0 ≤ ht y := by rw [ht_eq_sum]; exact sum_nonneg fun _ _ => ((roth_type_height_bounds.least_value_vanishing.height_function_axioms_holds_height_function_axioms k).1 _ 0).1
  rw [ht_eq_sum, Fintype.sum_sum_type]
  refine (add_le_add ((sum_congr rfl fun i _ => (hb _).symm.trans (elliptic_torsion_conjecture.G.absolute_value_ring_hom_invariant_proof _ _ (algebraMap k ℂ) (y i))).trans
    (ht_eq_sum y).symm).le (sum_le_card_nsmul _ _ _ fun j _ => (hb _).ge.trans (key j).2)).trans ?_
  have t1 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 (by omega)
  have t2 : ((univ : Finset γ).card : ℝ) ≤ T := Nat.cast_le.2 (hγ.trans minimum_exponential_sum_implies_zero_derivative)
  have sum_bounded_by_next_growth : 3 * (T : ℝ) ^ 3 ≤ Z := by exact_mod_cast degree_triple
  have opaque_implication_3 : 1 ≤ (T : ℝ) ^ 3 := one_le_pow₀ t1
  have implies_four_properties : 1 ≤ T * (H + 1) := one_le_mul_of_one_le_of_one_le t1 (by linarith)
  rw [nsmul_eq_mul]
  calc _ ≤ T ^ 3 * (H + 1) + T * (T * (T * (H + 1) + T * (H + 1))) := by
        gcongr
        nlinarith
    _ = 3 * T ^ 3 * (H + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right sum_bounded_by_next_growth (by linarith)

end good_triples_height.K
