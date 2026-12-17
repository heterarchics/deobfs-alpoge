module
public import Proofs.witt_vector_polynomials_4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.shift_invariance_bounds

namespace bounded_poly_construction_existence
variable {α β σ φ ι : Type} {κ : ℕ}

theorem valuation_nonneg_witt_vector_weight_filtration (x : ℤ) : 0 ≤ negation_vector x := Real.log_nonneg (le_max_left _ _)

theorem p_adic_mul_le_add (x y : ℤ) : negation_vector (x * y) ≤ negation_vector x + negation_vector y := by
  unfold negation_vector
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

def coeff_in_hull_condition (B : ℝ) (F : MvPolynomial ι ℤ) : Prop := ∀ a, |((F.coeff a : ℤ) : ℝ)| ≤ B

namespace coeff_in_hull_condition
variable {B B' : ℝ} {F G : MvPolynomial ι ℤ}

theorem mono (h : coeff_in_hull_condition B F) (hB : B ≤ B') : coeff_in_hull_condition B' F := fun a => (h a).trans hB

theorem add (h : coeff_in_hull_condition B F) (h' : coeff_in_hull_condition B' G) : coeff_in_hull_condition (B + B') (F + G) := fun a => by
  have : (F + G).coeff a = F.coeff a + G.coeff a := by simp
  rw [this, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h a) (h' a))

theorem sub_2 (h : coeff_in_hull_condition B F) (h' : coeff_in_hull_condition B' G) : coeff_in_hull_condition (B + B') (F - G) := fun a => by
  rw [coeff_sub, Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (h a) (h' a))

theorem good_for_monomial (b : ι →₀ ℕ) : coeff_in_hull_condition 1 (monomial b (1 : ℤ)) := fun a => by
  classical
  rw [coeff_monomial]
  split_ifs <;> simp

theorem good_for_mul_X (h : coeff_in_hull_condition B F) (l : ι) : coeff_in_hull_condition B (F * X l) := fun a => by
  classical
  rw [coeff_mul_X']
  split_ifs
  · exact h _
  · simpa using (abs_nonneg _).trans (h 0)

theorem rename {ι' : Type} {f : ι → ι'} (hf : Function.Injective f) (h : coeff_in_hull_condition B F) : coeff_in_hull_condition B (rename f F) := fun a => by
  by_cases h0 : (MvPolynomial.rename f F).coeff a = 0
  · simpa [h0] using (abs_nonneg _).trans (h 0)
  · obtain ⟨b, rfl, -⟩ := coeff_rename_ne_zero f F a h0
    rw [coeff_rename_mapDomain f hf]
    exact h b

theorem good_exp_bound_from {k Q : ℕ} {J : ℝ} (h : height_bound_algebraic_independence k (2 * Q + 1) J F) : coeff_in_hull_condition (Real.exp (J / (2 * Q + 1))) F := fun a => by
  have h₁ : negation_vector (F.coeff a) ≤ J / (2 * Q + 1) := by
    rw [le_div_iff₀' (by positivity)]
    exact_mod_cast h.2 a
  exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h₁)

theorem from_good {k Q : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 4 * Q ≤ J) (hd : F.totalDegree ≤ k) (h : coeff_in_hull_condition (3 * Real.exp (J / (2 * Q + 1))) F) :
    height_bound_algebraic_independence k Q J F := by
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hx : 0 ≤ J / (2 * Q + 1) := div_nonneg (by linarith) (by positivity)
  refine ⟨hd, fun a => ?_⟩
  have h₁ : negation_vector (F.coeff a) ≤ 2 + J / (2 * Q + 1) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by linarith)) ((h a).trans ?_))
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
  have h₂ : (2 * Q + 1) * (J / (2 * Q + 1)) = J := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ hQ]

end coeff_in_hull_condition

theorem encoding_injective_bounded_poly_construction_existence : Function.Injective (sum_map_inl_x (α := α) β σ κ) := fun _ _ h => Sum.inl_injective (Sum.inl_injective h)

theorem from_constructed_polynomial {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} (e : σ → α) {k E W_c1_eq_M1_c Q : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 4 * Q ≤ J)
    (hden : height_bound_algebraic_independence k (2 * Q + 1) J den) (hnum : ∀ l, height_bound_algebraic_independence k (2 * Q + 1) J (num l)) (h_det_ne_zero_5 : k + E + κ + 2 ≤ W_c1_eq_M1_c) (i : numerator_index_type_filtered_submodule_main_theorem β σ κ) :
    height_bound_algebraic_independence W_c1_eq_M1_c Q J (enumerated_polynomials κ den num e E i) := by
  have one : 1 ≤ Real.exp (J / (2 * Q + 1)) :=
    Real.one_le_exp (div_nonneg (le_trans (by positivity) left_kernel_of_one_minus_eps) (by positivity))
  have variable_in_iterated_poly_has_degree_one : ∀ l : bounded_nilpotent_factorization_data α β σ κ, coeff_in_hull_condition 1 (X l) := fun l => coeff_in_hull_condition.good_for_monomial _
  have dX : ∀ l : bounded_nilpotent_factorization_data α β σ κ, (X l : MvPolynomial _ ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have sigma_embedding_s_component := (coeff_in_hull_condition.good_exp_bound_from hden).rename (encoding_injective_bounded_poly_construction_existence (β := β) (σ := σ) (κ := κ))
  have lifted_derivation := (totalDegree_rename_le (sum_map_inl_x β σ κ) den).trans hden.1
  rcases i with w | j | ⟨b, i⟩
  · refine coeff_in_hull_condition.from_good left_kernel_of_one_minus_eps ((totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_))
      (((sigma_embedding_s_component.good_for_mul_X _).sub_2 ((coeff_in_hull_condition.good_exp_bound_from (hnum w)).rename encoding_injective_bounded_poly_construction_existence)).mono (by linarith))
    · exact (Nat.add_le_add lifted_derivation (dX _)).trans (by omega)
    · exact ((totalDegree_rename_le _ _).trans (hnum w).1).trans (by omega)
  · rw [enumerated_polynomials]
    split_ifs
    · exact coeff_in_hull_condition.from_good left_kernel_of_one_minus_eps ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega)) (lifted_derivation.trans (by omega))))
        (((variable_in_iterated_poly_has_degree_one _).sub_2 sigma_embedding_s_component).mono (by linarith))
    · refine coeff_in_hull_condition.from_good left_kernel_of_one_minus_eps ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
        ((totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))))) ?_
      · exact (Nat.add_le_add (dX _) (totalDegree_X_pow _ _).le).trans (by omega)
      · rw [mul_comm (X _), X_pow_eq_monomial]
        exact ((variable_in_iterated_poly_has_degree_one _).sub_2 ((coeff_in_hull_condition.good_for_monomial 0).add ((coeff_in_hull_condition.good_for_monomial _).good_for_mul_X _))).mono (by linarith)
  · refine coeff_in_hull_condition.from_good left_kernel_of_one_minus_eps ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
      ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))) ?_
    · have : i.1.sum (fun _ => id) = κ := i.2
      exact (Nat.add_le_add (dX _) ((totalDegree_rename_le _ _).trans (totalDegree_monomial_le _ _))).trans (by omega)
    · exact (Nat.add_le_add (dX _) (dX _)).trans (by omega)
    · rw [enumerated_polynomials, mul_comm (X (scale_param b)), rename_monomial]
      exact ((variable_in_iterated_poly_has_degree_one _).sub_2 (((coeff_in_hull_condition.good_for_monomial _).good_for_mul_X _).add ((variable_in_iterated_poly_has_degree_one _).good_for_mul_X _))).mono (by linarith)

def eval_vector (z : α ⊕ β → ℤ) (c : Fin 3 → ℤ) (t : homogeneous_exponent_type σ κ → ℤ) (w y : homogeneous_exponent_type σ κ → homogeneous_exponent_type σ κ → ℤ) : bounded_nilpotent_factorization_data α β σ κ → ℤ :=
  Sum.elim z (Sum.elim c (Sum.elim t (Sum.elim (Function.uncurry w) (Function.uncurry y))))

def bound_vector (τ : α ⊕ β → ℝ) (c c' : ℝ) : bounded_nilpotent_factorization_data α β σ κ → ℝ :=
  Sum.elim τ (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) fun _ => c')))

theorem leq_implies_components {k κ E k' m C a W_c1_eq_M1_c : ℕ} (hk : 0 < k) (h : dimension_formula_filtered_submodule_main_theorem k κ E k' m C a ≤ W_c1_eq_M1_c) :
    k * k' + κ * k + E * (k ^ 2 + 2) + 4 ≤ W_c1_eq_M1_c ∧ k + (k ^ 2 + 2) + C * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) ≤ W_c1_eq_M1_c ∧
      4 * m ≤ W_c1_eq_M1_c ∧ 2 * (k' + k * E + κ + 1) + 2 ≤ W_c1_eq_M1_c ∧ a ≤ W_c1_eq_M1_c ∧ k + E + κ + 2 ≤ W_c1_eq_M1_c := by
  rw [dimension_formula_filtered_submodule_main_theorem] at h
  obtain ⟨S, hS⟩ : ∃ S, S = k * k' + κ * k + E * (k ^ 2 + 2) + 4 := ⟨_, rfl⟩
  have e : k * k' + κ * k + E * (k ^ 2 + 2) + k + 4 = S + k := by omega
  have hE : k * E ≤ E * (k ^ 2 + 2) := by nlinarith [Nat.mul_le_mul_left E (by nlinarith : k ≤ k ^ 2 + 2)]
  have h4 : 4 ≤ S := by omega
  have h1 : C * S + (k ^ 2 + 2 * k + 1) * (S + k) ≤ (C + 1) * (k + 1) ^ 2 * (S + k) := by
    nlinarith [Nat.zero_le (C * k), Nat.zero_le (C * (k ^ 2 + 2 * k) * (S + k))]
  have h2 : 2 * S + k ^ 2 + 2 * k + 2 ≤ (k ^ 2 + 2 * k + 1) * (S + k) := by
    nlinarith [Nat.mul_le_mul_right S hk, Nat.mul_le_mul_left (k ^ 2) h4, Nat.zero_le (k ^ 2 * k), Nat.mul_le_mul_left k hk]
  rw [e] at h
  rw [← hS]
  omega

theorem eval_of_constructed_is_zero {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α} {E : ℕ} {z : α ⊕ β → ℤ} {a : ℤ}
    {t : homogeneous_exponent_type σ κ → ℤ} {w y : homogeneous_exponent_type σ κ → homogeneous_exponent_type σ κ → ℤ}
    (hrel : ∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l))
    (hy : ∀ b i, y b i = t b * eval (fun s => z (.inl (e s))) (monomial i.1 1) + (1 + a * eval (z ∘ .inl) den ^ E) * w b i)
    (i : numerator_index_type_filtered_submodule_main_theorem β σ κ) :
    eval (eval_vector z ![eval (z ∘ .inl) den, a, 1 + a * eval (z ∘ .inl) den ^ E] t w y) (enumerated_polynomials κ den num e E i) = 0 := by
  rcases i with l | j | ⟨b, i⟩
  · simp only [enumerated_polynomials, map_sub, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hrel l)
  · rw [enumerated_polynomials]
    split_ifs
    · simp only [map_sub, eval_X, eval_rename]
      exact sub_self _
    · simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_X]
      exact sub_self _
  · simp only [enumerated_polynomials, map_sub, map_add, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hy b i)

theorem eval_vector_bounded {z : α ⊕ β → ℤ} {c : Fin 3 → ℤ} {t : homogeneous_exponent_type σ κ → ℤ} {w y : homogeneous_exponent_type σ κ → homogeneous_exponent_type σ κ → ℤ} {τ : α ⊕ β → ℝ}
    {x x' J : ℝ} (hz : ∀ l, negation_vector (z l) ≤ τ l * J ∧ τ l ≤ x) (hc : ∀ j, negation_vector (c j) ≤ x * J) (ht : ∀ b, negation_vector (t b) ≤ x * J)
    (hw : ∀ b i, negation_vector (w b i) ≤ x * J) (hy : ∀ b i, negation_vector (y b i) ≤ x' * J) (hx : x' ≤ x) (l : bounded_nilpotent_factorization_data α β σ κ) :
    negation_vector (eval_vector z c t w y l) ≤ bound_vector τ x x' l * J ∧ bound_vector τ x x' l ≤ x := by
  rcases l with l | j | b | ⟨b, i⟩ | ⟨b, i⟩
  exacts [hz l, ⟨hc j, le_rfl⟩, ⟨ht b, le_rfl⟩, ⟨hw b i, le_rfl⟩, ⟨hy b i, hx⟩]

theorem coprime_construction [Fintype φ] (z : ι → ℤ) (lv : ι) (lie_subalgebra_from_embedding : φ → ι) {W_c1_eq_M1_c Q a : ℕ} {J : ℝ} {γ : ℕ → ℝ} (left_kernel_of_one_minus_eps : 4 * Q ≤ J)
    (h1 : 1 ≤ W_c1_eq_M1_c) (ha : a ≤ W_c1_eq_M1_c) (boolean_component_weight : 0 < z lv ∧ negation_vector (z lv) ≤ W_c1_eq_M1_c * J) (hu : ∀ f, 0 < z (lie_subalgebra_from_embedding f) ∧ negation_vector (z (lie_subalgebra_from_embedding f)) ≤ W_c1_eq_M1_c * J)
    (hcop : Pairwise fun f f' => IsCoprime (z (lie_subalgebra_from_embedding f)) (z (lie_subalgebra_from_embedding f'))) (hγ : ∀ j, 0 ≤ γ j)
    (g_at_base : γ 0 + 1 / W_c1_eq_M1_c ≤ negation_vector (z lv) / J) (g1 : γ 1 + 1 / W_c1_eq_M1_c ≤ a * ∑ f, negation_vector (z (lie_subalgebra_from_embedding f)) / J) (g2 : γ 2 + 1 / W_c1_eq_M1_c ≤ negation_vector (z lv) / J) :
    ∀ j < 3, (∀ f, height_bound_algebraic_independence W_c1_eq_M1_c Q J (option_eval_helper (X lv) (fun f => X (lie_subalgebra_from_embedding f)) j f) ∧ option_eval_helper 1 (fun _ => a) j f ≤ W_c1_eq_M1_c ∧
        0 < eval z (option_eval_helper (X lv) (fun f => X (lie_subalgebra_from_embedding f)) j f) ∧ negation_vector (eval z (option_eval_helper (X lv) (fun f => X (lie_subalgebra_from_embedding f)) j f)) ≤ W_c1_eq_M1_c * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (option_eval_helper (X lv) (fun f => X (lie_subalgebra_from_embedding f)) j f))
        (eval z (option_eval_helper (X lv) (fun f => X (lie_subalgebra_from_embedding f)) j f'))) ∧ 0 ≤ γ j ∧
      γ j + 1 / W_c1_eq_M1_c ≤ ∑ f, (option_eval_helper 1 (fun _ => a) j f : ℕ) * (negation_vector (eval z (option_eval_helper (X lv) (fun f => X (lie_subalgebra_from_embedding f)) j f)) / J) := by
  have eisenstein_lambert_series : 0 ≤ J := le_trans (by positivity) left_kernel_of_one_minus_eps
  have height_bound_monomial : ∀ b : ι →₀ ℕ, (monomial b (1 : ℤ)).totalDegree ≤ 1 → height_bound_algebraic_independence W_c1_eq_M1_c Q J (monomial b 1) := fun b hb =>
    coeff_in_hull_condition.from_good left_kernel_of_one_minus_eps (hb.trans h1) ((coeff_in_hull_condition.good_for_monomial b).mono (by
      linarith [Real.one_le_exp (show 0 ≤ J / (2 * Q + 1) by positivity)]))
  have height_bound_trivial : height_bound_algebraic_independence W_c1_eq_M1_c Q J (1 : MvPolynomial ι ℤ) := height_bound_monomial 0 (by simp)
  have h_height_bound_5 : ∀ l, height_bound_algebraic_independence W_c1_eq_M1_c Q J (X l : MvPolynomial ι ℤ) := fun l => height_bound_monomial _ (totalDegree_X l).le
  have neg_vec_one_zero : negation_vector 1 = 0 := by simp [negation_vector]
  have h_weight_nonneg_3 : (0 : ℝ) ≤ W_c1_eq_M1_c * J := by positivity
  intro j hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals refine ⟨?_, ?_, hγ _, ?_⟩
  · rintro (_ | f) <;> simp [option_eval_helper, height_bound_trivial, h_height_bound_5, h1, boolean_component_weight, neg_vec_one_zero, h_weight_nonneg_3]
  · rintro (_ | f) (_ | f') h <;> simp_all [option_eval_helper, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, option_eval_helper, neg_vec_one_zero] using g_at_base
  · rintro (_ | f) <;> simp [option_eval_helper, height_bound_trivial, h_height_bound_5, h1, ha, hu, neg_vec_one_zero, h_weight_nonneg_3]
  · rintro (_ | f) (_ | f') h
    · exact absurd rfl h
    · simp [option_eval_helper, isCoprime_one_left]
    · simp [option_eval_helper, isCoprime_one_right]
    · simp only [option_eval_helper, eval_X]
      exact hcop fun e' => h (congrArg some e')
  · simpa [Fintype.sum_option, option_eval_helper, neg_vec_one_zero, Finset.mul_sum] using g1
  · rintro (_ | f) <;> simp [option_eval_helper, height_bound_trivial, h_height_bound_5, h1, boolean_component_weight, neg_vec_one_zero, h_weight_nonneg_3]
  · rintro (_ | f) (_ | f') h <;> simp_all [option_eval_helper, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, option_eval_helper, neg_vec_one_zero] using g2

open witt_frobenius_coefficient_filter

theorem mod_p_reduction {p : ℕ} [Fact p.Prime] {n : ℕ} (lv : ι) (lie_subalgebra_from_embedding : φ → ι) (a : ℕ) :
    (fun j f => map_stab p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.map (Int.castRingHom _)
      (option_eval_helper (X lv) (fun f => X (lie_subalgebra_from_embedding f)) j f)) ^ option_eval_helper 1 (fun _ => a) j f) =
      option_eval_helper (witt_map_polynomial p n _ (X lv)) fun f => witt_map_polynomial p n _ (X (lie_subalgebra_from_embedding f)) ^ a := by
  funext j f
  rcases j with _ | _ | j <;> rcases f with _ | f <;> simp [option_eval_helper, witt_map_polynomial_unfold]

theorem nonzero_mod_p {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) {z : α ⊕ β → ℤ} {den : MvPolynomial α ℤ}
    (hd : ((eval (z ∘ .inl) den : ℤ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0) : witt_denominator_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (β := β) (up p den) ≠ 0 := fun h => by
  have h₁ := ev_up_poly_eq_aeval hn (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) den
  have h₂ := ring_hom_comm_aeval (Int.castRingHom (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (z ∘ .inl) den
  rw [h, map_zero] at h₁
  refine hd ?_
  rw [← map_intCast (frobenius_composed_with_coeff p n (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h₁]
  exact congrArg _ h₂

theorem homogeneous_vanishes_via_matrix [Fintype (homogeneous_exponent_type σ κ)] [DecidableEq (homogeneous_exponent_type σ κ)] {K : Type} [Field K] {h : MvPolynomial σ K}
    (hh : h.IsHomogeneous κ) {y : homogeneous_exponent_type σ κ → homogeneous_exponent_type σ κ → ℤ} (det_bound_divisibility : (((Matrix.of y).det : ℤ) : K) ≠ 0)
    (h0 : ∀ b, ∑ i : homogeneous_exponent_type σ κ, h.coeff i.1 * (y b i : K) = 0) : h = 0 := by
  have hc : (fun i : homogeneous_exponent_type σ κ => h.coeff i.1) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom K).mapMatrix (Matrix.of y)) ?_ ?_
    · rw [← RingHom.map_det]
      exact det_bound_divisibility
    · funext b
      rw [Pi.zero_apply, ← h0 b]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact (homogeneous_polynomial_decomposition_bounded_poly_construction_existence hh).trans (Finset.sum_eq_zero fun i _ => by rw [show h.coeff i.1 = 0 from congrFun hc i, zero_smul])

end bounded_poly_construction_existence
open bounded_poly_construction_existence witt_frobenius_coefficient_filter

theorem nullstellensatz_transfer_conditional : main_theorem_conditional_filtered_submodule_main_theorem := by
  intro hT h3 hB h_growth_conditions auxiliary_inequality_main_result α β σ φ _ _ _ _ _ n k t κ E k' m J₁ C₁ W_c1_eq_M1_c extra_param diophantine_condition _ _ hn hk hm hAlg h_transfer_property h_tower_var h_det_ne_zero_5
    J z den num e u τ γ M left_kernel_of_one_minus_eps he hz hden hnum moller_character_formula hrel hu hcop hγ hsum hM h_main_3 hP
  by_contra hno
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, main_result_146⟩ := leq_implies_components hk h_det_ne_zero_5
  obtain ⟨a, ha⟩ : ∃ a, a = k * (k * t + 1) := ⟨_, rfl⟩
  rw [← ha] at hAlg shifted_cl_index
  push_cast at left_kernel_of_one_minus_eps
  have p1 : (0 : ℝ) ≤ extra_param := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have two_pow_le_ack_three : (0 : ℝ) ≤ k * Fintype.card α := by positivity
  have pow_four_le_two_pow : (0 : ℝ) ≤ diophantine_condition := Nat.cast_nonneg _
  have analytic_function_properties : 1 ≤ J := by linarith only [left_kernel_of_one_minus_eps, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow]
  have h_decomp_11 : 4 * diophantine_condition ≤ J := by linarith only [left_kernel_of_one_minus_eps, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow]
  have eisenstein_lambert_series : 0 < J := one_pos.trans_le analytic_function_properties
  have drop_first_var_aeval : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have m1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_k_le_m1 : (k : ℝ) ≤ W_c1_eq_M1_c := Nat.cast_le.2 (by omega)
  have conditional_vector_map : ∀ l, negation_vector (z l) ≤ k * J := fun l => (hz l).1.trans (mul_le_mul_of_nonneg_right (hz l).2.2 eisenstein_lambert_series.le)
  have corrected_q_module_map : negation_vector (eval (z ∘ .inl) den) ≤ (k ^ 2 + 2) * J := by
    have := auxiliary_inequality_main_result α den (z ∘ .inl) k J (k * J) hden.1 eisenstein_lambert_series.le (by positivity) (fun b => le_trans
      (le_mul_of_one_le_left (valuation_nonneg_witt_vector_weight_filtration _) (Nat.one_le_cast.2 (Nat.succ_pos _))) (hden.2 b)) fun l => conditional_vector_map _
    linarith only [this, left_kernel_of_one_minus_eps, p1, p2, pow_four_le_two_pow]
  obtain ⟨a', v0, h_moller_witness, h_fourth_component, moller_bound⟩ := h_growth_conditions _ E ((k * k' + κ * k + 2) * J) moller_character_formula (by positivity)
  have q_bracket_bound : (0 : ℝ) ≤ k * k' * J := by positivity
  have pm_identity : (0 : ℝ) ≤ κ * k * J := by positivity
  have ev_negation_identity : (0 : ℝ) ≤ E * (k ^ 2 + 2) * J := by positivity
  obtain ⟨t', w, y, hy, det_bound_divisibility, h_det_bound_2, log_height_upper_bound_height_bounds_and_monotonicity⟩ := h_transfer_property J (fun s => z (.inl (e s))) _ (by linarith only [left_kernel_of_one_minus_eps, p1, two_pow_le_ack_three, pow_four_le_two_pow])
    (fun s => conditional_vector_map _) v0 (by linarith only [h_moller_witness, q_bracket_bound]) hno
  have h_degree_bound_7 := eval_of_constructed_is_zero hrel hy
  generalize 1 + a' * eval (z ∘ .inl) den ^ E = v at v0 h_moller_witness h_fourth_component h_det_bound_2 log_height_upper_bound_height_bounds_and_monotonicity h_degree_bound_7
  have vS : negation_vector v ≤ (k * k' + κ * k + E * (k ^ 2 + 2) + 4) * J := by
    linarith only [h_fourth_component, analytic_function_properties, mul_le_mul_of_nonneg_left corrected_q_module_map (Nat.cast_nonneg (α := ℝ) E)]
  have linear_recurrence_and_polynomial_bounds : (k * k' + κ * k + E * (k ^ 2 + 2) + 4 : ℝ) * J ≤ W_c1_eq_M1_c * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast c1) eisenstein_lambert_series.le
  have case_q_with_bool_or_opaque : negation_vector v ≤ W_c1_eq_M1_c * J := vS.trans linear_recurrence_and_polynomial_bounds
  have discriminant_of_z : (k ^ 2 + 2 : ℝ) * J ≤ W_c1_eq_M1_c * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ^ 2 + 2 ≤ W_c1_eq_M1_c)) eisenstein_lambert_series.le
  have galois_division_valuation : 1 / (4 * (m : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [m1])
  have m0 : 0 ≤ 1 / (4 * (m : ℝ)) := by positivity
  have transpose_J_identity : k * k' + 2 ≤ negation_vector v / J := (le_div_iff₀ eisenstein_lambert_series).2 (by linarith only [h_moller_witness, pm_identity])
  have neg_vec_div_j_le : negation_vector v / J ≤ W_c1_eq_M1_c := (div_le_iff₀ eisenstein_lambert_series).2 case_q_with_bool_or_opaque
  have nonneg_kk : (0 : ℝ) ≤ k * k' := by positivity
  have h_inv_bound_3 : 1 / (W_c1_eq_M1_c : ℝ) ≤ 1 / (4 * m) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast matrix_divisibility_implies_subspace_preservation)
  have idempotent_commutes_with_a : (a : ℝ) * (1 / k) = k * t + 1 := by
    rw [ha]
    push_cast
    field_simp
  obtain ⟨γ₂, h_gamma_bound_6⟩ : ∃ x, x = negation_vector v / J - 1 / (4 * m) := ⟨_, rfl⟩
  have g2 : 0 ≤ γ₂ := by linarith only [h_gamma_bound_6, transpose_J_identity, nonneg_kk, galois_division_valuation]
  have h_filtered_seq_mono : negation_vector v - J / (4 * m) = γ₂ * J := by
    rw [h_gamma_bound_6]
    field_simp
  obtain ⟨G, quaternion_complex_linear_matrix, wronskian_valuation_bounds, G2, sigma_decomposition_and_lattice⟩ : ∃ G : ℕ → ℝ, G 0 = k * k' ∧ G 1 = a * γ + k * t ∧ G 2 = γ₂ ∧ ∀ j, 0 ≤ G j :=
    ⟨fun j => if j = 0 then k * k' else if j = 1 then a * γ + k * t else γ₂, rfl, rfl, rfl, fun j => by
      dsimp only
      split_ifs <;> positivity⟩
  obtain ⟨p, hp, h_mem_filter_snd, hkp, hF⟩ := h_tower_var J (eval_vector z ![eval (z ∘ .inl) den, a', v] t' w y) (enumerated_polynomials κ den num e E)
    (option_eval_helper (X (mk_indexed_function 2)) fun f => X (sum_map_inl_x β σ κ (u f))) (option_eval_helper 1 fun _ => a) (bound_vector τ W_c1_eq_M1_c γ₂) G
    (M * eval (z ∘ .inl) den * (Matrix.of y).det) (by linarith only [left_kernel_of_one_minus_eps, p2, two_pow_le_ack_three, pow_four_le_two_pow])
    (eval_vector_bounded (fun l => ⟨(hz l).1, (hz l).2.2.trans h_k_le_m1⟩)
      (Fin.forall_fin_succ.2 ⟨corrected_q_module_map.trans discriminant_of_z, Fin.forall_fin_two.2 ⟨moller_bound.trans (by linarith only [linear_recurrence_and_polynomial_bounds, ev_negation_identity, analytic_function_properties]), case_q_with_bool_or_opaque⟩⟩)
      (fun b => (log_height_upper_bound_height_bounds_and_monotonicity b b).2.1.trans case_q_with_bool_or_opaque) (fun b i => (log_height_upper_bound_height_bounds_and_monotonicity b i).2.2.trans case_q_with_bool_or_opaque) (fun b i => (log_height_upper_bound_height_bounds_and_monotonicity b i).1.trans_eq h_filtered_seq_mono)
      (by linarith only [h_gamma_bound_6, neg_vec_div_j_le, m0]))
    (fun i => ⟨from_constructed_polynomial e h_decomp_11 hden hnum main_result_146 i, h_degree_bound_7 i⟩)
    (coprime_construction _ _ _ h_decomp_11 (by omega) shifted_cl_index ⟨v0, case_q_with_bool_or_opaque⟩ (fun f => ⟨hu f, (conditional_vector_map _).trans (mul_le_mul_of_nonneg_right h_k_le_m1 eisenstein_lambert_series.le)⟩) hcop sigma_decomposition_and_lattice
      (show _ ≤ negation_vector v / J by linarith only [quaternion_complex_linear_matrix, transpose_J_identity, h_inv_bound_3, galois_division_valuation])
      (show _ ≤ a * ∑ f, negation_vector (z (.inl (u f))) / J by
        linarith only [wronskian_valuation_bounds, idempotent_commutes_with_a, h_inv_bound_3, galois_division_valuation, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) a)])
      (show _ ≤ negation_vector v / J by linarith only [G2, h_gamma_bound_6, h_inv_bound_3]))
    (mul_ne_zero (mul_ne_zero hM moller_character_formula) det_bound_divisibility)
    (by
      have : (k + (k ^ 2 + 2) + C₁ * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) : ℝ) * J ≤ W_c1_eq_M1_c * J :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast c2) eisenstein_lambert_series.le
      linarith only [this, h_main_3, corrected_q_module_map, h_det_bound_2, p_adic_mul_le_add (M * eval (z ∘ .inl) den) (Matrix.of y).det,
        p_adic_mul_le_add M (eval (z ∘ .inl) den), mul_le_mul_of_nonneg_left vS (Nat.cast_nonneg (α := ℝ) C₁)])
  have h_dvd_ne_zero : ∀ x : ℤ, x ∣ M * eval (z ∘ .inl) den * (Matrix.of y).det → (x : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := fun x hx h =>
    h_mem_filter_snd (((CharP.intCast_eq_zero_iff _ p x).1 h).trans hx)
  obtain ⟨P, symplectic_period_result, opaque_X_property_from_group_data⟩ := hP p (by omega) fun h => h_mem_filter_snd ((h.mul_right _).mul_right _)
  have up_preserves_degree : ∀ {F : MvPolynomial α ℤ}, F.totalDegree ≤ k → (up p F).totalDegree ≤ k := fun hF =>
    (Finset.sup_mono (support_map_subset _ _)).trans hF
  obtain ⟨𝒳, out⟩ := hAlg p (by omega) _ α β σ φ _ _ e u P le_rfl he (up_preserves_degree hden.1) (fun l => up_preserves_degree (hnum l).1)
    (nonzero_mod_p hn (h_dvd_ne_zero _ ((dvd_mul_left _ _).mul_right _))) opaque_X_property_from_group_data
  obtain ⟨h, h0, hh, h_ideal_membership_3⟩ := main_existence_theorem_bounded_poly_construction_existence hT h3 hB hn hk hden.1 out (τ := bound_vector τ W_c1_eq_M1_c γ₂) (γ := G)
    (fun l => (hz l).2) hγ symplectic_period_result quaternion_complex_linear_matrix wronskian_valuation_bounds (sigma_decomposition_and_lattice 2) (fun _ _ => G2.ge) four_element_fin_vector
  rw [mod_p_reduction] at hF
  refine h0 (homogeneous_vanishes_via_matrix hh (h_dvd_ne_zero _ (dvd_mul_left _ _)) fun b => ?_)
  have := hF _ (h_ideal_membership_3 b)
  simp only [map_sum, map_smul, witt_map_polynomial_on_variable, ev_ghost_component hn, int_to_witt_vector, map_intCast, smul_eq_mul] at this
  exact this

theorem alternative_conditional_main_result : alternative_main_conditional := by
  intro h3 hB h_growth_conditions auxiliary_inequality_main_result h_transfer_property h_tower_var hSM hT hAlg α β σ φ _ _ _ _ _ n k hn hk
  obtain ⟨t, ht⟩ := hAlg (Fintype.card σ) n k hn
  obtain ⟨κ, E, k', hA⟩ := ht (k * (k * t + 1))
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₁, C₁, _, _, hS⟩ := h_transfer_property hSM σ κ (m + 1) k m.succ_pos
  obtain ⟨W_c1_eq_M1_c, h_det_ne_zero_5⟩ : ∃ W_c1_eq_M1_c, W_c1_eq_M1_c = dimension_formula_filtered_submodule_main_theorem k κ E k' (m + 1) C₁ (k * (k * t + 1)) + Fintype.card (bounded_nilpotent_factorization_data α β σ κ) +
    Fintype.card (numerator_index_type_filtered_submodule_main_theorem β σ κ) + Fintype.card (Option φ) + n + 3 := ⟨_, rfl⟩
  have sq : W_c1_eq_M1_c ≤ 4 * W_c1_eq_M1_c ^ 2 := by nlinarith
  obtain ⟨J₀, Q, hC⟩ := h_tower_var (bounded_nilpotent_factorization_data α β σ κ) (numerator_index_type_filtered_submodule_main_theorem β σ κ) (Option φ) n 3 (4 * W_c1_eq_M1_c ^ 2) (by omega) (by omega) (by omega) hn
    (by omega) (by omega)
  refine ⟨J₀ + J₁ + k * Fintype.card α + 4 * Q + 1, 2 * Q + 1, fun J z den num e u τ γ M h1 h2 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result hd_one_one h12 h13 one_minus_s_sq h_pow_le_3 => ?_⟩
  obtain ⟨H, H0, gauge_maps_and_lattice_decompositions, lattice_reindexing_linear_maps, matrix_degree_bounds_and_growth⟩ := nullstellensatz_transfer_conditional hT h3 hB h_growth_conditions auxiliary_inequality_main_result α β σ φ n k t κ E k' (m + 1) J₁ C₁ W_c1_eq_M1_c J₀ Q hn hk m.succ_pos hA hS
    (implies_core_condition (by omega) hC) (by omega) J z den num e u τ γ M h1 h2 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result hd_one_one h12 h13 one_minus_s_sq h_pow_le_3
  exact ⟨H, H0, gauge_maps_and_lattice_decompositions, ⟨lattice_reindexing_linear_maps.1, fun b => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 m.le_succ) (valuation_nonneg_witt_vector_weight_filtration _)).trans (lattice_reindexing_linear_maps.2 b)⟩, matrix_degree_bounds_and_growth⟩

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
