module

public import Proofs.weight_function_core_map
public import Proofs.weighted_entropy_defs
public import Proofs.modular_approximation_bounds
public import Proofs.modular_reduction_balance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem outer_measure_subadditivity_2 {ι : Type} (s : Finset ι) (B : ι → product_finite_type → Prop) :
    probability_x (fun o => ∃ i ∈ s, B i o) ≤ ∑ i ∈ s, probability_x (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    exact le_of_eq (independent_family_measure.probability_of_false_event fun _ h => h)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (modular_update_probability.measure_subadditivity_union (B := B a) (C := fun o => ∃ i ∈ s, B i o) ?_).trans (add_le_add le_rfl ih)
    intro o h1 h2 h3
    obtain ⟨i, hi, hb⟩ := h3
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h1 hb
    · exact h2 ⟨i, hi, hb⟩

theorem exists_error_correction {m : ℕ} [NeZero m] (X : product_finite_type → ∀ α, ZMod (Q' α)) (A : product_finite_type → ∀ α, ZMod (Q α))
    (h_analytic_2 : uniform_random_variable (shifted_pair X A)) (E : product_finite_type → Φ × Fin (r + 1) → ZMod m) (hE : uniform_random_variable E) {t : ℝ}
    (h_eval_ne_prob : ∀ α, probability_x (fun o => E o α ≠ slice_by_fixed_q m (lift_vec_to_O fun o' => X o' α) o) ≤ t) :
    ∃ E₁ : product_finite_type → Φ × Fin (r + 1) → ZMod m, uniform_random_variable (shifted_pair E₁ A) ∧
      (∀ α, probability_x (fun o => E₁ o α ≠ E o α) ≤ 2 * Fintype.card (Φ × Fin (r + 1)) * t) ∧
      ∀ α, probability_x (fun o => E₁ o α ≠ slice_by_fixed_q m (lift_vec_to_O fun o' => X o' α) o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
  classical
  obtain ⟨-, hA, h_bounds_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_analytic_2
  set V : product_finite_type → Φ × Fin (r + 1) → ZMod m := fun o α => slice_by_fixed_q m (lift_vec_to_O fun o' => X o' α) o with h_eval_2
  have hV : measurable_wrt V X := fun ω ω' h => by
    funext α
    simp only [h_eval_2, slice_by_fixed_q, lift_vec_to_O, h]
  obtain ⟨E₁, h_approx_condition, hind, hpr⟩ := sieve_projection_bounds.exists_uniform_disagreeing h_bounds_2 hV hE
  have h_indep_36 : Indep E₁ A := modular_update_probability.indep_of_measurable_right hind (independent_family_measure.indep_left E₁ X)
  have hunion : probability_x (fun o => E o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
    calc probability_x (fun o => E o ≠ V o) ≤ probability_x (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ V o α) :=
          modular_update_probability.entropy_monotone_in_event fun o h => by
            by_contra hc
            push Not at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), probability_x (fun o => E o α ≠ V o α) := outer_measure_subadditivity_2 _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), t := Finset.sum_le_sum fun α _ => h_eval_ne_prob α
      _ = Fintype.card (Φ × Fin (r + 1)) * t := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : probability_x (fun o => E₁ o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := hpr.trans hunion
  refine ⟨E₁, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_approx_condition, hA, h_indep_36⟩, fun α => ?_, fun α => ?_⟩
  · refine (modular_update_probability.measure_subadditivity_union (B := fun o => E₁ o ≠ V o) (C := fun o => E o ≠ V o) ?_).trans ?_
    · intro o hb hc ha
      push Not at hb hc
      exact ha (by rw [hb, hc])
    · linarith
  · refine le_trans (modular_update_probability.entropy_monotone_in_event (B := fun o => E₁ o ≠ V o) fun o h h' => h ?_) h1
    rw [h']

private theorem elementary_matrix_det_eq_one {R : Type*} [CommRing R] (r : ℕ) (s : R) : (binomial_lower_triangular_matrix r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [binomial_lower_triangular_matrix]
  · intro i j hij
    simp [binomial_lower_triangular_matrix, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]

private theorem map_injective_core_map_bounds {R : Type*} [CommRing R] {r : ℕ} (s : R) :
    Function.Injective (binomial_power_matrix (r := r) s) := by
  intro x y h
  have hu : IsUnit (binomial_lower_triangular_matrix r s).det := by rw [elementary_matrix_det_eq_one]; exact isUnit_one
  have h' := congrArg (fun z => ((binomial_lower_triangular_matrix r s)⁻¹).mulVec z) h
  simp only [binomial_power_matrix, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h'
  exact h'

omit [Fintype Φ] [DecidableEq Φ] in
private theorem transform_injective {m : ℕ} (v : option_int_type) :
    Function.Injective (pair_reverse_or_shift (Φ := Φ) (r := r) (m := m) v) := by
  intro x y h
  funext p
  cases v with
  | none =>
    have h1 := congrFun h (p.1, Fin.rev p.2)
    simpa [pair_reverse_or_shift] using h1
  | some u =>
    have hφ : (fun l => x (p.1, l)) = fun l => y (p.1, l) := by
      apply map_injective_core_map_bounds (u : ZMod m)
      funext i
      exact congrFun h (p.1, i)
    exact congrFun hφ p.2

private def shift_reindex_equiv (m : ℕ) [NeZero m] (v : option_int_type) :
    (Φ × Fin (r + 1) → ZMod m) ≃ (Φ × Fin (r + 1) → ZMod m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (transform_injective v))

theorem measurable_split_coordinates {m : ℕ} [NeZero m] (v : option_int_type) {Γ : Type} [Fintype Γ]
    {E₁ : product_finite_type → Φ × Fin (r + 1) → ZMod m} {Z : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair E₁ Z)) :
    uniform_random_variable (shifted_pair (fun o => pair_reverse_or_shift v (E₁ o)) Z) :=
  independent_family_measure.indep_equiv_map h ((shift_reindex_equiv (Φ := Φ) (r := r) m v).prodCongr (Equiv.refl Γ))

private def box_zmod_equiv (m : ℕ) :
    ((Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α))) ≃ (∀ α : Φ × Fin (r + 1), ZMod m × ZMod (Q α)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem decompose_core_map_bounds {m : ℕ} [NeZero m] {F : product_finite_type → Φ × Fin (r + 1) → ZMod m} {A : product_finite_type → ∀ α, ZMod (Q α)}
    (h : uniform_random_variable (shifted_pair F A)) :
    mutually_independent (fun α => shifted_pair (fun o => F o α) (fun o => A o α)) ∧
      ∀ α, uniform_random_variable (shifted_pair (fun o => F o α) (fun o => A o α)) := by
  have hu := independent_family_measure.indep_equiv_map h (box_zmod_equiv (Q := Q) m)
  have h2 := (indep_pi_iff (E := fun α o => (F o α, A o α))).1 hu
  exact ⟨h2.2, h2.1⟩

omit [Fintype Φ] [DecidableEq Φ] in
private theorem congr_left_core_map_bounds {m : ℕ} (v : option_int_type) {e e' : Φ × Fin (r + 1) → ZMod m} (α : Φ × Fin (r + 1))
    (h : ∀ l, e (α.1, l) = e' (α.1, l)) : pair_reverse_or_shift v e α = pair_reverse_or_shift v e' α := by
  cases v with
  | none => exact h _
  | some u =>
    show binomial_power_matrix (u : ZMod m) (fun l => e (α.1, l)) α.2 = binomial_power_matrix (u : ZMod m) (fun l => e' (α.1, l)) α.2
    congr 1
    funext l
    exact h l

private theorem commutes_zmod_cast_core_map_bounds_2 {m : ℕ} (u : ℤ) (x : Fin (r + 1) → ℤ) (i : Fin (r + 1)) :
    ((binomial_power_matrix u x i : ℤ) : ZMod m) = binomial_power_matrix (u : ZMod m) (fun l => (x l : ZMod m)) i := by
  simp only [binomial_power_matrix, Matrix.mulVec, dotProduct, binomial_lower_triangular_matrix]
  push_cast
  rfl

omit [Fintype Φ] [DecidableEq Φ] in
private theorem commutes_zmod_cast_core_map_bounds_3 {m : ℕ} (v : option_int_type) (x : Φ × Fin (r + 1) → ℤ) (α : Φ × Fin (r + 1)) :
    pair_reverse_or_shift v (fun β => (x β : ZMod m)) α = ((apply_sieve_equidistribution v x α : ℤ) : ZMod m) := by
  cases v with
  | none => rfl
  | some u => exact (commutes_zmod_cast_core_map_bounds_2 u (fun l => x (α.1, l)) α.2).symm

private theorem binomial_power_inequality_core_map_bounds (l i : ℕ) : l.choose i * 2 ^ (l - i) ≤ 3 ^ l := by
  rcases le_or_gt i l with h | h
  · have e := add_pow (2 : ℕ) 1 l
    rw [show (2 : ℕ) + 1 = 3 by norm_num] at e
    rw [e]
    have hk : l - i ∈ Finset.range (l + 1) := Finset.mem_range.2 (by omega)
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => Nat.zero_le _) hk)
    rw [one_pow, mul_one, Nat.choose_symm h, mul_comm, Nat.cast_id]
  · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    exact Nat.zero_le _

omit [Fintype Φ] [DecidableEq Φ] in
private theorem real_bound (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2) {q₀ : ℝ}
    (x : Φ × Fin (r + 1) → ℤ) (hx0 : ∀ β, 0 ≤ x β) (hx : ∀ β, (x β : ℝ) ≤ q₀) (α : Φ × Fin (r + 1)) :
    |(apply_sieve_equidistribution v x α : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := by
  have hq₀ : 0 ≤ q₀ := le_trans (by exact_mod_cast hx0 α) (hx α)
  have h3 : (1 : ℝ) ≤ (r + 1) * 3 ^ r := by
    have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  cases v with
  | none =>
    show |((x (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ _
    rw [abs_of_nonneg (by exact_mod_cast hx0 _)]
    nlinarith [hx (α.1, Fin.rev α.2)]
  | some u =>
    have hu := boolean_component_weight u rfl
    show |((binomial_power_matrix u (fun l => x (α.1, l)) α.2 : ℤ) : ℝ)| ≤ _
    simp only [binomial_power_matrix, Matrix.mulVec, dotProduct, binomial_lower_triangular_matrix]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have log_height_bound : ∀ l : Fin (r + 1),
        |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)| ≤ 3 ^ r * q₀ := by
      intro l
      have hul : |(u : ℝ)| ≤ 2 := by exact_mod_cast hu
      have hc : (((l : ℕ).choose α.2 : ℕ) : ℝ) * 2 ^ ((l : ℕ) - α.2) ≤ 3 ^ r := by
        have h1 : (((l : ℕ).choose α.2 * 2 ^ ((l : ℕ) - α.2) : ℕ) : ℝ) ≤ ((3 ^ (l : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast binomial_power_inequality_core_map_bounds _ _
        push_cast at h1
        exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((l : ℕ).choose α.2 : ℕ) : ℝ)), abs_pow,
        abs_of_nonneg (by exact_mod_cast hx0 _ : (0 : ℝ) ≤ (x (α.1, l) : ℝ))]
      have hp : |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 2 ^ ((l : ℕ) - α.2) := pow_le_pow_left₀ (abs_nonneg _) hul _
      have hcp : (((l : ℕ).choose α.2 : ℕ) : ℝ) * |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 3 ^ r :=
        le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) hc
      exact mul_le_mul hcp (hx _) (by exact_mod_cast hx0 _) (by positivity)
    calc ∑ l : Fin (r + 1), |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)|
        ≤ ∑ _l : Fin (r + 1), 3 ^ r * q₀ := Finset.sum_le_sum fun l _ => log_height_bound l
      _ = (r + 1) * 3 ^ r * q₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem discrepancy_bound_core_map_bounds {m : ℕ} [NeZero m] (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (X : product_finite_type → ∀ α, ZMod (Q' α)) (A : product_finite_type → ∀ α, ZMod (Q α)) (h_analytic_2 : uniform_random_variable (shifted_pair X A))
    (E₁ : product_finite_type → Φ × Fin (r + 1) → ZMod m) {s q₀ : ℝ} (hq₀ : ∀ β, (Q' β : ℝ) ≤ q₀)
    (hs : ∀ β, probability_x (fun o => E₁ o β ≠ slice_by_fixed_q m (lift_vec_to_O fun o' => X o' β) o) ≤ s) (α : Φ × Fin (r + 1)) :
    probability_x (fun o => pair_reverse_or_shift v (E₁ o) α + slice_by_fixed_q m (lift_vec_to_O fun o' => A o' α) o ≠
                   slice_by_fixed_q m (lift_vec_to_O fun o' => add_int_to_zmod (A o') (apply_sieve_equidistribution v (lift (X o'))) α) o) ≤
      (r + 1) * s + (r + 1) * 3 ^ r * q₀ / Q α := by
  classical
  obtain ⟨-, hA, h_bounds_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_analytic_2
  have h_weight_drop : uniform_random_variable fun o => A o α := ((indep_pi_iff (E := fun β o => A o β)).1 hA).1 α
  set d : product_finite_type → ℤ := fun o => apply_sieve_equidistribution v (lift (X o)) α with hd
  have hI : Indep (fun o => A o α) d :=
    Indep.mono h_bounds_2.symm (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [hd, h])
  have hb : ∀ o, |(d o : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := fun o =>
    real_bound v boolean_component_weight (lift (X o)) (fun β => Int.natCast_nonneg _) (fun β => by
      have h1 : ((X o β).val : ℝ) < Q' β := by exact_mod_cast ZMod.val_lt (X o β)
      simp only [lift, Int.cast_natCast]
      linarith [hq₀ β]) α
  have hw := entropy_decomposition_determinant.probabilistic_independence_bounds.exceptional_set_degree_bound h_weight_drop hI hb
  have hrows : probability_x (fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ slice_by_fixed_q m (lift_vec_to_O fun o' => X o' (α.1, l)) o) ≤ (r + 1) * s := by
    refine (outer_measure_subadditivity_2 _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => hs (α.1, l)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  refine (modular_update_probability.measure_subadditivity_union (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ slice_by_fixed_q m (lift_vec_to_O fun o' => X o' (α.1, l)) o)
    (C := fun o => lift_vec_to_O (shift_label (fun o => A o α) d) o ≠ lift_vec_to_O (fun o => A o α) o + d o) ?_).trans
    (add_le_add hrows ?_)
  · intro o hB hC kernel_nonzero_2
    apply kernel_nonzero_2
    push Not at hB hC
    have e1 : pair_reverse_or_shift v (E₁ o) α = ((d o : ℤ) : ZMod m) := by
      rw [congr_left_core_map_bounds v α (e' := fun β => (lift (X o) β : ZMod m)) fun l => hB l (Finset.mem_univ _)]
      exact commutes_zmod_cast_core_map_bounds_3 v _ α
    rw [e1]
    change (d o : ZMod m) + ((lift_vec_to_O (fun o => A o α) o : ℤ) : ZMod m) = ((lift_vec_to_O (shift_label (fun o => A o α) d) o : ℤ) : ZMod m)
    rw [hC]
    push_cast
    ring
  · simpa [mul_div_assoc] using hw

end spectral_character_approximation.Pair
