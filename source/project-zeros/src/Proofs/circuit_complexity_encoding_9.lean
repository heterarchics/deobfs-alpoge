module
public import Proofs.power_bound_arithmetic_lemmas
public import Proofs.augmented_filter_family

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.sub_base_case

def encoding_exists {ι κ : Type} (quadruple_with_auxiliary_type : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → valuation_and_derivative_properties, expressible_by_small_circuit_val s Φ ∧ ∀ x, quadruple_with_auxiliary_type x → ∀ b, Φ (Sum.elim x b) = of_submodule (b = g x)

variable {ι κ μ : Type} {quadruple_with_auxiliary_type : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma expressible_with_equality_constraint.on (h : expressible_with_equality_constraint s a) : encoding_exists quadruple_with_auxiliary_type s a := by
  exact ⟨_, h, fun _ _ _ => rfl⟩

lemma encoding_exists.le {a' : (ι → F) → κ → F} (h : encoding_exists quadruple_with_auxiliary_type s a) (hs : s ≤ s') (e : ∀ x, quadruple_with_auxiliary_type x → a' x = a x) :
    encoding_exists quadruple_with_auxiliary_type s' a' := by
  obtain ⟨Φ, hΦ, he⟩ := h
  exact ⟨Φ, degree_monotone_circuit_complexity_encoding hΦ hs, fun x hx b => by rw [he x hx, e x hx]⟩

lemma encoding_exists.ext (h : encoding_exists quadruple_with_auxiliary_type s a) {Ψ : (κ ⊕ μ → F) → valuation_and_derivative_properties} (h' : expressible_by_small_circuit_val s' Ψ)
    (e : ∀ x, quadruple_with_auxiliary_type x → ∀ b, Ψ (Sum.elim (a x) b) = of_submodule (b = g x)) :
    encoding_exists quadruple_with_auxiliary_type (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  refine ⟨fun y => Φ (fun i => y (Sum.map id Sum.inl i)) * Ψ (fun j => y (.inr j)),
    expressible_by_small_circuit.mul (reindex_preserves_measure hΦ _) (reindex_preserves_measure h' _), fun x hx c => ?_⟩
  have h1 : (fun i => Sum.elim x c (Sum.map id Sum.inl i)) = Sum.elim x fun k => c (.inl k) := by
    funext i; cases i <;> rfl
  have hc : c = Sum.elim (fun k => c (.inl k)) fun m => c (.inr m) := (Sum.elim_comp_inl_inr c).symm
  simp only [h1, he x hx]
  by_cases h2 : (fun k => c (.inl k)) = a x
  · rw [positive_eq_one h2, one_mul]
    conv_lhs => rw [show (fun j => Sum.elim x c (Sum.inr j)) = c from rfl, hc, h2, e x hx]
    conv_rhs => rw [hc, h2]
    exact prop_to_field_indicator_iff ⟨fun h => by rw [h], fun h => funext fun m => congrFun h (.inr m)⟩
  · rw [negative_eq_zero h2, zero_mul, negative_eq_zero]
    rintro rfl; exact h2 rfl

lemma encoding_exists.compose_with_function (h : encoding_exists quadruple_with_auxiliary_type s a) {f : (κ → F) → μ → F} (h' : expressible_with_equality_constraint s' f) (e : ∀ x, quadruple_with_auxiliary_type x → g x = f (a x)) :
    encoding_exists quadruple_with_auxiliary_type (s + s') fun x => Sum.elim (a x) (g x) := by
  exact h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma encoding_exists.proj [Fintype κ] [Fintype μ] (h : encoding_exists quadruple_with_auxiliary_type s a) (r : μ → κ) :
    encoding_exists quadruple_with_auxiliary_type (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := measurable_sum_elim (B := κ) (expressible_by_small_circuit.mul (reindex_preserves_measure hΦ (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr))
    (equality_indicator_bound (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun z k => z (.inr (r k)))
      (fun _ => depends_on_single_coord.block_to_move _) (fun _ => depends_on_single_coord.block_to_move _)))
  refine ⟨_, H, fun x hx c => ?_⟩
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (indicator_delta_right (a x) fun b => (of_submodule (c = fun k => b (r k)) : valuation_and_derivative_properties))
  have h1 : (fun i => Sum.elim (Sum.elim x c) b (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
      Sum.elim x b := by funext i; cases i <;> rfl
  simp only [h1, he x hx b]; rfl

lemma encoding_exists.key_value_decomposition {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : encoding_exists quadruple_with_auxiliary_type s a)
    (real_inner_product_compatibility : (κ → F) → Q → K → F) (determinant_nat_abs : (κ → F) → D → K → F) (prime_divisor_valuation_one : (κ → F) → D → V → F)
    (lq : ∀ j k, depends_on_single_coord (real_inner_product_compatibility · j k)) (ld : ∀ j k, depends_on_single_coord (determinant_nat_abs · j k)) (lv : ∀ j k, depends_on_single_coord (prime_divisor_valuation_one · j k))
    {key : Z → K → F} (v_le_bound_expr : key.Injective) (val : (ι → F) → Z → V → F) (int_matrix_to_rat_bilinear_form_shift_operator : (ι → F) → Q → Z)
    (level_c_preservation : (ι → F) → D → Z) (e1 : ∀ x, quadruple_with_auxiliary_type x → ∀ j, real_inner_product_compatibility (a x) j = key (int_matrix_to_rat_bilinear_form_shift_operator x j))
    (e2 : ∀ x, quadruple_with_auxiliary_type x → ∀ j, determinant_nat_abs (a x) j = key (level_c_preservation x j) ∧ prime_divisor_valuation_one (a x) j = val x (level_c_preservation x j))
    (eval_rename_sum_inr_eq_aeval_map : ∀ x, quadruple_with_auxiliary_type x → ∀ j, ∃ d, level_c_preservation x d = int_matrix_to_rat_bilinear_form_shift_operator x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    encoding_exists quadruple_with_auxiliary_type (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (int_matrix_to_rat_bilinear_form_shift_operator x p.1) p.2 := by
  classical
  refine h.ext (Ψ := fun y => of_submodule (∀ j j' : Q ⊕ D,
      Sum.elim (real_inner_product_compatibility fun i => y (.inl i)) (determinant_nat_abs fun i => y (.inl i)) j =
        Sum.elim (real_inner_product_compatibility fun i => y (.inl i)) (determinant_nat_abs fun i => y (.inl i)) j' →
      Sum.elim (fun (pair_element : Q) v => y (.inr (pair_element, v))) (prime_divisor_valuation_one fun i => y (.inl i)) j =
        Sum.elim (fun (pair_element : Q) v => y (.inr (pair_element, v))) (prime_divisor_valuation_one fun i => y (.inl i)) j')) ?_ ?_
  · refine degree_monotone_circuit_complexity_encoding (tag_value_consistency_decidable_in_bounded_steps _ (Q ⊕ D) K V σ _ _ (by rw [Fintype.card_sum]; omega) ?_ ?_) ?_
    · rintro (j | j) k
      · exact (lq j k).reindex_2 _
      · exact (ld j k).reindex_2 _
    · rintro (j | j) k
      · exact depends_on_single_coord.block_to_move _
      · exact (lv j k).reindex_2 _
    · rw [Fintype.card_sum]
      calc 1000 * (card Q + card D) * (card K + card V + 1) * (σ + 1) ^ 2
          ≤ q * N * q * q ^ 2 := by gcongr
        _ = N * q ^ 4 := by ring
  · intro x hx b
    have hz : ∀ j : Q ⊕ D, Sum.elim (real_inner_product_compatibility (a x)) (determinant_nat_abs (a x)) j = key (Sum.elim (int_matrix_to_rat_bilinear_form_shift_operator x) (level_c_preservation x) j) := by
      rintro (j | j)
      · exact e1 x hx j
      · exact (e2 x hx j).1
    apply prop_to_field_indicator_iff
    simp only [Sum.elim_inl, Sum.elim_inr, hz, v_le_bound_expr.eq_iff]
    constructor
    · intro H
      funext ⟨j, v⟩
      obtain ⟨d, hd⟩ := eval_rename_sum_inr_eq_aeval_map x hx j
      have := congrFun (H (.inl j) (.inr d) (by simp [hd])) v
      simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx d).2] at this
      rw [this, hd]
    · rintro rfl (j | j) (j' | j') j_eq_j_prime <;>
        simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx _).2] at j_eq_j_prime ⊢ <;> rw [j_eq_j_prime]

lemma encoding_exists.matrix_row_entry [Fintype μ] (h : encoding_exists quadruple_with_auxiliary_type s g) (hG : expressible_with_equality_constraint s' fun x (_ : Unit) => of_submodule (quadruple_with_auxiliary_type x)) :
    expressible_with_equality_constraint (1 + (s' + (10 * s + 10 * card μ))) fun x k => of_submodule (quadruple_with_auxiliary_type x) * g x k := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := expressible_with_equality_constraint.use (hG.reindex_2 (Sum.inl : ι → ι ⊕ μ))
    (ite_complexity_bound_circuit_complexity_encoding (b := fun z : (ι ⊕ μ) ⊕ Unit → F => z (.inr ())) (depends_on_single_coord.block_to_move _) (reindex_preserves_measure hΦ Sum.inl)
      (equality_indicator_bound (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun _ _ => 0) (fun _ => depends_on_single_coord.block_to_move _)
        (fun _ => depends_on_single_coord.const _)))
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding H (by simp)) fun y => ?_
  have hy : y = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := (Sum.elim_comp_inl_inr y).symm
  by_cases hg : quadruple_with_auxiliary_type fun i => y (.inl i)
  · simp only [Sum.elim_inr, Sum.elim_inl, positive_eq_one hg, ↓reduceIte, one_mul]
    conv_rhs => rw [hy]
    rw [he _ hg]
  · simp only [Sum.elim_inr, Sum.elim_inl, negative_eq_zero hg, zero_mul]
    rfl

lemma expressible_with_equality_constraint.threshold_comparison {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, depends_on_single_coord (act · j))
    (left_kernel_of_one_minus_eps : card J < 2 ^ w) : expressible_with_equality_constraint (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => of_submodule (wt (act x) ≤ n) := by
  have hct : ∀ x t, product_bound_theta_110 (act x · = 1) t < 2 ^ w := fun x t =>
    (Finset.card_le_univ _).trans_lt (by simpa using left_kernel_of_one_minus_eps)
  have hwt : ∀ x, wt (act x) ≤ card J := fun x => (Finset.card_le_univ _).trans (by simp)
  have H := sum_elimination_measure (B := Fin (card J + 1) × Fin w)
    (p := fun z : (ι ⊕ Unit) ⊕ (Fin (card J + 1) × Fin w) → F => (∀ t, fin_function_fin_equiv_combinatorics (fun i => z (.inr (t, i))) = product_bound_theta_110 (act (fun i => z (.inl (.inl i))) · = 1) t) ∧
      (z (.inl (.inr ())) = 1 ↔ fin_function_fin_equiv_combinatorics (fun i => z (.inr (Fin.last _, i))) < fin_function_fin_equiv_combinatorics (inv_fun_decode w (min n (card J))) ∨
        fin_function_fin_equiv_combinatorics (fun i => z (.inr (Fin.last _, i))) = fin_function_fin_equiv_combinatorics (inv_fun_decode w (min n (card J))) ∧ (1 : F) = 1))
    (conjunction_measure_additive (field_element_count_encoding (fun j => (ha j).reindex_2 _) fun _ _ => depends_on_single_coord.block_to_move _)
      (h_sum_indicator_eq.vector_comparison_complexity w (fun _ => depends_on_single_coord.block_to_move _) (fun _ => depends_on_single_coord.const _) (depends_on_single_coord.const _) (depends_on_single_coord.block_to_move _)))
    (fun (y : ι ⊕ Unit → F) sc_inv_lam_pow_c => inv_fun_decode w (product_bound_theta_110 (act (fun i => y (.inl i)) · = 1) sc_inv_lam_pow_c.1) sc_inv_lam_pow_c.2)
    (q := fun y : ι ⊕ Unit → F => (fun k => y (.inr k)) = fun _ => of_submodule (wt (act fun i => y (.inl i)) ≤ n)) ?_
  · refine degree_monotone_circuit_complexity_encoding H ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · intro y b
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hb : (∀ t, fin_function_fin_equiv_combinatorics (fun i => b (t, i)) = product_bound_theta_110 (act (fun i => y (.inl i)) · = 1) t) ↔
        b = fun sc_inv_lam_pow_c => inv_fun_decode w (product_bound_theta_110 (act (fun i => y (.inl i)) · = 1) sc_inv_lam_pow_c.1) sc_inv_lam_pow_c.2 := by
      constructor
      · intro H; funext ⟨t, i⟩; rw [← encode_injective_circuit_complexity_encoding_4 (H t)]
      · rintro rfl t; exact binary_inverse_left (hct (fun i => y (.inl i)) t)
    rw [← hb]
    refine and_congr_right fun H => ?_
    have hl : fin_function_fin_equiv_combinatorics (fun i => b (Fin.last _, i)) = wt (act fun i => y (.inl i)) := by
      rw [H, Fin.val_last, count_predicate_full_range]; unfold wt; convert rfl
    have key : wt (act fun i => y (.inl i)) < min n (card J) ∨ wt (act fun i => y (.inl i)) = min n (card J) ↔
        wt (act fun i => y (.inl i)) ≤ n := by have := hwt (fun i => y (.inl i)); omega
    simp only [hl, binary_inverse_left ((min_le_right _ _).trans_lt left_kernel_of_one_minus_eps), and_true, key]
    constructor
    · intro h2; funext u; cases u
      by_cases hp : wt (act fun i => y (.inl i)) ≤ n
      · rw [positive_eq_one hp]; exact h2.mpr hp
      · rw [negative_eq_zero hp]
        rcases binary_field_element_circuit_complexity_encoding_3 (y (.inr ())) with h0 | h0
        · exact h0
        · exact absurd (h2.mp h0) hp
    · intro h2
      rw [show y (.inr ()) = _ from congrFun h2 (), indicator_prop_eq_one_iff]

lemma expressible_with_equality_constraint.support_restriction_x [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    expressible_with_equality_constraint (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      of_submodule ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds σ approximation_step_frobenius_approximation_convergence fun r => x (e r)) := by
  classical
  let field_access : Fin k × Bool → Type := fun valuation_discriminant_bound_in_char_zero => {r : R // approximation_step_frobenius_approximation_convergence r = some (i₀ + valuation_discriminant_bound_in_char_zero.1, valuation_discriminant_bound_in_char_zero.2)}
  have hR : ∑ valuation_discriminant_bound_in_char_zero, card (field_access valuation_discriminant_bound_in_char_zero) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, hr⟩ ⟨⟨j', b'⟩, r', hr'⟩ (h : r = r')
    subst h
    rw [hr] at hr'
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_left_cancel_iff] at hr'
    obtain ⟨h1, rfl⟩ := hr'
    obtain rfl : j = j' := Fin.ext h1
    rfl
  have card_le_embedding : card R ≤ card ι := Fintype.card_le_of_embedding e
  have h1 : expressible_with_equality_constraint (∑ valuation_discriminant_bound_in_char_zero, 20 * (card (field_access valuation_discriminant_bound_in_char_zero) + 1) * (w + 1))
      fun x (valuation_discriminant_bound_in_char_zero : Fin k × Bool) => of_submodule (wt (fun r : field_access valuation_discriminant_bound_in_char_zero => x (e r.1)) ≤ σ) := by
    refine measurable_congr_circuit_complexity_encoding (expressible_by_small_circuit.prod_complexity fun valuation_discriminant_bound_in_char_zero => reindex_preserves_measure (expressible_with_equality_constraint.threshold_comparison (J := field_access valuation_discriminant_bound_in_char_zero) σ (act := fun x r => x (e r.1))
      (fun _ => depends_on_single_coord.block_to_move _) ((Fintype.card_subtype_le _).trans_lt (by omega)))
        (Sum.elim Sum.inl fun _ => Sum.inr valuation_discriminant_bound_in_char_zero)) fun y => ?_
    rw [indicator_prod_eq_forall]
    exact prop_to_field_indicator_iff ⟨fun h valuation_discriminant_bound_in_char_zero => funext fun _ => congrFun h valuation_discriminant_bound_in_char_zero, fun h => funext fun valuation_discriminant_bound_in_char_zero => congrFun (h valuation_discriminant_bound_in_char_zero) ()⟩
  let act' : (ι ⊕ (Fin k × Bool) → F) → ι ⊕ (Fin k × Bool) → F := fun z =>
    Sum.elim (fun p => if ∃ r, e r = p then 0 else z (.inl p)) fun valuation_discriminant_bound_in_char_zero => 1 + z (.inr valuation_discriminant_bound_in_char_zero)
  have h2 := expressible_with_equality_constraint.threshold_comparison 0 (act := act') (w := w) (by
      rintro (p | valuation_discriminant_bound_in_char_zero)
      · exact (depends_on_single_coord.block_to_move (Sum.inl p)).map fun v => if ∃ r, e r = p then 0 else v
      · exact (depends_on_single_coord.block_to_move (Sum.inr valuation_discriminant_bound_in_char_zero)).map (1 + ·))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega)
  have H := expressible_with_equality_constraint.use (h1.reindex_2 (Sum.inl : ι → ι ⊕ Unit)) (reindex_preserves_measure h2
    (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr) fun _ => Sum.inl (Sum.inr ())))
  have fiber_count_indexed : ∀ (κ : R → F) (valuation_discriminant_bound_in_char_zero : Fin k × Bool),
      min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence κ (i₀ + valuation_discriminant_bound_in_char_zero.1, valuation_discriminant_bound_in_char_zero.2) = wt (fun r : field_access valuation_discriminant_bound_in_char_zero => κ r.1) := by
    intro κ valuation_discriminant_bound_in_char_zero
    unfold min_as_double_indicator_sum wt
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext r; simp [and_comm]
  have wt_nonneg : ∀ {J : Type} [Fintype J] (a : J → F), wt a ≤ 0 ↔ ∀ j, a j ≠ 1 := by
    intro J _ a; unfold wt; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have height_zero_one_bound_2 : ∀ P : Prop, ¬ (1 + (of_submodule P : F) = 1) ↔ P := by
    intro P; by_cases hP : P
    · rw [positive_eq_one hP]; simp only [hP, iff_true]; decide
    · rw [negative_eq_zero hP]; simp only [hP, iff_false, not_not]; decide
  have key : ∀ x : ι → F, wt (act' (Sum.elim x fun valuation_discriminant_bound_in_char_zero => of_submodule (wt (fun r : field_access valuation_discriminant_bound_in_char_zero => x (e r.1)) ≤ σ))) ≤ 0 ↔
      ((∀ p, (¬∃ r, e r = p) → x p = 0) ∧ bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds σ approximation_step_frobenius_approximation_convergence fun r => x (e r)) := by
    intro x
    rw [wt_nonneg, Sum.forall]
    simp only [act', Sum.elim_inl, Sum.elim_inr, height_zero_one_bound_2]
    refine and_congr (forall_congr' fun p => ?_) ?_
    · by_cases hp : ∃ r, e r = p
      · simp [hp]
      · rcases binary_field_element_circuit_complexity_encoding_3 (x p) with h | h <;> simp [hp, h]
    · unfold bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds
      constructor
      · rintro H ⟨m, b⟩
        by_cases hm : i₀ ≤ m ∧ m < i₀ + k
        · obtain ⟨j, rfl⟩ : ∃ j, m = i₀ + j := ⟨m - i₀, by omega⟩
          exact (fiber_count_indexed (fun r => x (e r)) (⟨j, by omega⟩, b)).trans_le (H _)
        · refine le_of_eq_of_le ?_ (Nat.zero_le σ)
          unfold min_as_double_indicator_sum; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro r - ⟨hr, -⟩; exact hm (hl r _ hr)
      · intro H valuation_discriminant_bound_in_char_zero; exact (fiber_count_indexed (fun r => x (e r)) valuation_discriminant_bound_in_char_zero).symm.trans_le (H _)
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding H ?_) fun y => ?_
  · have hs : ∑ valuation_discriminant_bound_in_char_zero, 20 * (card (field_access valuation_discriminant_bound_in_char_zero) + 1) * (w + 1) = 20 * (∑ valuation_discriminant_bound_in_char_zero, card (field_access valuation_discriminant_bound_in_char_zero) + 2 * k) * (w + 1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]; ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hs]
    nlinarith [Nat.mul_le_mul_right (w + 1) (hR.trans card_le_embedding), Nat.le_mul_of_pos_right k (Nat.succ_pos w)]
  · apply prop_to_field_indicator_iff
    simp only [funext_iff, forall_const, Sum.elim_inr, Sum.elim_inl]
    have hz : (fun i => Sum.elim y (fun valuation_discriminant_bound_in_char_zero => of_submodule ((wt fun r : field_access valuation_discriminant_bound_in_char_zero => y (Sum.inl (e r.1))) ≤ σ))
        (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
        Sum.elim (fun i => y (.inl i)) fun valuation_discriminant_bound_in_char_zero => of_submodule ((wt fun r : field_access valuation_discriminant_bound_in_char_zero => y (Sum.inl (e r.1))) ≤ σ) := by
      funext i; cases i <;> rfl
    rw [hz, prop_to_field_indicator_iff (key _)]
    exact ⟨fun h => h (), fun h _ => h⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding
