module
public import Proofs.auxiliary_data_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open bounded_height_framework.height_bound_implications.Core NumberField

section l_function_analytic
variable {L : Type} [Field L] [NumberField L] {w : well_typed_assignment L} {q : ℕ}

theorem valuation_one_is_zero_witt_coefficient_bounds (hR : valuation_axioms_witt_coefficient_bounds) (hw : Over w q) : normalized_valuation_ratio_core_diophantine_approximation w q 1 = 0 := by
  have h := (hR L w q hw).1 1 one_ne_zero
  simpa using h

theorem valuation_inverse_negation_witt_coefficient_bounds (hR : valuation_axioms_witt_coefficient_bounds) (hw : Over w q) {y : L} (hy : y ≠ 0) :
    normalized_valuation_ratio_core_diophantine_approximation w q y⁻¹ = -normalized_valuation_ratio_core_diophantine_approximation w q y := by
  have h := (hR L w q hw).2.1 y⁻¹ y (inv_ne_zero hy) hy
  rw [inv_mul_cancel₀ hy, valuation_one_is_zero_witt_coefficient_bounds hR hw] at h
  linarith

theorem valuation_nat_pow (hR : valuation_axioms_witt_coefficient_bounds) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℕ) :
    normalized_valuation_ratio_core_diophantine_approximation w q (y ^ n) = n * normalized_valuation_ratio_core_diophantine_approximation w q y := by
  induction n with
  | zero => simp [valuation_one_is_zero_witt_coefficient_bounds hR hw]
  | succ n ih =>
    rw [pow_succ, (hR L w q hw).2.1 _ _ (pow_ne_zero n hy) hy, ih]
    push_cast
    ring

theorem valuation_int_pow (hR : valuation_axioms_witt_coefficient_bounds) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℤ) :
    normalized_valuation_ratio_core_diophantine_approximation w q (y ^ n) = n * normalized_valuation_ratio_core_diophantine_approximation w q y := by
  cases n with
  | ofNat m => simp [valuation_nat_pow hR hw hy]
  | negSucc m =>
    rw [zpow_negSucc, valuation_inverse_negation_witt_coefficient_bounds hR hw (pow_ne_zero _ hy), valuation_nat_pow hR hw hy, Int.cast_negSucc]
    push_cast
    ring

theorem valuation_quotient_subtraction_witt_coefficient_bounds (hR : valuation_axioms_witt_coefficient_bounds) (hw : Over w q) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    normalized_valuation_ratio_core_diophantine_approximation w q (y / z) = normalized_valuation_ratio_core_diophantine_approximation w q y - normalized_valuation_ratio_core_diophantine_approximation w q z := by
  rw [div_eq_mul_inv, (hR L w q hw).2.1 _ _ hy (inv_ne_zero hz), valuation_inverse_negation_witt_coefficient_bounds hR hw hz]
  ring

end l_function_analytic

open Classical in
theorem main_valuation_bound_theorem_witt_coefficient_bounds (hFI : galois_invariant_element_is_integer) (psi_maps_into_b : unit_p_adic_valuation_bound) (valuation_axioms_2 : valuation_axioms_witt_coefficient_bounds) (h_nm : integer_approximation_property_witt_coefficient_bounds_2)
    {Φ B : Type} {s A l c W D₀ integral_valuation_lift δ : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {x : Φ → L} {inv : Φ → Φ} (fr : B → Fin s → Φ) (lattice_elem_from_scalars : B → Φ) {β₀ : B} {w : well_typed_assignment L} {q : ℕ} {v E : ℤ}
    (hs : 0 < s) (hW : 0 < W) (hA : W + integral_valuation_lift ≤ A) (boolean_component_weight : v ≠ 0) (hw : Over w q)
    (hx : ∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a))
    (h_product_bound_5 : ¬ (q : ℤ) ∣ E → ∀ i, valuation_rigid_element_core_diophantine_approximation w (x (fr β₀ i))) :
    ∃ (f : index_tuple B s A) (k : ℕ), (q : ℤ) ∣ v → f.1 = β₀ ∧ k ≤ 2 * padicValInt q v ∧ f.2.1 ≠ 2 ∧
      (f.2.1 = 0 → δ < q ∧ ¬ (q : ℤ) ∣ E) ∧ (f.2.1 ≠ 0 → A < padicValInt q v ∨ (q : ℤ) ∣ E ∨ q ≤ δ) ∧
      ∀ u : ℚ, u ≠ 0 → padicValRat q u = k →
        ((∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1) ∧ w.valuation L ((v : ℚ) : L) ≤ 1 ∧
          w.valuation L (u : L) ≤ 1 ∧
          ∀ i, w.valuation L ((u : L) ^ (f.index_tuple_exponent i + f.sqrt_expression_nr) * x (inv (fr f.1 i))) ≤ 1 ∧
            w.valuation L (x (fr f.1 i) * (u : L) ^ (-f.index_tuple_exponent i)) ≤ 1) ∧
        (l : ℝ) * (normalized_valuation_ratio_core_diophantine_approximation w q (x (lattice_elem_from_scalars β₀)) - if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) -
            (D₀ + s + c + 1) * (padicValInt q v : ℝ) - (if f.2.1 = 0 then 0 else (A : ℝ)) ≤
          normalized_valuation_ratio_core_diophantine_approximation w q (x (lattice_elem_from_scalars f.1) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ f.index_tuple_weight_bound l c W)) - 1 -
            if f.2.1 = 0 then 0 else (integral_valuation_lift : ℝ) := by
  by_cases hqv : (q : ℤ) ∣ v
  swap
  · exact ⟨(β₀, 0, fun _ => ⟨0, by simp⟩), 0, fun h => absurd h hqv⟩
  obtain ⟨h1, h2, h3⟩ := valuation_axioms_2 L w q hw
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  have hinv : ∀ a, normalized_valuation_ratio_core_diophantine_approximation w q (x (inv a)) = -normalized_valuation_ratio_core_diophantine_approximation w q (x a) := by
    intro a
    have h := h2 _ _ (hx0 a) (hx0 (inv a))
    rw [(hx a).1, valuation_one_is_zero_witt_coefficient_bounds valuation_axioms_2 hw] at h
    linarith
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ a, |normalized_valuation_ratio_core_diophantine_approximation w q (x a)| ≤ padicValInt q v := fun a =>
    psi_maps_into_b L w q v (x a) (x (inv a)) hw boolean_component_weight (hx a).1 (hx a).2 (hx (inv a)).2
  have hn1 : 1 ≤ padicValInt q v := by
    have : Fact q.Prime := ⟨hw.1⟩
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 boolean_component_weight) (Int.ofNat_dvd_left.1 hqv)
  have hP0 : ((v : ℚ) : L) ≠ 0 := by exact_mod_cast boolean_component_weight
  have h_proj_orth : normalized_valuation_ratio_core_diophantine_approximation w q ((v : ℚ) : L) = padicValInt q v := by
    rw [h1 _ (by exact_mod_cast boolean_component_weight), padicValRat.of_int]
    norm_cast
  have padic_val_ge_one : (1 : ℝ) ≤ padicValInt q v := by exact_mod_cast hn1
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hsn : (padicValInt q v : ℝ) ≤ s * padicValInt q v := le_mul_of_one_le_left (by positivity) hsr
  have derivation_valuation_transfer_from_hypotheses : (c : ℝ) ≤ c * padicValInt q v := le_mul_of_one_le_right hc0 padic_val_ge_one
  have complex_sign_to_zmod2 : ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ normalized_valuation_ratio_core_diophantine_approximation w q y) := fun y hy => (h3 y hy).1
  have nonneg_l_val : (0 : ℝ) ≤ (l : ℝ) * (if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) := by
    apply mul_nonneg (Nat.cast_nonneg l)
    split_ifs <;> norm_num
  have hb : ∀ (u : ℚ) (N : ℕ), u ≠ 0 → normalized_valuation_ratio_core_diophantine_approximation w q (x (lattice_elem_from_scalars β₀) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ N)) =
      l * normalized_valuation_ratio_core_diophantine_approximation w q (x (lattice_elem_from_scalars β₀)) - (D₀ * padicValInt q v + N * padicValRat q u) := by
    intro u N hu
    have h_bound_38 : (u : L) ≠ 0 := by exact_mod_cast hu
    rw [valuation_quotient_subtraction_witt_coefficient_bounds valuation_axioms_2 hw (pow_ne_zero _ (hx0 _)) (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ h_bound_38)),
      h2 _ _ (pow_ne_zero _ hP0) (pow_ne_zero _ h_bound_38), valuation_nat_pow valuation_axioms_2 hw (hx0 _),
      valuation_nat_pow valuation_axioms_2 hw hP0, valuation_nat_pow valuation_axioms_2 hw h_bound_38, h_proj_orth, h1 u hu]
  have hPx : ∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1 := by
    intro y
    rw [complex_sign_to_zmod2 _ (mul_ne_zero hP0 (hx0 y)), h2 _ _ hP0 (hx0 y), h_proj_orth]
    linarith [(abs_le.1 (homogeneous_poly_eval_bound_galois_valuation_analytic_structure y)).1]
  have h_matrix_identity : w.valuation L ((v : ℚ) : L) ≤ 1 := by
    rw [complex_sign_to_zmod2 _ hP0, h_proj_orth]
    positivity
  by_cases h_move_eq_2 : padicValInt q v ≤ A ∧ ¬ (q : ℤ) ∣ E ∧ δ < q
  · have hint : ∀ i, ∃ m : ℤ, normalized_valuation_ratio_core_diophantine_approximation w q (x (fr β₀ i)) = m := fun i => hFI L w q _ hw (h_product_bound_5 h_move_eq_2.2.1 i)
    choose e he using hint
    have lift_zeros_mod_nilpotent : ∀ i, |e i| ≤ (padicValInt q v : ℤ) := by
      intro i
      have hb' := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (fr β₀ i)
      rw [he i] at hb'
      exact_mod_cast hb'
    have h_result_11 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (lift_zeros_mod_nilpotent i)
      have hA' := h_move_eq_2.1
      constructor <;> omega
    obtain ⟨f, hf1, w_choice_3, hfe⟩ : ∃ f : index_tuple B s A, f.2.1 = 0 ∧ f.1 = β₀ ∧ ∀ i, f.index_tuple_exponent i = e i :=
      ⟨(β₀, 0, fun i => ⟨e i, h_result_11 i⟩), rfl, rfl, fun _ => rfl⟩
    have h_sqrt_eq_zero : f.sqrt_expression_nr = 0 := by rw [index_tuple.sqrt_expression_nr, ite_eq_left hf1]
    refine ⟨f, 1, fun _ => ⟨w_choice_3, by omega, by rw [hf1]; decide, fun _ => ⟨h_move_eq_2.2.2, h_move_eq_2.2.1⟩,
      fun h => absurd hf1 h, ?_⟩⟩
    subst w_choice_3
    intro u hu hku
    have h_bound_38 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : normalized_valuation_ratio_core_diophantine_approximation w q (u : L) = 1 := by
      rw [h1 u hu, hku]
      norm_num
    refine ⟨⟨hPx, h_matrix_identity, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [complex_sign_to_zmod2 _ h_bound_38, hUo]
      norm_num
    · rw [h_sqrt_eq_zero, hfe i, complex_sign_to_zmod2 _ (mul_ne_zero (zpow_ne_zero _ h_bound_38) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ h_bound_38) (hx0 _), valuation_int_pow valuation_axioms_2 hw h_bound_38, hUo, hinv, he i]
      push_cast
      linarith
    · rw [hfe i, complex_sign_to_zmod2 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ h_bound_38)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ h_bound_38), valuation_int_pow valuation_axioms_2 hw h_bound_38, hUo, he i]
      push_cast
      linarith
    · rw [ite_eq_left hf1, ite_eq_left hf1, hb u _ hu, hku]
      by_cases hz : f.index_tuple_exponent = 0
      · have bound_monotone_exponent : f.index_tuple_weight_bound l c W = 0 := by rw [index_tuple.index_tuple_weight_bound, ite_eq_left hf1, ite_eq_left hz]
        rw [bound_monotone_exponent]
        push_cast
        linarith
      · have kernel_nonzero : ¬ ∀ i, w.valuation L (x (fr f.1 i)) = 1 := by
          intro cubic_diophantine_bound_for_helper_fn
          apply hz
          funext i
          have h0 := (h3 _ (hx0 _)).2.1 (cubic_diophantine_bound_for_helper_fn i)
          rw [he i] at h0
          rw [hfe i, Pi.zero_apply]
          exact_mod_cast h0
        have hsum : ∑ i, (f.index_tuple_exponent i).natAbs ≤ s * padicValInt q v := by
          have hle : ∀ i ∈ Finset.univ, (f.index_tuple_exponent i).natAbs ≤ padicValInt q v := fun i _ => by
            have h := lift_zeros_mod_nilpotent i
            rw [← hfe i, Int.abs_eq_natAbs] at h
            exact_mod_cast h
          simpa using Finset.sum_le_card_nsmul _ _ _ hle
        have bound_monotone_exponent : f.index_tuple_weight_bound l c W ≤ l + c + s * padicValInt q v := by
          rw [index_tuple.index_tuple_weight_bound, ite_eq_left hf1, ite_eq_right hz]
          exact (min_le_left _ _).trans (by omega)
        have h_up_le : (f.index_tuple_weight_bound l c W : ℝ) ≤ l + c + s * padicValInt q v := by exact_mod_cast bound_monotone_exponent
        rw [ite_eq_right kernel_nonzero]
        push_cast
        linarith
  · obtain ⟨k, hk⟩ : ∃ k, k = padicValInt q v / W + 1 := ⟨_, rfl⟩
    have local_witness : padicValInt q v < W * k := hk ▸ Nat.lt_mul_div_succ _ hW
    have h_mul_w_le_iterate : W * k ≤ padicValInt q v + W := by
      rw [hk, mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) W
    have transfer_prop_a : k ≤ 2 * padicValInt q v := by
      have := Nat.div_le_self (padicValInt q v) W
      omega
    have h_approx_bound_11 : ∀ i, ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ normalized_valuation_ratio_core_diophantine_approximation w q (x (fr β₀ i)) - e * k ∧
        normalized_valuation_ratio_core_diophantine_approximation w q (x (fr β₀ i)) - e * k < k :=
      fun i => h_nm _ _ _ W hW (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _) (by exact_mod_cast local_witness)
    choose e he1 e2_intertwining h_ratio_bound_3 using h_approx_bound_11
    have h_result_11 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (he1 i)
      constructor <;> omega
    obtain ⟨f, hf1, w_choice_3, hfe⟩ : ∃ f : index_tuple B s A, f.2.1 = 1 ∧ f.1 = β₀ ∧ ∀ i, f.index_tuple_exponent i = e i :=
      ⟨(β₀, 1, fun i => ⟨e i, h_result_11 i⟩), rfl, rfl, fun _ => rfl⟩
    have rational_in_zmultiples_implies_zero : f.2.1 ≠ 0 := by rw [hf1]; decide
    have h_sqrt_eq_zero : f.sqrt_expression_nr = 1 := by rw [index_tuple.sqrt_expression_nr, ite_eq_right rational_in_zmultiples_implies_zero]
    refine ⟨f, k, fun _ => ⟨w_choice_3, transfer_prop_a, by rw [hf1]; decide, fun h => absurd h rational_in_zmultiples_implies_zero, fun _ => ?_, ?_⟩⟩
    · by_contra hc
      push Not at hc
      exact h_move_eq_2 ⟨hc.1, hc.2.1, hc.2.2⟩
    subst w_choice_3
    intro u hu hku
    have h_bound_38 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : normalized_valuation_ratio_core_diophantine_approximation w q (u : L) = k := by
      rw [h1 u hu, hku]
      norm_cast
    have monic_mapped : (W : ℝ) * k ≤ padicValInt q v + W := by exact_mod_cast h_mul_w_le_iterate
    have hA' : (W : ℝ) + integral_valuation_lift ≤ A := by exact_mod_cast hA
    refine ⟨⟨hPx, h_matrix_identity, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [complex_sign_to_zmod2 _ h_bound_38, hUo]
      positivity
    · rw [h_sqrt_eq_zero, hfe i, complex_sign_to_zmod2 _ (mul_ne_zero (zpow_ne_zero _ h_bound_38) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ h_bound_38) (hx0 _), valuation_int_pow valuation_axioms_2 hw h_bound_38, hUo, hinv]
      push_cast
      linarith [h_ratio_bound_3 i]
    · rw [hfe i, complex_sign_to_zmod2 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ h_bound_38)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ h_bound_38), valuation_int_pow valuation_axioms_2 hw h_bound_38, hUo]
      push_cast
      linarith [e2_intertwining i]
    · have bound_monotone_exponent : f.index_tuple_weight_bound l c W = W := by rw [index_tuple.index_tuple_weight_bound, ite_eq_right rational_in_zmultiples_implies_zero]
      rw [ite_eq_right rational_in_zmultiples_implies_zero, ite_eq_right    rational_in_zmultiples_implies_zero, hb u _ hu, bound_monotone_exponent, hku]
      push_cast
      linarith

theorem weighted_sum_inequality_witt_coefficient_bounds {ι : Type} (Ps : Finset ι) (X R Y n g : ι → ℝ) (l D₀ c s A W H Λ T T' embed_lower_right : ℝ)
    (log_height_bound : ∀ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q ≤ R q * g q)
    (hn : ∑ q ∈ Ps, n q * g q = Λ) (hY : ∑ q ∈ Ps, Y q * g q ≤ Λ + A * embed_lower_right) (hΛ : Λ ≤ H)
    (hK : 0 ≤ D₀ + s + c + 2) (hinf : -(l * T) - D₀ * (H + 1) - H - W ≤ -T') :
    l * ((∑ q ∈ Ps, X q * g q) - T) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * embed_lower_right ≤
      (∑ q ∈ Ps, R q * g q) - T' := by
  have h := Finset.sum_le_sum log_height_bound
  have e : ∑ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q =
      l * ∑ q ∈ Ps, X q * g q - (D₀ + s + c + 1) * ∑ q ∈ Ps, n q * g q - ∑ q ∈ Ps, Y q * g q := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, hn] at h
  have hm := mul_le_mul_of_nonneg_left hΛ hK
  linarith

theorem module_condition_prop : main_chain_implication_witt_coefficient_bounds := by
  intro hFI psi_maps_into_b valuation_axioms_2 h_nm h_mul_vec_zero hCF destructured_hyp
  unfold flat_index_bound_existence
  intro Φ B _ s A l c W D₀ integral_valuation_lift δ L _ _ _ x inv fr lattice_elem_from_scalars w β τ βi v E H hs hW hA boolean_component_weight hE h_bounded_growth hx hwq
  classical
  have ring_equiv_mul_div_identity : 0 ≤ negation_vector v := Real.log_nonneg (le_max_left _ _)
  have hH : 0 ≤ H := ring_equiv_mul_div_identity.trans h_bounded_growth
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  obtain ⟨index_embedding_x, h_equiv_component, equiv_via_e6, h_u, h_rho_in_i, obtain_late, h_obtain_elem, heI, h_deriv_intbl, obtain_component_5, smul_is_unit_submodule, alg_indep_c, h_sum_degree_bound⟩ :=
    destructured_hyp Φ s W D₀ l L x inv (fr βi) (lattice_elem_from_scalars βi) τ H hW hH fun a => ⟨(hx a).1, (hx a).2.2⟩
  have h_equiv_in_interval : ∀ i, equiv_via_e6 i ∈ Set.Icc (-(A : ℤ)) A := by
    intro i
    have := abs_le.1 (heI i)
    constructor <;> omega
  obtain ⟨proper_subgroup_existence, h_subgroup_exists, h_index_exponent, h_index_tuple_eq⟩ : ∃ proper_subgroup_existence : index_tuple B s A, proper_subgroup_existence.1 = βi ∧ proper_subgroup_existence.2.1 = 2 ∧ ∀ i, proper_subgroup_existence.index_tuple_exponent i = equiv_via_e6 i :=
    ⟨(βi, 2, fun i => ⟨equiv_via_e6 i, h_equiv_in_interval i⟩), rfl, rfl, fun _ => rfl⟩
  have f_ne_zero_x : proper_subgroup_existence.2.1 ≠ 0 := by rw [h_index_exponent]; decide
  have key := fun q : Nat.Primes => main_valuation_bound_theorem_witt_coefficient_bounds hFI psi_maps_into_b valuation_axioms_2 h_nm (l := l) (c := c) (D₀ := D₀)
    (δ := δ) fr lattice_elem_from_scalars hs hW hA boolean_component_weight (hwq q).1 (fun a => ⟨(hx a).1, (hx a).2.1⟩) (hwq q).2
  choose cls real_inner_product_compatibility aeval_gen_zero using key
  obtain ⟨Ps, units_map_matrix, hPs, hsum, hum, complex_sign_to_zmod2⟩ :=
    h_mul_vec_zero (index_tuple B s A) v cls real_inner_product_compatibility boolean_component_weight fun q hq => (aeval_gen_zero q hq).2.1
  obtain ⟨U, h_unity, hUo⟩ : ∃ U : index_tuple B s A → ℚ, U proper_subgroup_existence = index_embedding_x ∧ ∀ f, f ≠ proper_subgroup_existence → U f = units_map_matrix f :=
    ⟨fun f => if f = proper_subgroup_existence then index_embedding_x else units_map_matrix f, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  obtain ⟨P, h_prop_2, h_proj_orth⟩ : ∃ P : index_tuple B s A → ℚ, P proper_subgroup_existence = h_equiv_component ∧ ∀ f, f ≠ proper_subgroup_existence → P f = v :=
    ⟨fun f => if f = proper_subgroup_existence then h_equiv_component else v, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  have kernel_nonzero : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → cls q ≠ proper_subgroup_existence := fun q hq h =>
    (aeval_gen_zero q hq).2.2.1 (by rw [h]; exact h_index_exponent)
  have hloc : ∀ q ∈ Ps, _ := fun q hq => ((aeval_gen_zero q ((hPs q).1 hq)).2.2.2.2.2 (units_map_matrix (cls q))
    (by exact_mod_cast (hum (cls q)).1.ne') (by rw [padicValRat.of_nat, complex_sign_to_zmod2 q hq]))
  refine ⟨fun n => cond n.2 (P n.1) (U n.1), Ps, cls, proper_subgroup_existence, ?_⟩
  dsimp only [Bool.cond_true, Bool.cond_false]
  refine ⟨?_, hPs, ?_, ?_, ?_⟩
  · rintro ⟨f, _ | _⟩
    · simp only [Bool.cond_false]
      by_cases hf : f = proper_subgroup_existence
      · rw [hf, h_unity]
        exact ⟨h_u, obtain_late⟩
      · rw [hUo f hf]
        have h1 : 1 ≤ units_map_matrix f := (hum f).1
        have h_approx_bound_12 : Height.logHeight₁ ((units_map_matrix f : ℕ) : ℚ) = Real.log (units_map_matrix f) := by
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_eq_left h1]
        refine ⟨by exact_mod_cast (hum f).1.ne', ?_⟩
        rw [h_approx_bound_12]
        linarith [(hum f).2]
    · simp only [Bool.cond_true]
      by_cases hf : f = proper_subgroup_existence
      · rw [hf, h_prop_2]
        exact ⟨h_rho_in_i, h_obtain_elem⟩
      · rw [h_proj_orth f hf]
        have h_approx_bound_12 : Height.logHeight₁ ((v : ℤ) : ℚ) = negation_vector v := by
          show _ = Real.log (max 1 |(v : ℝ)|)
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_comm]
        refine ⟨by exact_mod_cast boolean_component_weight, ?_⟩
        rw [h_approx_bound_12]
        linarith
  · intro q hq
    have hqv := (hPs q).1 hq
    rw [hUo _ (kernel_nonzero q hqv), h_proj_orth _ (kernel_nonzero q hqv)]
    exact ⟨(aeval_gen_zero q hqv).1, (hloc q hq).1, (aeval_gen_zero q hqv).2.2.2.1⟩
  · rw [h_unity, h_prop_2, h_subgroup_exists]
    refine ⟨h_deriv_intbl, obtain_component_5, smul_is_unit_submodule, fun i => ?_⟩
    have h_sqrt_expr_eq_one : proper_subgroup_existence.sqrt_expression_nr = 1 := by rw [index_tuple.sqrt_expression_nr, ite_eq_right f_ne_zero_x]
    rw [h_index_tuple_eq i, h_sqrt_expr_eq_one, Nat.cast_one]
    exact alg_indep_c i
  · rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
    swap
    · intro q hq
      by_contra neg_j_tau_product
      apply hq
      have hqv : ¬ ((q : ℕ) : ℤ) ∣ v := fun h => neg_j_tau_product ((hPs q).2 h)
      have hR := valuation_axioms_2 L (w q) q (hwq q).1
      have h0 : ∀ a, normalized_valuation_ratio_core_diophantine_approximation (w q) q (x a) = 0 := fun a => by
        have hb := psi_maps_into_b L (w q) q v (x a) (x (inv a)) (hwq q).1 boolean_component_weight (hx a).1 (hx a).2.1 (hx (inv a)).2.1
        rw [padicValInt.eq_zero_of_not_dvd hqv] at hb
        simpa using hb
      have h1 : ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 := fun i =>
        ((hR.2.2 _ (hx0 _)).2).2 (h0 _)
      simp [h0, h1]
    have h_weight_bound_10 : proper_subgroup_existence.index_tuple_weight_bound l c W = W := by rw [index_tuple.index_tuple_weight_bound, ite_eq_right f_ne_zero_x]
    rw [h_unity, h_prop_2, h_subgroup_exists, h_weight_bound_10]
    refine weighted_sum_inequality_witt_coefficient_bounds Ps _ _ (fun q => if (cls q).2.1 = 0 then 0 else (A : ℝ))
      (fun q => (padicValInt q v : ℝ)) _ _ _ _ _ _ _ _ _ _ _ _ ?_ hsum ?_ h_bounded_growth ?_ h_sum_degree_bound
    · intro q hq
      have hqv := (hPs q).1 hq
      rw [hUo _ (kernel_nonzero q hqv), h_proj_orth _ (kernel_nonzero q hqv)]
      exact mul_le_mul_of_nonneg_right (hloc q hq).2
        (Real.log_nonneg (by exact_mod_cast q.2.one_lt.le))
    · have h_poly_coeff_nonneg : 0 < A := by omega
      have h_basis_ext := hCF v E A δ (Ps.filter fun q => (cls q).2.1 ≠ 0) boolean_component_weight hE h_poly_coeff_nonneg (by
        intro q hq
        rw [Finset.mem_filter]    at hq
        exact (aeval_gen_zero q ((hPs q).1 hq.1)).2.2.2.2.1 hq.2)
      have e : ∑ q ∈ Ps, (if (cls q).2.1 = 0 then 0 else (A : ℝ)) * Real.log (q : ℕ) =
          A * ∑ q ∈ Ps.filter fun q => (cls q).2.1 ≠ 0, Real.log (q : ℕ) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : (cls q).2.1 = 0 <;> simp [h]
      rw [e]
      have h_twenty_over_r_lt_a : (0 : ℝ) < A := by exact_mod_cast h_poly_coeff_nonneg
      have h_a_ne_zero : (A : ℝ) ≠ 0 := h_twenty_over_r_lt_a.ne'
      have log_height_division_bound : (A : ℝ) * (negation_vector v / A) = negation_vector v := by field_simp
      have hm := mul_le_mul_of_nonneg_left h_basis_ext h_twenty_over_r_lt_a.le
      rw [mul_add, mul_add, log_height_division_bound] at hm
      linarith
    · positivity

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
