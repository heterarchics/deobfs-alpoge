import Proofs.delta_integrality
import Proofs.dvr_derivation_uniformizer
set_option autoImplicit false

namespace transcendence_main_conjectures.derivation_valuation_weierstrass.W
open derivation_approximation_framework reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Set MvPolynomial
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K}

omit [Fintype σ] in
theorem prop_holds_by_partial_derivatives {p : MvPolynomial σ k → Prop} (S : Set σ) (c : ∀ c ≠ 0, p (C c)) (d : ∀ P, ∀ j ∈ S, p (pderiv j P) → p P)
    (P : MvPolynomial σ k) (n : P ≠ 0) (s : ∀ j ∈ P.vars, j ∈ S) : p P := by
  induction e : P.totalDegree using Nat.strong_induction_on generalizing P with | _ r ih => ?_
  by_cases h : ∃ m ∈ P.support, m ≠ 0
  swap
  · have q : P = C (P.coeff 0) := MvPolynomial.ext _ _ fun m => by
      rw [coeff_C]
      split_ifs with z
      · rw [z]
      · exact by_contra fun t => h ⟨m, mem_support_iff.2 t, Ne.symm z⟩
    rw [q] at n ⊢
    exact c _ fun z => n (by rw [z, map_zero])
  obtain ⟨m, hm, z⟩ := h
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 z
  have sp : ∀ m ∈ (pderiv j P).support, m + Finsupp.single j 1 ∈ P.support := fun m q =>
    mem_support_iff.2 (left_ne_zero_of_mul ((coeff_pderiv P m).symm.trans_ne (mem_support_iff.1 q)))
  have n' : pderiv j P ≠ 0 := ne_zero_iff.2 ⟨m - Finsupp.single j 1, by
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hj)]
    exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _)⟩
  refine d P j (s j ((mem_vars_iff_mem_support j).2 ⟨m, hm, hj⟩)) (ih _ ?_ _ n' (fun l q => ?_) rfl)
  · obtain ⟨a, ha, q⟩ := (pderiv j P).support.exists_mem_eq_sup (support_nonempty.2 n') fun s => s.sum fun _ e => e
    have := le_totalDegree (sp a ha)
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, ← q, e] at this
    exact this
  · obtain ⟨a, ha, q⟩ := (mem_vars_iff_mem_support l).1 q
    refine s l ((mem_vars_iff_mem_support l).2 ⟨_, sp a ha, Finsupp.mem_support_iff.2 ?_⟩)
    have := Finsupp.mem_support_iff.1 q
    rw [Finsupp.add_apply]
    omega

omit [CharZero k] in
theorem derivation_eval_update (D : σ → Derivation k K K) (y : σ → K) (j : σ) (P : MvPolynomial σ k) :
    wronskian_det_derivation_valuation_bounds_6 D (Function.update y j (aeval y P)) = aeval y (pderiv j P) * wronskian_det_derivation_valuation_bounds_6 D y := by
  rw [wronskian_det_derivation_valuation_bounds_6, wronskian_det_derivation_valuation_bounds_6, ← smul_eq_mul, ← Matrix.det_updateCol_sum _ j fun l => aeval y (pderiv l P)]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  by_cases h : b = j
  · subst h
    simp [dvr_derivation_integrality.chain_property]
  · simp [h]

omit [CharZero k] in
theorem card_le_pow_self (o : Over k O) {c : k} (n : c ≠ 0) : O.valuation (algebraMap k K c) = 1 :=
  ((O.valuation_le_one_iff _).2 (o c)).antisymm (by
    have := (O.valuation_le_one_iff _).2 (o c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 n)))] at this)

theorem valuation_of_nonzero_nat_derivation_valuation_weierstrass (o : Over k O) {e : ℕ} (n : e ≠ 0) : O.valuation (e : K) = 1 := by
  rw [← map_natCast (algebraMap k K)]
  exact card_le_pow_self o (Nat.cast_ne_zero.2 n)

theorem derivation_valuation_bound_or_decomposition (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (shift_deriv : derivation_vanishing_on_adjoin_derivation_approximation_framework) {z : σ → K} {D : σ → Derivation k K K} (f : tangent_space_structure z D) {v h : σ → K} {i : σ} {N : ℕ}
    (d : transcendence_basis_special_element k O v i) (u : uniform_random_variable O (v i)) (hh : ∀ j, h j ∈ O ∧ O.valuation (v i) ^ N ≤ O.valuation (h j)) :
    O.valuation (wronskian_det_derivation_valuation_bounds_6 D h) ≤ O.valuation (wronskian_det_derivation_valuation_bounds_6 D v * ∏ j, h j) ∨
      ∃ (i₀ : σ) (y : σ → K), transcendence_basis_special_element k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, ∃ p ≤ N, ∃ q ≤ N, y j = h j ^ p / h i₀ ^ q := by
  obtain ⟨-, E, lift_to_zmod_p_pow, e, derivation_value_valuation_bound⟩ := delta_integrality_discriminant.full_closure_structure_instance lifted_char_poly_eval shift_deriv f d u
  obtain ⟨⟨-, o⟩, -, -, -, log_cubed_bound, -⟩ := valuation_extension_property_instance k K f.fg σ O v i d
  choose a ε e1 e2 using fun j => delta_integrality_discriminant.dvr_valuation_power_of_uniformizer u N (h j) (hh j).2 ((O.valuation_le_one_iff _).2 (hh j).1)
  have p0 : 0 < O.valuation (v i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 u.1)
  have eval_two_hom_construction : ∀ j, O.valuation (h j) = O.valuation (v i) ^ a j := fun j => by rw [e2 j, map_mul, map_pow, e1, mul_one]
  have linear_factor_bound_expression_positivity : ∀ j, a j ≤ N := fun j => (pow_le_pow_iff_right_of_lt_one₀ p0 u.2.1).1 ((hh j).2.trans_eq (eval_two_hom_construction j))
  have h0 : ∀ j, h j ≠ 0 := fun j => (Valuation.ne_zero_iff O.valuation).1 ((eval_two_hom_construction j).trans_ne (pow_pos p0 _).ne')
  rw [e h, map_mul, map_mul]
  refine or_iff_not_imp_left.2 fun n => ?_
  replace n : ¬ O.valuation (wronskian_det_derivation_valuation_bounds_6 E h) ≤ O.valuation (∏ j, h j) := fun q => n (mul_le_mul_right q _)
  obtain ⟨i₀, a0⟩ : ∃ j, a j ≠ 0 := by_contra fun q => n (by
    have := (O.valuation_le_one_iff _).2 (delta_integrality_discriminant.mod_index (D := E) h 1 fun b c => by simpa using derivation_value_valuation_bound b _ (hh c).1)
    rw [map_prod, Finset.prod_eq_one fun j _ => by rw [eval_two_hom_construction, not_not.1 fun t => q ⟨j, t⟩, pow_zero]]
    simpa using this)
  obtain ⟨y, y_is_nonzero, parameter_y_at_least_one⟩ : ∃ y : σ → K, y i₀ = h i₀ ∧ ∀ j ≠ i₀, y j = h j ^ a i₀ / h i₀ ^ a j :=
    ⟨Function.update (fun j => h j ^ a i₀ / h i₀ ^ a j) i₀ (h i₀), by simp, fun j q => by simp [q]⟩
  have valuation_span_power_height_bound : ∀ j ≠ i₀, O.valuation (y j) = 1 := fun j q => by
    rw [parameter_y_at_least_one j q, map_div₀, map_pow, map_pow, eval_two_hom_construction, eval_two_hom_construction, ← pow_mul, ← pow_mul, mul_comm, div_self (pow_pos p0 _).ne']
  have measurable_option_wrap : ∀ j, y j ∈ O := fun j => by
    by_cases q : j = i₀
    · rw [q, y_is_nonzero]
      exact (hh _).1
    · exact (O.valuation_le_one_iff _).1 (valuation_span_power_height_bound j q).le
  have sigma_tendsto_at_top : ¬ O.valuation (wronskian_det_derivation_valuation_bounds_6 E y) ≤ O.valuation (h i₀) := fun q => n (by
    obtain ⟨s, s0, s1⟩ : ∃ s : σ → K, s i₀ = 1 ∧ ∀ j ≠ i₀, s j = y j * a i₀ / h j :=
      ⟨Function.update (fun j => y j * a i₀ / h j) i₀ 1, by simp, fun j q => by simp [q]⟩
    have t : wronskian_det_derivation_valuation_bounds_6 E y = (∏ j, s j) * wronskian_det_derivation_valuation_bounds_6 E h := by
      rw [wronskian_det_derivation_valuation_bounds_6, wronskian_det_derivation_valuation_bounds_6, ← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.of fun a b => E a (h b)), ← Matrix.det_mul_column]
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j => if j = i₀ then 0 else -(y j * a j / h i₀)) i₀ (ite_eq_left rfl) fun j b => ?_
      by_cases q : j = i₀
      · simp [q, y_is_nonzero, s0]
      · have l : ∀ (c : K) (m : ℕ), c ≠ 0 → E b (c ^ m) = c ^ m * (m * E b c / c) := fun c m c0 => by
          rcases m with _ | m
          · simp
          · rw [Derivation.leibniz_pow]
            simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
            field_simp
        have := h0 j
        have := h0 i₀
        simp only [Matrix.transpose_apply, Matrix.of_apply, ite_eq_right q, s0, s1 j q, parameter_y_at_least_one j q, Derivation.leibniz_div, l _ _ (h0 _), smul_eq_mul]
        field_simp
        ring
    have t' : O.valuation (∏ j, s j) * O.valuation (∏ j, h j) = O.valuation (h i₀) := by
      rw [← map_mul, ← Finset.prod_mul_distrib, map_prod, Finset.prod_eq_single i₀ (fun j _ q => by
        rw [s1 j q, div_mul_cancel₀ _ (h0 j), map_mul, valuation_span_power_height_bound j q, valuation_of_nonzero_nat_derivation_valuation_weierstrass o a0, one_mul]) (by simp), s0, one_mul]
    rw [t, map_mul, ← t'] at q
    exact le_of_mul_le_mul_left q (zero_lt_iff.2 (left_ne_zero_of_mul (t'.trans_ne ((Valuation.ne_zero_iff _).2 (h0 i₀))))))
  refine ⟨i₀, y, ⟨AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite (algebraicIndependent_iff.2 fun P q => by_contra fun t => ?_)
    d.1.cardinalMk_eq_trdeg.ge, ?_, fun P t q => ?_⟩, y_is_nonzero, fun j q => ⟨_, linear_factor_bound_expression_positivity _, _, linear_factor_bound_expression_positivity _, parameter_y_at_least_one j q⟩⟩
  · refine prop_holds_by_partial_derivatives (p := fun P => aeval y P ≠ 0) univ (fun c n => by simpa using n) (fun P j _ r t => sigma_tendsto_at_top ?_) P t (fun _ _ => trivial) q
    have := derivation_eval_update E y j P
    rw [t, wronskian_det_derivation_valuation_bounds_6, Matrix.det_eq_zero_of_column_eq_zero j (by simp)] at this
    rw [(mul_eq_zero.1 this.symm).resolve_left r, map_zero]
    exact zero_le
  · rw [y_is_nonzero, eval_two_hom_construction]
    exact pow_lt_one₀ p0.le u.2.1 a0
  · refine prop_holds_by_partial_derivatives (p := fun P => O.valuation (aeval y P) = 1) {j | j ≠ i₀} (fun c n => by simpa using card_le_pow_self o n)
      (fun P j m r => by_contra fun t => sigma_tendsto_at_top ?_) P t fun j m e => q (e ▸ m)
    have l : O.valuation (aeval y P) ≤ O.valuation (v i) := u.2.2 _ (lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (eval₂_mem (fun _ _ => o _) measurable_option_wrap)) t)
    have := (log_cubed_bound E lift_to_zmod_p_pow (Function.update y j (aeval y P))).1
    rw [derivation_eval_update, map_mul, map_mul, r, one_mul, Finset.prod_eq_mul i₀ j (Ne.symm m) (fun c _ q => by
      rw [Function.update_of_ne q.2, valuation_span_power_height_bound c q.1]) (by simp) (by simp), Function.update_of_ne (Ne.symm m), Function.update_self, y_is_nonzero] at this
    exact le_of_mul_le_mul_right (this.trans (mul_le_mul_right l _)) p0

theorem derivation_preserves_valuation_ring_derivation_valuation_weierstrass (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (shift_deriv : derivation_vanishing_on_adjoin_derivation_approximation_framework) (fg : field_extension_finitely_generated k K) {u : σ → K} {i : σ} (d : transcendence_basis_special_element k O u i) (δ : Derivation k K K)
    (value_group_s : ∀ j ≠ i, δ (u j) ∈ O) : (∀ R : Subalgebra k K, IntermediateField.adjoin k (R : Set K) = ⊤ → (∀ a ∈ R, a ∈ O ∧ δ a ∈ R) →
      ∀ a ∈ O, δ a ∈ O) ∧ ∀ β ≠ (0 : K), O.valuation β < 1 → δ β / β ∈ O → ∀ c, O.valuation (δ c) ≤ O.valuation c := by
  obtain ⟨⟨monomial_weight, o⟩, -, -, injective_update, -⟩ := valuation_extension_property_instance k K fg σ O u i d
  obtain ⟨π, un, fac⟩ := dvr_derivation_integrality.teichm_ller_lift O
  obtain ⟨E, lift_to_zmod_p_pow, -⟩ := (lifted_char_poly_eval k K fg σ _ (injective_update π un).1).1
  have derivation_value_valuation_bound : ∀ δ : Derivation k K K, δ π ∈ O → (∀ j ≠ i, δ (u j) ∈ O) → ∀ a ∈ O, δ a ∈ O := fun δ h h' a m => by
    refine shift_deriv k K fg σ O _ i (δ.restrictScalars ℤ) (injective_update π un) (by rw [Function.update_self]; exact un) ?_ a trivial m
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) -
    · exact (δ.map_algebraMap c).symm ▸ O.zero_mem
    · change δ _ ∈ O
      by_cases n : j = i
      · rwa [n, Function.update_self]
      · rw [Function.update_of_ne n]
        exact h' j n
  have eval_fst_ring_hom : E i π = 1 := by simpa using lift_to_zmod_p_pow.dual i i
  have schwarz_lemma_monotonicity : ∀ j ≠ i, E i (u j) = 0 := fun j n => by simpa [n, n.symm] using lift_to_zmod_p_pow.dual i j
  have sp : ∀ a ∈ O, ∃ b ∈ O, δ a - δ π * b ∈ O := fun y m => ⟨E i y, derivation_value_valuation_bound _ (eval_fst_ring_hom ▸ one_mem O) (fun j n => schwarz_lemma_monotonicity j n ▸ zero_mem O) y m,
    derivation_value_valuation_bound (δ - δ π • E i) (by simp [eval_fst_ring_hom, O.zero_mem]) (fun j n => by simpa [schwarz_lemma_monotonicity j n] using value_group_s j n) y m⟩
  have log_cubed_bound : ∀ (w : K) (e : ℕ), w ≠ 0 → δ (w * π ^ e) / (w * π ^ e) = δ w / w + e * (δ π / π) := fun w e kronecker_delta_index => by
    have := un.1
    rcases e with _ | e
    · simp
    · rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
      field_simp
      ring
  have uncurry_fin_one_range_eq : ∀ {w : K}, O.valuation w = 1 → w ≠ 0 ∧ w ∈ O ∧ w⁻¹ ∈ O := fun h => ⟨(Valuation.ne_zero_iff _).1 (h.trans_ne one_ne_zero),
    (O.valuation_le_one_iff _).1 h.le, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
  refine ⟨fun R top hR => derivation_value_valuation_bound δ (dvr_derivation_integrality.combined_construction un.1 un.2.1 fac (fun a m => (hR a m).1) ?_ δ (fun a m => (hR a m).2) sp) value_group_s,
    fun β index_three box_power hb c => ?_⟩
  · simpa only [Algebra.adjoin_eq] using IntermediateField.mem_adjoin_iff_div.1 (top.ge (show π ∈ (⊤ : IntermediateField k K) from trivial))
  obtain ⟨e, w, period_matrix_col0, rfl⟩ := fac β ((O.valuation_le_one_iff _).1 box_power.le) index_three
  obtain ⟨kronecker_delta_index, h_world, wi⟩ := uncurry_fin_one_range_eq period_matrix_col0
  have e0 : e ≠ 0 := by
    rintro rfl
    simp [period_matrix_col0] at box_power
  obtain ⟨b, unit_submodule_one, q⟩ := sp w h_world
  have t : O.valuation (e + π * (b * w⁻¹)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, valuation_of_nonzero_nat_derivation_valuation_weierstrass o e0]
    rw [valuation_of_nonzero_nat_derivation_valuation_weierstrass o e0, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (mul_mem unit_submodule_one wi))).trans_lt un.2.1
  have valuation_subring_of_valuation_reduction_valuation_roth : δ π / π ∈ O := by
    have := un.1
    have t0 := (uncurry_fin_one_range_eq t).1
    rw [log_cubed_bound w e kronecker_delta_index] at hb
    convert mul_mem (sub_mem hb (mul_mem q wi)) (uncurry_fin_one_range_eq t).2.2 using 1
    rw [eq_mul_inv_iff_mul_eq₀ t0]
    field_simp
    ring
  have valuation_bound_8 := derivation_value_valuation_bound δ (by simpa [un.1] using mul_mem valuation_subring_of_valuation_reduction_valuation_roth ((O.valuation_le_one_iff _).1 un.2.1.le)) value_group_s
  have l : ∀ c ∈ O, c ≠ 0 → δ c / c ∈ O := fun c m c0 => by
    obtain ⟨e, w, period_matrix_col0, rfl⟩ := fac c m c0
    rw [log_cubed_bound w e (uncurry_fin_one_range_eq period_matrix_col0).1, div_eq_mul_inv]
    exact add_mem (mul_mem (valuation_bound_8 w (uncurry_fin_one_range_eq period_matrix_col0).2.1) (uncurry_fin_one_range_eq period_matrix_col0).2.2) (mul_mem (natCast_mem O e) valuation_subring_of_valuation_reduction_valuation_roth)
  by_cases c0 : c = 0
  · simp [c0]
  refine derivation_valuation_div_iff.1 ((O.valuation_le_one_iff _).2 ((O.mem_or_inv_mem c).elim (l c · c0) fun m => ?_))
  simpa using (delta_integrality_discriminant.delta_integrality_condition.inv_2 (r := 1) ⟨inv_ne_zero c0, by simpa using l _ m (inv_ne_zero c0)⟩ : delta_integrality_discriminant.delta_integrality_condition O δ 1 c⁻¹⁻¹).2

end transcendence_main_conjectures.derivation_valuation_weierstrass.W
