module

public import Proofs.modular_projection_update

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem small_v_discrepancy_bound {X : product_finite_type → ZMod q} {V : product_finite_type → ℤ} (hX : proper_analytic_action_data X) (hi : Indep X V) {b : ℝ} (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    probability_x (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  simpa only [ZMod.card] using indep_uniform_cardinality_bound hX hi (fun v x => (((x + v).val : ℕ) : ℤ) ≠ x.val + v) fun ω => by
    convert (zmod_val_shift_mismatch_bound q (V ω)).trans (hb ω)

theorem independent_shift_averaging_modular_update_probability_2 {X : product_finite_type → ZMod q} {Z : product_finite_type → Δ} (hX : proper_analytic_action_data X) (hi : Indep X Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    probability_x (fun ω => P (Z ω) ((X ω).val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), probability_x fun ω => P (Z ω) a :=
  (indep_uniform_averaging hX hi fun z x => P z (x.val + c)).trans (expectation_zmod_shift_eq_interval q c fun a => probability_x fun ω => P (Z ω) a)

theorem two_modulus_averaging {E : product_finite_type → ZMod m} {K : product_finite_type → ZMod k} {Z : product_finite_type → Δ} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E K)) (hi : Indep (computable_pair_computable_function_closure_5_2 E K) Z)
    (c : ℤ) (P : Δ → ℤ → Prop) : probability_x (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), probability_x fun ω => P (Z ω) a :=
  (indep_uniform_averaging hE hi fun z x => P z (x.1.val + m * x.2.val + c)).trans
    (expectation_zmod_product_shift_eq_interval m k c fun a => probability_x fun ω => P (Z ω) a)

theorem exp_tower_bound (hk : q / m = k) {X : product_finite_type → ZMod q} {Z : product_finite_type → Δ} (hX : proper_analytic_action_data X) (hi : Indep X Z) :
    ∃ (E : product_finite_type → ZMod m) (K : product_finite_type → ZMod k), proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E K) ∧ Indep (computable_pair_computable_function_closure_5_2 E K) Z ∧
      probability_x (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  obtain ⟨W, hW, h_surj_5⟩ := integer_module_rank_bound (ZMod m × ZMod k) hi.2.1
  have hle : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hlt : q < m * k + m := hk ▸ Nat.lt_mul_div_succ q (NeZero.pos m)
  have hpos : 0 < m * k := Nat.mul_pos (NeZero.pos m) (NeZero.pos k)
  obtain ⟨g, hg, hτ⟩ := coupling_existence_from_joint_proximity (V := fun ω => ((X ω).val : ℤ))
    (V' := fun ω => ((W ω).1.val + m * (W ω).2.val : ℤ)) hi.2.1 (hX.1.comp fun x => (x.val : ℤ))
    (hW.1.comp fun x => (x.1.val + m * x.2.val : ℤ)) (τ := m / q) fun A => by
      have h₁ := independent_shift_averaging_modular_update_probability_2 hX hi 0 fun z a => (z, a) ∈ A
      have h₂ := two_modulus_averaging (E := fun ω => (W ω).1) (K := fun ω => (W ω).2) hW h_surj_5 0 fun z a => (z, a) ∈ A
      simp only [add_zero, zero_add] at h₁ h₂
      rw [h₁, h₂, ← Nat.cast_mul]
      refine (le_abs_self _).trans ((expectation_subset_bound (Finset.Ico_subset_Ico le_rfl (by omega))
        (Finset.nonempty_Ico.2 (by omega)) (fun _ => density_nonneg_equidistribution_zeta_properties_2 _) fun _ => measure_le_one _).trans ?_)
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
      gcongr
      rw [sub_le_iff_le_add']
      exact_mod_cast hlt.le
  refine ⟨fun ω => (loc_rename g W ω).1, fun ω => (loc_rename g W ω).2, hW.loc_rename g, hg ▸ h_surj_5.loc_rename g, ?_⟩
  exact (prob_congr_modular_update_probability_2 fun _ => ne_comm).trans_le hτ

theorem exists_map_embedding (hm : m ≤ q) {X : product_finite_type → ZMod q} {Z : product_finite_type → Δ} (hX : proper_analytic_action_data X) (hi : Indep X Z) :
    ∃ E : product_finite_type → ZMod m, proper_analytic_action_data E ∧ Indep E Z ∧ probability_x (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, h_eisenstein_data, hτ⟩ := exp_tower_bound (m := m) rfl hX hi
  refine ⟨E, (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).1, indep_trans_left h_eisenstein_data fun _ _ e => congrArg Prod.fst e,
    prob_compl_anti_mono hτ fun ω e => ?_⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem pair_decomposition_approximation {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : product_finite_type → ZMod q} {Y : product_finite_type → ZMod r}
    (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 X Y)) : ∃ (E : product_finite_type → ZMod Q) (Y' : product_finite_type → ZMod r) (K : product_finite_type → ZMod k),
      proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E Y') ∧ proper_analytic_action_data K ∧ Indep K (computable_pair_computable_function_closure_5_2 E Y') ∧
      probability_x (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤ Q / q + k / r ∧
      probability_x (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨hX, hY, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  obtain ⟨E, K, energy_eq, h_exp_tower, hτ⟩ := exp_tower_bound hk hX hi
  obtain ⟨hE, hK, prob_indep_bound_3⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 energy_eq
  obtain ⟨hY', unipotent_property⟩ := h_exp_tower.symm.shear_map hY fun c => Equiv.addRight ((c.2.val : ℤ) : ZMod r)
  have hw := small_v_discrepancy_bound (V := fun ω => ((K ω).val : ℤ)) (b := k) hY
    (indep_trans_right h_exp_tower.symm fun _ _ e => congrArg (fun c : ZMod Q × ZMod k => (c.2.val : ℤ)) e) fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, fun ω => Y ω + (((K ω).val : ℤ) : ZMod r), K,
    indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, hY', (indep_trans_right unipotent_property fun _ _ e => congrArg Prod.fst e).symm⟩, hK,
    indep_trans_right (unipotent_property.shift_assoc prob_indep_bound_3).1.symm fun _ _ e => congrArg Prod.swap e,
    (prob_union_bound_modular_update_probability_2 fun ω h₁ h₂ => ?_).trans (add_le_add hτ hw), hw⟩
  rw [not_not] at h₁ h₂ ⊢
  rw [h₁, h₂]
  ring

section singular_point_of_G
variable {A B Q : ℕ} [NeZero Q] {X : product_finite_type → ZMod (2 * A + 1)} {Y : product_finite_type → ZMod (2 * B + 1)}

open Classical in
theorem interval_counting_error_bound (hk : (2 * A + 1) / Q = k) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 X Y)) {M : ℕ} (h₁ : Q * B ≤ M) (h₂ : M ≤ Q * B + Q)
    (S : Set ℤ) : |probability_x (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', -, hE, -, -, hτ, -⟩ := pair_decomposition_approximation hk h
  have of_target := (prob_map_two_sided _ _ fun a : ℤ => a + -(A + Q * B) ∈ S).trans hτ
  have law := two_modulus_averaging hE (local_variable_independent_of_trivial hE.1) (-(A + Q * B)) fun _ a => a ∈ S
  have ind : ∀ a : ℤ, probability_x (fun _ => a ∈ S) = if a ∈ S then (1 : ℝ) else 0 := fun a => by
    by_cases ha : a ∈ S <;> simp [probability_x, ha]
  simp only [ind] at law
  rw [law, prob_congr_modular_update_probability_2 (B := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) fun ω => by ring_nf] at of_target
  exact (abs_sub_le _ _ _).trans (add_le_add of_target (expectation_interval_approximation (NeZero.pos Q) h₁ h₂
    (fun a => by positivity) fun a => by split_ifs <;> norm_num))

theorem modulus_reduction_with_error (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 X Y)) :
    ∃ E : product_finite_type → ZMod m, proper_analytic_action_data E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      probability_x (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E, Y', K, -, hK, hi, hτ, hw⟩ := pair_decomposition_approximation hk h
  obtain ⟨E₂, h_prob_indep_bound, hi₂, hτ₂⟩ := exists_map_embedding hm hK hi
  obtain ⟨w_unipotent, hi₃⟩ := hi₂.shear_map h_prob_indep_bound fun c => Equiv.subLeft (((c.2.val - B : ℤ) : ZMod m))
  obtain ⟨E', h_k_exists_2, hi', hτ'⟩ := independent_swap_bound (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun c => (c.1.val - A + Q * (c.2.val - B) : ℤ)) (h.1.comp fun c => ((c.2.val - B : ℤ) : ZMod m)) w_unipotent
    (indep_trans_right hi₃ (Y := fun ω => ((E ω).val - A + Q * ((Y' ω).val - B) : ℤ))
      fun _ _ e => congrArg (fun c : ZMod Q × ZMod (2 * B + 1) => (c.1.val - A + Q * (c.2.val - B) : ℤ)) e)
  refine ⟨E', h_k_exists_2, hi', hτ'.trans (add_le_add ((prob_union_bound_modular_update_probability_2 fun ω h₁ h₂ => ?_).trans (add_le_add hτ₂ hw)) ?_)⟩
  · rw [not_not] at h₁ h₂ ⊢
    simp only [Equiv.subLeft_apply, h₁, h₂]
    push_cast
    ring
  · refine mul_le_mul_of_nonneg_left (prob_compl_anti_mono hτ fun ω e => ?_) zero_le_two
    simp only [Function.comp]
    linarith

theorem exists_good_approximation_bound (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 X Y)) (v : ℤ) : ∃ g : equiv_relabeling_as_monodromy_matrix,
    probability_x (fun ω => loc_rename g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤ |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  obtain ⟨g, h_g_le_x, h_fiberwise_renaming⟩ := fiberwise_renaming hX hi fun y => Equiv.addRight ((v * (y.val - B) : ℤ) : ZMod (2 * A + 1))
  have hw := small_v_discrepancy_bound (V := fun ω => v * ((Y ω).val - B)) (b := |(v : ℝ)| * B) hX
    (indep_trans_right hi fun _ _ e => by simp only [e]) fun ω => by
      have hlt := ZMod.val_lt (Y ω)
      have hb : |((Y ω).val - B : ℤ)| ≤ B := abs_le.2 ⟨by omega, by omega⟩
      rw [Int.cast_mul, abs_mul]
      gcongr
      exact_mod_cast hb
  refine ⟨g, prob_compl_anti_mono hw fun ω e => ?_⟩
  have teichmuller_lift_zero_teichmuller_lift_aggregation : X (g.1.symm ω) = X ω + (v * ((Y ω).val - B) : ℤ) := congrFun h_g_le_x ω
  have mv_polynomial_split_var_equiv : Y (g.1.symm ω) = Y ω := congrFun h_fiberwise_renaming ω
  simp only [Function.comp, teichmuller_lift_zero_teichmuller_lift_aggregation, mv_polynomial_split_var_equiv, e]
  ring_nf
end singular_point_of_G

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability
