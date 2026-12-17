import Proofs.analytic_deformation_zeros

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra Filter Topology
open MvPolynomial (aeval pderiv)
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions algebraic_structure_data_centralizer_adjoin_approximation poly_size_bound coercion_difference two_pow_d_le_D)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open good_triples_height.H (sqrt_trace_subharmonic unit_conjugate)

def valuation_derivation_degree {ι : Type} (y : ℂ → ι → ℂ) (Y : ℕ) (h : ℂ → ℂ) : Prop := ∃ f, theta_function_properties_trace_identities_and_valuation_bounds Y f ∧ ∀ s, aeval (y s) f = h s
namespace valuation_derivation_degree
variable {ι τ : Type} {y : ℂ → ι → ℂ} {w : ℂ → τ → ℂ} {Y Y' : ℕ} {h h' : ℂ → ℂ}
theorem mono (a : valuation_derivation_degree y Y h) (l : Y ≤ Y') : valuation_derivation_degree y Y' h := let ⟨f, p, e⟩ := a; ⟨f, theta_function_properties_trace_identities_and_valuation_bounds.mono p l, e⟩
theorem congr (a : valuation_derivation_degree y Y h) (l : ∀ s, h s = h' s) : valuation_derivation_degree y Y h' := funext l ▸ a
theorem project_all (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℤ} (p : theta_function_properties_trace_identities_and_valuation_bounds Y f) : valuation_derivation_degree y Y fun s => aeval (w s) f := by
  choose e he using hw
  exact ⟨_, rank_preserved_under_injective_rename p e, fun s => by
    rw [MvPolynomial.aeval_rename]; exact congrArg (aeval · f) (funext fun i => he i s)⟩
theorem projection_2 (hw : ∃ j, ∀ s, y s j = h s) : valuation_derivation_degree y 1 h :=
  let ⟨j, e⟩ := hw; ⟨_, integer_matrix_properties.mono (integer_matrix_properties.X j) le_rfl (by norm_num), fun s => (MvPolynomial.aeval_X _ _).trans (e s)⟩
theorem int {n : ℤ} (l : n.natAbs ≤ 2 ^ Y) : valuation_derivation_degree y Y fun _ => n :=
  ⟨_, integer_matrix_properties.mono (integer_matrix_properties.C n) (Nat.zero_le _) (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast l), fun s => by simp⟩
theorem pair_snd_has_int_bound {n : ℤ} (l : n.natAbs ≤ Y) : valuation_derivation_degree y Y fun _ => n := int (l.trans Nat.lt_two_pow_self.le)
theorem iterate_R_ge_two : valuation_derivation_degree y Y fun _ => 2 ^ Y := (int (n := 2 ^ Y) (by simp)).congr fun _ => by simp
theorem mul (a : valuation_derivation_degree y Y h) (b : valuation_derivation_degree y Y' h') : valuation_derivation_degree y (Y + Y') fun s => h s * h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, integer_matrix_properties.mono (integer_matrix_properties.mul p q) le_rfl (pow_add _ _ _).ge, fun s => by rw [map_mul, e, e']⟩
theorem sub_2 (a : valuation_derivation_degree y Y h) (b : valuation_derivation_degree y Y h') : valuation_derivation_degree y (Y + 1) fun s => h s - h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, integer_matrix_properties.mono (integer_matrix_properties.sub_2 p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_sub, e, e']⟩
theorem height_sum_le_bounded_arithmetic_instances_3 (t : Finset τ) {F : τ → ℂ → ℂ} (a : ∀ i, valuation_derivation_degree y Y (F i)) : valuation_derivation_degree y (t.card + Y) fun s => ∑ i ∈ t, F i s := by
  choose f p e using a
  refine ⟨_, integer_matrix_properties.mono (integer_matrix_properties.height_sum_le_bounded_arithmetic_instances_3 t fun i _ => p i) (Nat.le_add_left _ _) ?_, fun s => by simp only [map_sum, e]⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
theorem e_is_idempotent (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℚ} (p : sqrt_trace_subharmonic Y f) :
    valuation_derivation_degree y (2 * Y) fun s => 2 ^ Y * aeval (w s) f := by
  obtain ⟨P, e, p⟩ := p
  refine (project_all hw (f := P) (integer_matrix_properties.mono p (by omega) (by rw [pow_mul]; norm_num))).congr fun s => ?_
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, e, map_mul, map_pow, map_ofNat]

variable [Fintype ι]
theorem has_deriv_at_aeval {v : ι → ℂ} (hy : ∀ j, HasDerivAt (y · j) (v j) 0) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (dvd_map (y 0) v f) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, lambda_action_on_constant]; exact hasDerivAt_const _ _
  | add p q a b => simp only [map_add, frechet_deriv_add]; exact a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, frechet_deriv_mul, derivation_sum_on_variable, MvPolynomial.aeval_X]
    exact (a.fun_mul (hy j)).congr_deriv (by ring)
theorem mem_open_map_mul {k : vector_field_and_frame_conditions} {z v : ι → k} (a : valuation_derivation_degree y Y h) (boolean_component_weight : v ∈ derivative_vanishing_submodule Y z) (h0 : ∀ j, y 0 j = z j ∧ HasDerivAt (y · j) (v j) 0)
    {d : ℂ} (e : h =ᶠ[𝓝 0] h') (e0 : h' 0 = 0) (e1 : HasDerivAt h' d 0) : d = 0 := by
  obtain ⟨f, p, q⟩ := a
  have m := derivative_ring_hom_compatibility (z := z) (v := v) (algebraMap k ℂ) f
  have y0_in_domain_X : algebraMap k ℂ ∘ z = y 0 := funext fun j => (h0 j).1.symm
  rw [y0_in_domain_X, q, e.eq_of_nhds, e0, map_eq_zero] at m
  have c := has_deriv_at_aeval (fun j => (h0 j).2) f
  rw [funext q] at c
  exact ((e1.congr_of_eventuallyEq e).unique c).trans (m.2.symm.trans (by rw [boolean_component_weight f p m.1, map_zero]))
end valuation_derivation_degree

theorem linear_function_value_and_derivative (a b : ℂ) : a + 0 * b = a ∧ HasDerivAt (fun s : ℂ => a + s * b) b 0 :=
  ⟨by rw [zero_mul, add_zero], (hasDerivAt_mul_const b).const_add a⟩
theorem digit_bound_le_power {a Y : ℕ} (h : growth_param_conditions Y) (l : a ≤ 99 * Y) : a ≤ iterated_power_tower_bounded_height_finiteness 9 Y :=
  (l.trans (Nat.mul_le_mul_right _ (le_trans (by norm_num) h))).trans
    ((approximation_growth_bounds.sq_le_pow_three h).trans (approximation_growth_bounds.iterated_op_monotone (a := 1) (by norm_num) Y))

namespace bound_predicate
variable {g r M N : ℕ} {k : vector_field_and_frame_conditions} {X α ι : Type} [Fintype X] [Fintype α] {D : bound_predicate g r M k X α} {δ : D.combined_index_type_admissible_pair_data_bundle → k} {Δ : triplet_structure (g + r)}
namespace base_change_data
theorem dimension_count_bounded_by_A (ok : D.base_change_data N) : Fintype.card D.combined_index_type_admissible_pair_data_bundle ≤ N ∧ Fintype.card (separating_model_data g M) ≤ N ∧ Fintype.card (optional_ordered_pair r) ≤ N :=
  have a : Fintype.card D.combined_index_type_admissible_pair_data_bundle ≤ N := by have := ok.card; omega
  ⟨a, (Fintype.card_le_of_injective (fun b => ((D.c₀, .inl (none, b)) : D.combined_index_type_admissible_pair_data_bundle)) fun _ _ h => by simpa using h).trans a,
    (Fintype.card_le_of_injective (fun o => ((D.c₀, .inl (o, D.c₀.1 none)) : D.combined_index_type_admissible_pair_data_bundle)) fun _ _ h => by simpa using h).trans a⟩
theorem nonzero_iff_co_nonzero (ok : D.base_change_data N) (c : congruent_mod_n M D.T) (o : optional_ordered_pair r) : poly_size_bound M (delta_i D.T) (c.1 o) (cross_block_apply D.T o) ≠ 0 :=
  left_ne_zero_of_mul (co_gaussian_formula ok.mem.1 o (c.1 o) ▸ c.2 o)
theorem x_inl_formula (ok : D.base_change_data N) (c : congruent_mod_n M D.T) (o : optional_ordered_pair r) (b : separating_model_data g M) :
    (D.x (c, .inl (o, b)) : ℂ) = poly_size_bound M (delta_i D.T) b (cross_block_apply D.T o) / poly_size_bound M (delta_i D.T) (c.1 o) (cross_block_apply D.T o) := by
  rw [ok.x, combined_gauge_map, Sum.elim_inl, co_gaussian_formula ok.mem.1, co_gaussian_formula ok.mem.1, mul_div_mul_right _ _ (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _)]
theorem dx_nonzero_iff_co_nonzero (ok : D.base_change_data N) (c : congruent_mod_n M D.T) (χ : X) : (D.x (c, .inr χ) : ℂ) ≠ 0 :=
  (ok.x c _).trans_ne (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o))
theorem bilin_form_eq_matvec (ok : D.base_change_data N) (t : D.topologically_nilpotent_approx δ Δ) (o : optional_ordered_pair r) (b : separating_model_data g M) :
    (D.saturation_set δ (o, b) : ℂ) = coercion_difference M (delta_i D.T) (D.c₀.1 none) 0 (cross_block_apply Δ o) b :=
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    congrArg ((D.A o b c : ℂ) * ·) ((t.2.2 D.c₀).1 (o, c)))).trans (ok.A o _ b).symm
theorem zeta_compatibility (ok : D.base_change_data N) (p q : separating_model_data g M → k) : (fun i => ((option_eval_selector D.ζ D.u p q i : k) : ℂ)) =
    option_eval_selector (height_bounds_and_theta_series_approximation.epsilon_M M) (growth_factor_growth_sequence_moments M (D.c₀.1 none) (delta_i D.T)) (fun c => p c) fun c => q c := by
  rw [← ok.ζ, ← funext ok.u]
  exact option_eval_selector_naturality (fun a : k => (a : ℂ)) (fun _ => rfl) _ _ _ _
theorem cons_vector (ok : D.base_change_data N) (t : D.topologically_nilpotent_approx δ Δ) {y : ℂ → ι → ℂ} (h1 : ∀ i, ∃ j, ∀ s, y s j = D.int_matrix_to_ring_hom i) (h2 : ∀ p, ∃ j, ∀ s, y s j = D.saturation_set δ p)
    (o : optional_ordered_pair r) (c b : separating_model_data g M) {z : ℂ → Fin g → ℂ} (h3 : ∀ e, ∃ j, ∀ s, y s j = poly_size_bound M (delta_i D.T) e (z s) / poly_size_bound M (delta_i D.T) c (z s)) :
    ∃ h, valuation_derivation_degree y (3 * N + 1) h ∧ ∀ s, poly_size_bound M (delta_i D.T) c (z s) ≠ 0 → h s = 2 ^ N * coercion_difference M (delta_i D.T) c (z s) (cross_block_apply Δ o) b := by
  have a : ∀ i, ∃ j, ∀ s, y s j = option_eval_selector (height_bounds_and_theta_series_approximation.epsilon_M M) (growth_factor_growth_sequence_moments M (D.c₀.1 none) (delta_i D.T)) 0 0 i := fun i =>
    (h1 (.inr i)).imp fun _ h s => (h s).trans (congrFun (ok.zeta_compatibility 0 0) i)
  have a' : ∀ i, ∃ j, ∀ s, y s j = option_eval_selector (height_bounds_and_theta_series_approximation.epsilon_M M) (growth_factor_growth_sequence_moments M (D.c₀.1 none) (delta_i D.T)) 0
      (fun e => poly_size_bound M (delta_i D.T) e (z s) / poly_size_bound M (delta_i D.T) c (z s)) i := by
    rintro (_ | ⟨i, e⟩)
    · exact a none
    · fin_cases i
      exacts [a (some (0, e)), a (some (1, e)), a (some (2, e)), h3 e]
  refine ⟨_, (valuation_derivation_degree.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun e => (valuation_derivation_degree.e_is_idempotent a' ((ok.sq c).2 b e)).mul (valuation_derivation_degree.projection_2 (h2 (o, e)))).mono
    (by have := ok.dimension_count_bounded_by_A.2.1; rw [Finset.card_univ]; omega), fun s hs => ?_⟩
  simp only [(ok.cons_vector_def c _ (cross_block_apply Δ o) hs).1 b, ok.bilin_form_eq_matvec t, Finset.mul_sum, mul_assoc]
end base_change_data
end bound_predicate

theorem closure_under_extension_instance : closure_under_extension := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ γ' _ κ' Y δ Δ φ hN _ hδ t hκ' hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.combined_index_type_admissible_pair_data_bundle → k, ψ = fun j => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2 := ⟨_, rfl⟩
  rw [← hψ]
  refine membership_via_inclusion.2 fun f sf f_i_nonzero => ?_
  let y : ℂ → γ' ⊕ D.combined_index_type_admissible_pair_data_bundle ⊕ D.Φ → ℂ := fun s => Sum.elim (unit_conjugate κ') (Sum.elim (unit_conjugate D.x) fun j => D.d_dx2 δ j + s * φ j)
  have ring_hom_agreement_on_vanishing_elements : ∀ a ∈ Set.range κ ∪ Set.range (D.saturation_set δ), ∃ j, ∀ s, y s j = a := fun a ha =>
    let ⟨i, e⟩ := hκ' ha
    ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have G : ∀ j, valuation_derivation_degree y (3 * N + 2) fun s => 2 ^ N * (δ j + s * ψ j) := by
    rintro ⟨c, ⟨o, b⟩ | χ⟩
    · obtain ⟨h, a1, a2⟩ := ok.cons_vector t (fun i => ring_hom_agreement_on_vanishing_elements _ (.inl (hκ ⟨i, rfl⟩))) (fun p => ring_hom_agreement_on_vanishing_elements _ (.inr ⟨p, rfl⟩)) o (c.1 o) b
        (z := fun _ => cross_block_apply D.T o) fun e => ⟨.inr (.inl (c, .inl (o, e))), fun _ => ok.x_inl_formula c o e⟩
      refine (a1.mono (Nat.le_succ _)).congr fun s => ?_
      rw [a2 s (ok.nonzero_iff_co_nonzero c o), (t.2.2 c).1, show (ψ (c, .inl (o, b)) : ℂ) = 0 by rw [hψ]; rfl, mul_zero, add_zero]
    · refine (((valuation_derivation_degree.iterate_R_ge_two (Y := N)).mul ((valuation_derivation_degree.projection_2 (y := y) ⟨.inr (.inl (c, .inr χ)), fun _ => rfl⟩).mul
        (valuation_derivation_degree.projection_2 ⟨.inr (.inr (c, χ)), fun _ => rfl⟩))).mono (by omega)).congr fun s => ?_
      rw [hψ]
      change 2 ^ N * ((D.x (c, .inr χ) : ℂ) * ((D.x (c, .inr χ) : ℂ)⁻¹ * δ (c, .inr χ) + s * φ (c, χ))) =
        2 ^ N * (_ + s * ((D.x (c, .inr χ) : ℂ) * φ (c, χ)))
      rw [mul_add (D.x (c, .inr χ) : ℂ), mul_inv_cancel_left₀ (ok.dx_nonzero_iff_co_nonzero c χ), mul_left_comm _ s]
  have P : ∀ j, valuation_derivation_degree y (Y + Y) fun _ => aeval (unit_conjugate (Sum.elim κ D.x)) (pderiv (.inr j) f) := fun j =>
    valuation_derivation_degree.project_all (w := fun _ => unit_conjugate (Sum.elim κ D.x)) (Sum.rec (fun i => ring_hom_agreement_on_vanishing_elements _ (.inl ⟨i, rfl⟩)) fun j => ⟨.inr (.inl j), fun _ => rfl⟩)
      (integer_matrix_properties.mono ((linear_recurrence_and_polynomial_bounds.form_preservation_diophantine.two_pow_le_ack_three _ _ _ _ _).1 sf) (Nat.le_add_right _ _) (pow_add _ _ _).ge)
  have e : ∀ v : D.combined_index_type_admissible_pair_data_bundle → k, ∑ j, (v j : ℂ) * aeval (unit_conjugate (Sum.elim κ D.x)) (pderiv (.inr j) f) =
      algebraMap k ℂ (dvd_map (Sum.elim κ D.x) (Sum.elim 0 v) f) := fun v => by
    rw [(derivative_ring_hom_compatibility _ f).2, dvd_map, Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset γ)) fun _ _ => zero_mul _,
      zero_add]
    rfl
  have e0 := e δ
  rw [membership_via_inclusion.1 hδ f sf f_i_nonzero, map_zero] at e0
  have K := ((valuation_derivation_degree.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun j => (G j).mul (P j)).mono (digit_bound_le_power (ok.tower_one_lower_bound.mono hN)
    ((Nat.add_le_add_right ok.dimension_count_bounded_by_A.1 _).trans (by have : 65536 ≤ N := ok.tower_one_lower_bound; omega)))).mem_open_map_mul (membership_via_inclusion.1 hφ) (by
      rintro (i | j | j)
      exacts [⟨rfl, hasDerivAt_const _ _⟩, ⟨rfl, hasDerivAt_const _ _⟩, linear_function_value_and_derivative _ _])
    (h' := fun s => 2 ^ N * 0 + s * (2 ^ N * algebraMap k ℂ (dvd_map (Sum.elim κ D.x) (Sum.elim 0 ψ) f))) (.of_forall fun s => by
      beta_reduce
      rw [← e ψ, ← e0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) ((linear_function_value_and_derivative _ _).1.trans (mul_zero _)) (linear_function_value_and_derivative _ _).2
  exact (map_eq_zero _).1 ((mul_eq_zero.1 K).resolve_left (pow_ne_zero _ two_ne_zero))

theorem logarithmic_derivative_correction_identity : logarithmic_derivative_formula := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ δ Δ φ t hκ' hφ
  classical
  have τ : delta_i D.T ∈ symm_implies g := ok.mem.2
  have f_preserves_bound : 65536 ≤ N := ok.tower_one_lower_bound
  have c_in_o := ok.dimension_count_bounded_by_A.2.2
  have z0 : ∀ o, cross_block_apply D.T o + (0 : ℂ) • cross_block_apply Δ o = cross_block_apply D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ (c : congruent_mod_n M D.T) o, poly_size_bound M (delta_i D.T) (c.1 o) (cross_block_apply D.T o + (0 : ℂ) • cross_block_apply Δ o) ≠ 0 := fun c o => (z0 o).symm ▸ ok.nonzero_iff_co_nonzero c o
  let y : ℂ → γ ⊕ D.combined_index_type_admissible_pair_data_bundle ⊕ D.Φ → ℂ := fun s => Sum.elim (unit_conjugate κ) (Sum.elim (fun j => j.2.elim (fun p =>
    poly_size_bound M (delta_i D.T) p.2 (cross_block_apply D.T p.1 + s • cross_block_apply Δ p.1) / poly_size_bound M (delta_i D.T) (j.1.1 p.1) (cross_block_apply D.T p.1 + s • cross_block_apply Δ p.1))
      fun _ => D.x j + s * δ j) fun j => D.d_dx2 δ j + s * φ j)
  have ring_hom_agreement_on_vanishing_elements : ∀ a ∈ Set.range κ, ∃ j, ∀ s, y s j = a := fun a ⟨i, e⟩ => ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have K : ∀ {Y h h' d}, valuation_derivation_degree y Y h → Y ≤ 99 * N → h =ᶠ[𝓝 0] h' → h' 0 = 0 → HasDerivAt h' d 0 → d = 0 := fun a l =>
    (a.mono (digit_bound_le_power ok.tower_one_lower_bound l)).mem_open_map_mul (membership_via_inclusion.1 hφ) (by
      rintro (i | ⟨c, ⟨o, b⟩ | χ⟩ | j)
      · exact ⟨rfl, hasDerivAt_const _ _⟩
      · refine ⟨Eq.trans ?_ (ok.x_inl_formula c o b).symm, (theta_quotient_has_deriv_at_point τ _ _ (n0 c o) b).congr_deriv ?_⟩
        · simp only [y, Sum.elim_inr, Sum.elim_inl, z0]
        · rw [z0]; exact ((t.2.2 c).1 (o, b)).symm
      · exact linear_function_value_and_derivative _ _
      · exact linear_function_value_and_derivative _ _)
  have V : ∀ j, valuation_derivation_degree y 1 fun s => D.d_dx2 δ j + s * φ j := fun j => valuation_derivation_degree.projection_2 ⟨.inr (.inr j), fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : congruent_mod_n M D.T → X → ℂ, ∀ c χ,
    ψ c χ = φ (c, χ) - ∑ o, D.e χ o * two_pow_d_le_D M (delta_i D.T) (c.1 o) (cross_block_apply D.T o) (cross_block_apply Δ o) := ⟨_, fun _ _ => rfl⟩
  have a : ∀ c χ, ψ c χ = ψ D.c₀ χ := fun c χ => by
    choose h a1 a2 using fun o => ok.cons_vector t (fun i => ring_hom_agreement_on_vanishing_elements _ (hκ ⟨i, rfl⟩)) (fun p => ring_hom_agreement_on_vanishing_elements _ (hκ' ⟨p, rfl⟩)) o (D.c₀.1 o) (c.1 o)
      (z := fun s => cross_block_apply D.T o + s • cross_block_apply Δ o) fun e => ⟨.inr (.inl (D.c₀, .inl (o, e))), fun _ => rfl⟩
    have matrix_right_inverse := K ((((valuation_derivation_degree.iterate_R_ge_two (Y := N)).mul ((V (c, χ)).sub_2 (V (D.c₀, χ)))).mono (show _ ≤ 9 * N by omega)).sub_2
      ((valuation_derivation_degree.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun o => (valuation_derivation_degree.pair_snd_has_int_bound ((ok.e χ).2 o)).mul
        ((valuation_derivation_degree.projection_2 (y := y) ⟨.inr (.inl (c, .inl (o, D.c₀.1 o))), fun _ => rfl⟩).mul (a1 o))).mono
        (by rw [Finset.card_univ]; omega))) (by omega)
      (h' := fun s => 2 ^ N * (D.d_dx2 δ (c, χ) + s * φ (c, χ) - (D.d_dx2 δ (D.c₀, χ) + s * φ (D.c₀, χ)) - ∑ o, D.e χ o *
        (cone_pullback_descent M (delta_i D.T) (c.1 o) (cross_block_apply D.T o) (cross_block_apply Δ o) s - cone_pullback_descent M (delta_i D.T) (D.c₀.1 o) (cross_block_apply D.T o) (cross_block_apply Δ o) s)))
      ((eventually_all.2 fun o => (unit_eigenvalue_nonzero τ _ (cross_block_apply Δ o) (ok.nonzero_iff_co_nonzero D.c₀ o)).and (unit_eigenvalue_nonzero τ _ (cross_block_apply Δ o) (ok.nonzero_iff_co_nonzero c o))).mono
        fun s hs => by
          beta_reduce
          rw [mul_sub _ _ (Finset.sum _ _), Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
          rw [a2 o s (hs o).1, ← difference_of_log_derivatives τ _ _ (hs o).1 (hs o).2, inv_div]
          simp only [y, Sum.elim_inr, Sum.elim_inl]
          ring)
      (by simp only [(t.2.2 _).2, bracket_scaled, zero_mul, add_zero, ← Finset.sum_sub_distrib, ← mul_sub, add_sub_add_right_eq_sub,
        sub_self, mul_zero, Finset.sum_const_zero])
      ((((linear_function_value_and_derivative _ _).2.fun_sub (linear_function_value_and_derivative _ _).2).fun_sub (HasDerivAt.fun_sum fun o _ =>
        ((log_derivative_has_derivative_at_shift τ _ _ (n0 c o)).fun_sub (log_derivative_has_derivative_at_shift τ _ _ (n0 D.c₀ o))).const_mul _)).const_mul _)
    have matrix_left_inverse := (mul_eq_zero.1 matrix_right_inverse).resolve_left (pow_ne_zero _ two_ne_zero)
    simp only [z0, mul_sub, Finset.sum_sub_distrib] at matrix_left_inverse
    rw [hψ, hψ]
    linear_combination matrix_left_inverse
  obtain ⟨n, m, b, n1, shift_two, degree_triple⟩ := ok.cons
  have map_ofReal_formula : m.card ≤ N := m.card_le_univ.trans ((Fintype.card_le_of_injective _ (Option.some_injective _)).trans c_in_o)
  have lin : ∀ χ (u : optional_ordered_pair r → ℂ), n * ∑ o, D.e χ o * u o = ∑ μ ∈ m, D.e χ (some μ) * ∑ o, D.e (b μ) o * u o := fun χ u => by
    simp only [Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, degree_triple, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have c : ∀ χ, n * ψ D.c₀ χ = ∑ μ ∈ m, D.e χ (some μ) * ψ D.c₀ (b μ) := fun χ => by
    have matrix_right_inverse := K ((((valuation_derivation_degree.pair_snd_has_int_bound shift_two).mul (V (D.c₀, χ))).mono (show _ ≤ 9 * N by omega)).sub_2
      ((valuation_derivation_degree.height_sum_le_bounded_arithmetic_instances_3 m fun μ => (valuation_derivation_degree.pair_snd_has_int_bound ((ok.e χ).2 (some μ))).mul (V (D.c₀, b μ))).mono (by omega))) (by omega) .rfl
      (by simp only [(t.2.2 _).2, zero_mul, add_zero, lin, sub_self])
      (((linear_function_value_and_derivative _ _).2.const_mul _).fun_sub (HasDerivAt.fun_sum fun μ _ => (linear_function_value_and_derivative _ _).2.const_mul _))
    simp only [hψ, mul_sub, Finset.sum_sub_distrib, lin, sub_eq_zero.1 matrix_right_inverse]
  have nn : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n1
  obtain ⟨S, s1, s2⟩ := exists_symmetric_matrix_for_orbit_form (fun o : optional_ordered_pair r => o.elim 0 fun μ =>
    if μ ∈ m then ψ D.c₀ (b μ) / n / (2 * Real.pi * I) / 2 else 0) rfl
  refine ⟨S, s1, fun c' χ => ?_⟩
  have e1 : ∑ o, D.e χ o * (2 * Real.pi * I * (2 * imag_det_def S o)) = ψ c' χ := by
    rw [a, Fintype.sum_option, ← mul_div_cancel_left₀ (ψ D.c₀ χ) nn, c, Finset.sum_div]
    simp only [s2, Option.elim, mul_zero, zero_add, mul_ite, Finset.sum_ite_mem, Finset.univ_inter,
      mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_div_cancel₀ _ two_pi_I_ne_zero, mul_div_assoc]
  have e2 : (D.commutation_with δ φ c' χ : ℂ) = φ (c', χ) - ∑ o, D.e χ o *
      (two_pow_d_le_D M (delta_i D.T) (c'.1 o) (cross_block_apply D.T o) (cross_block_apply Δ o) - two_pow_d_le_D M (delta_i D.T) (D.c₀.1 none) 0 (cross_block_apply Δ o)) := by
    refine congrArg ((φ (c', χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
    rw [map_mul, map_intCast, (ok.cons_vector_def _ _ (cross_block_apply Δ o) (ok.nonzero_iff_co_nonzero c' o)).2, ← funext (ok.bilin_form_eq_matvec t o), ← funext (ok.x_inl_formula c' o),
      ← ok.zeta_compatibility, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp only [e2, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, hψ]
  ring

end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
