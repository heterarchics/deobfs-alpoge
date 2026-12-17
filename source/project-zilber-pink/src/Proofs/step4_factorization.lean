import Proofs.height_growth_submodule
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
open Matrix Finset basis_good_condition nat_le_mul_class
open L (parabolic_automorphism_structure ad_antisymmetric_simultaneous_diagonalization_lie ad_smul_linear_bilinear_symplectic_bounds dot_product_symmetry)
open LinearMap (range)
variable {n n' : ℕ} {L : structure_alt_jac n} (L' : structure_alt_jac n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (vec_2 n K)} (R : weight_space_structure L T)
  (e : sq_matrix n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : vec_2 n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}
variable {L' v R e ψ B S}
variable [CharZero K]
variable (h : height_growth_structure L' v R e ψ B S)
include h
omit h
set_option maxHeartbeats 600000 in
theorem step4_factorization_property [fast_growing_bounds_algebraic.T.Sc] (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) (combined_gauge_map : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.growth_bound_def) (fa : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.lie_ideal_chart_cover_axioms_bundle) (un : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.filtered_lifting_statement) (surjectivity_onto_X : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.unipotent_surjection_statement) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.step_4_factorization_property := by
  intro n n'
  obtain ⟨c₀, combined_gauge_map⟩ := combined_gauge_map n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, combined_gauge_map⟩ := combined_gauge_map c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, surjectivity_onto_X⟩ := surjectivity_onto_X c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨index_three, d, ok⟩ := bound_iterated pd.ok.1
  replace ok := ok C₃
  have le_power_sum_bound : b ≤ b ^ (C₃ + 1) := le_self_pow₀ index_three C₃.succ_ne_zero
  have embed_left_real : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ index_three C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have germ_valuation_axioms := index_three.trans le_power_sum_bound
  have nat_poly_bound_growth_bound_predicates : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ germ_valuation_axioms
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have cartan_matrix_condition : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ germ_valuation_axioms).trans_lt cartan_matrix_condition).le
  obtain ⟨k, kl, gp⟩ := val_power_bound (Sum.elim (fun k => trace_JAJA v (ψ *ᵥ R.z k) / trace_JAJA v (R.z k)) fun k => trace_JAJA v (ψ *ᵥ R'.z k) / trace_JAJA v (R'.z k)) s1
  have sl2_triple_structure_matrix_determinant_diophantine_approximation : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := nat_le_mul_class.card R; have := nat_le_mul_class.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have eta_to_fourth : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace cartan_matrix_condition := cartan_matrix_condition.trans_le eta_to_fourth
  have existence_of_special_jets : B < S := (le_self_pow₀ germ_valuation_axioms (by omega)).trans_lt cartan_matrix_condition
  have S1 := germ_valuation_axioms.trans_lt existence_of_special_jets
  have submatrix_2 := pd.embed_to_r_vector.1.1
  have G : ∀ T T' (R : weight_space_structure L T) (R' : weight_space_structure L T'), subspace_data_structure L' R v R' c b e e' ψ → (∀ k, S < trace_JAJA v (ψ *ᵥ R.z k) / trace_JAJA v (R.z k) →
      S ^ 3 ≤ trace_JAJA v (ψ *ᵥ R.z k) / trace_JAJA v (R.z k)) → height_growth_structure L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (mod_p_ring_hom n n' L L' K T R e e' ψ d (bound_iterated pd.ok.2).2.1 pd.embed_to_r_vector.1 pd.embed_to_r_vector.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.TransferData v e φ (b ^ C₃) → R.TransferData v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans embed_left_real, fun s t r p q => mem_filter_decreasing (a.2 s t r p q) (by gcongr)⟩
    have := combined_gauge_map L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨submatrix_2, pd.embed_to_r_vector.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.embed_to_r_vector.1.2.2.1, pd.embed_to_r_vector.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => mem_filter_decreasing (pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => matrix_valuation_monotone_in_rank (pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.1 k) le_power_sum_bound⟩, ⟨germ_valuation_axioms, existence_of_special_jets, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (sup_valuation_norm_pos (R.existence_of_commuting_projection k).1)).1 (gp k ((lt_div_iff₀ (sup_valuation_norm_pos (R.existence_of_commuting_projection k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (pure_shimura_bounds_composite_structure.le_of_gen_le ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.embed_to_r_vector.1, pd.embed_to_r_vector.2.2, pd.embed_to_r_vector.2.1⟩, pd.extract_witness_from_existential_bounded_field_degree_framework.1, pd.extract_witness_from_existential_bounded_field_degree_framework.2.1, pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.1, pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.1, pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.2.2,
    pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.2.1⟩ fun k => gp (.inr k)
  have complex_norm_bound : bounded_representation_data L c (twisted_section v R ψ S) := pure_shimura_bounds_composite_structure.bounded_weight_widen bounded_mem (by omega)
  have la := mem_filter_decreasing ((combined_gauge_map L L' K T T' R R' v b e e' ψ pd).2.2 _ sum_selected_in_T complex_norm_bound) embed_left_real
  have la' := mem_filter_decreasing la (le_self_pow₀ germ_valuation_axioms (Nat.succ_ne_zero 1))
  replace surjectivity_onto_X := (surjectivity_onto_X n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (range_e_mulvec_iff_fixed submatrix_2).2 (commutator_x submatrix_2 ((range_e_mulvec_iff_fixed submatrix_2).1 p) ((range_e_mulvec_iff_fixed submatrix_2).1 q))
  have binomial_transform_element := (range_e_mulvec_iff_fixed submatrix_2).2 h.mulVec_single_diag
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have multiply_by_function_linear_map : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (nat_poly_bound_growth_bound_predicates (by omega)).trans cartan_matrix_condition.le
  have beta_representation_prop := (un n L K v _ ((bound_iterated ok).2.2 1) _ _ S⁻¹ complex_norm_bound la' sub binomial_transform_element (by positivity) (r1.le.trans (one_le_pow₀ germ_valuation_axioms))).2
  have derivation_integrality := (un n L K v _ ((bound_iterated ok).2.2 1) _ _ _ (cone_negation complex_norm_bound) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem binomial_transform_element)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} complex_norm_bound la sub binomial_transform_element (sq_nonneg _) (multiply_by_function_linear_map.trans_lt r1) rfl
  clear combined_gauge_map un G gp mod_p_ring_hom
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (sl2_triple_structure_matrix_determinant_diophantine_approximation.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, submodule_extension_structure L v c (range e.mulVecLin) (twisted_section v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → OpSubgroupStructure v s y → OpSubgroupStructure v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((matrix_valuation_monotone_in_rank (beta_representation_prop u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((nat_poly_bound_growth_bound_predicates (by omega)).trans cartan_matrix_condition.le))
      (by positivity))).add identity_matrix_degree_zero).fin_enum_to_poly_ring t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → OpSubgroupStructure v s y →
      OpSubgroupStructure v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ good_element_with_ideal_power L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ OpSubgroupStructure v B (u.1 *ᵥ twisted_section v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, OpSubgroupStructure v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ twisted_section v R ψ S - a') ⬝ᵥ transpose_relation L K *ᵥ y = 0) →
        ∃ u u', submodule_extension_structure L v c (range e.mulVecLin) (twisted_section v R ψ S) S⁻¹ u ∧ submodule_extension_structure L v c (range e.mulVecLin) (-twisted_section v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ twisted_section v R ψ S := fun Q a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.Z_satisfies_relation a1 a3).1, a_le_t_minus_invR_times_J_with_Q⟩
    replace p := le_of_span_inclusion p multiply_by_function_linear_map
    have p' := (beta_representation_prop u p).2.2.1
    have t : u ∈ good_element_with_ideal_power L (range e.mulVecLin) := ⟨surjectivity_onto_X (beta_representation_prop u p).1, fun y m => (beta_representation_prop u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (beta_representation_prop _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : twisted_section v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem binomial_transform_element (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := derivation_integrality _ ⟨m', h.coannihilator_map_to_series d m' fun x o => by
      rw [← bilinear_form_g_invariance t.1, mulVec_sub, gl_inverse_right_action]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (valuation_rank_subtraction la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, le_of_span_inclusion p' ?_, by rw [filter_mul_step, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, gl_inverse_right_action]⟩
    rw [← pow_mul, ← pow_add]
    exact nat_poly_bound_growth_bound_predicates ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear beta_representation_prop derivation_integrality fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.zeta_eval_pair m)
  refine ⟨twisted_section v R ψ S, S⁻¹, ⟨sum_selected_in_T, fun z => ((h.prop_to_sign.2 β (h.prop_to_sign.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((volume_bound_measure β).symm.trans (by
    rw [z, map_zero]))), h.mulVec_single_diag, complex_norm_bound, fun σ i _ => p_adic_main_theorem σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 eta_to_fourth _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ germ_valuation_axioms)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (ad_L_K_preserves_P submatrix_2 a).2) (fun y m s => h'.low (h'.zeta_eval_pair m))
      (h'.Z_satisfies_relation inf_le_left lw).2
    have h_scaled_construction : u.1 *ᵥ twisted_section v R ψ S ∈ range e.mulVecLin := t.2.1 _ binomial_transform_element
    have := h'.top_level_sigma_equals_base h_scaled_construction fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (pure_shimura_bounds_composite_structure.group_G_membership.1 t.1).1.commutator_x]
      exact (bilinear_form_g_invariance t.1 _ _).trans ((h.lift_factorization_existence m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem h_scaled_construction this.1) (valuation_product_scaling h'.combined_gauge_map.2.2.2 germ_valuation_axioms (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have g_in_v : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (range_e_mulvec_iff_fixed submatrix_2).2 (by
    rw [mulVec_mulVec, pure_shimura_bounds_composite_structure.centralizer_singleton_membership.1 (is.1 m).2, ← mulVec_mulVec, (range_e_mulvec_iff_fixed submatrix_2).1 p])
  have energy_function_graded_submodule_complex_bounds : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact g_in_v g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (ad_L_K_preserves_P submatrix_2 a).2 y a', (pure_shimura_bounds_composite_structure.group_G_membership.1 energy_function_graded_submodule_complex_bounds).1.commutator_x x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (inv_apply_2 g y ▸ (ball_membership_and_difference one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (inv_apply_2 g)) _).finrank_eq.le
  refine f _ (g_in_v g o _ binomial_transform_element) (ball_membership_and_difference one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [filter_mul_step, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, inv_apply_2]
  rw [mulVecLin_apply, sub_dotProduct, bilinear_form_g_invariance energy_function_graded_submodule_complex_bounds, ← gl_inverse_right_action u (g.1 *ᵥ y), bilinear_form_g_invariance t.1, ← filter_mul_step, sub_eq_zero]
  exact (h.lift_factorization_existence m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨energy_function_graded_submodule_complex_bounds, g_in_v g o, g_in_v _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) energy_function_graded_submodule_complex_bounds, c u g q.ge, c g u q.le⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
