import Proofs.isogeny_correspondence_curves
import Proofs.digit_extraction_convolution

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix galois_stabilizer_spec lattice_reindexing_linear_maps.K

theorem computable_equivalence_modular_forms : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic)
    (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = ex (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (combine_digit_vectors (N * M) g (digit_extraction_high M g j) (digit_extraction_low M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), symmetric_positive_definite_imaginary Ω ∧ κ ≠ 0 ∧ ∀ (l : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (N * M)) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N),
        evaluation_2 N Ω (main_result_degree_four M (up l)) b = κ * e (W (pair_to_fin_equiv l) (pair_to_fin_equiv b))) ↔
      ((bounded_matrix_structure fun b => y (index_reindexing_map g M b) ≠ 0) ∧ bezout_coprime_data ζ (D (g + M)) (T (g + M)) fun b => y (index_reindexing_map g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, twisted_convolution_condition g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := computable_degree_bound_for_algebraic_independence
  obtain ⟨A, hA, -, group_action_fixed_point_bound⟩ := dual_basis_structure_galois_valuation_descent.computable_vanishing_bound_for_matrix_sums
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ z_sub_x_ne_zero hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : relation_data_fast_growing_bounds_algebraic Ω (vanishing_ideal_cone_geometry.replace_form (vanishing_ideal_cone_geometry.project_to_tail c)) = evaluate_quadratic_form M Ω c :=
    congrArg _ (by ext <;> simp [scaled_y0, vanishing_ideal_cone_geometry.replace_form, vanishing_ideal_cone_geometry.project_to_tail])
  have rule {κ} (infinite_place_coefficient_data : κ ≠ 0) (L B) :
      twisted_convolution_condition g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ twisted_convolution_condition g N M ζ W L B := by
    simp only [twisted_convolution_condition]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' infinite_place_coefficient_data, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, infinite_place_coefficient_data, w⟩ => ?_, fun ⟨⟨conditional_select, homogeneous_ideal_generation⟩, w⟩ => ?_⟩
  · have col (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : evaluate_quadratic_form M Ω r = κ * e (W (combine_digit_vectors (N * M) g (digit_extraction_high M g (pair_to_fin_equiv r))
        (digit_extraction_low M g (pair_to_fin_equiv r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [theta_shift_identity_matrix_quadratic_forms_2 h, sqrt_eight_lambda_eta, show scaled_y0 (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) = 0 by ext <;> simp [scaled_y0], ← combine_inverts_encoding (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (digit_extraction_of_encoded r),
        ← combine_inverts_encoding (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (relation_data_fast_growing_bounds_algebraic Ω) (eq_scaled_up r)).trans (.trans (b := relation_data_fast_growing_bounds_algebraic Ω (main_result_degree_four M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, combine_digit_vectors, ex] using this
    have v (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : relation_data_fast_growing_bounds_algebraic Ω (vanishing_ideal_cone_geometry.replace_form (vanishing_ideal_cone_geometry.project_to_tail r)) = κ * e (y (index_reindexing_map g M r)) := by
      rw [val, hy _ (index_reindexing_map g M r).2]
      exact col r
    refine ⟨⟨fun b => (dual_basis_structure_galois_valuation_descent.nonvanishing_of_matrix_transformed_vector (z_sub_x_ne_zero.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := group_action_fixed_point_bound g M l (.trans (by decide) (z_sub_x_ne_zero.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, lattice_reindexing_linear_maps.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [dual_basis_structure_galois_valuation_descent.fin_function_fin_equiv_combinatorics, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => infinite_place_coefficient_data))
    · obtain ⟨l, hl⟩ := (index_reindexing_map g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (index_reindexing_map g N).surjective ⟨B, hB⟩
      obtain rfl : pair_to_fin_equiv l = L := congrArg Fin.val hl
      obtain rfl : pair_to_fin_equiv b = B := congrArg Fin.val hb
      exact (rule infinite_place_coefficient_data _ _).1 (z ▸ (twisted_condition_equiv_matrix_identity hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, infinite_place_coefficient_data, h, v⟩ := null g M algebraic_closure_Q_galois_stabilizer_arithmetic e ζ z (z_sub_x_ne_zero.trans hM) M₀ _ conditional_select fun l le x hx => homogeneous_ideal_generation l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, infinite_place_coefficient_data, fun l b => (twisted_condition_equiv_matrix_identity (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (index_reindexing_map g M r).2)))) l b).1 (z ▸ (rule infinite_place_coefficient_data _ _).2 (w _ (index_reindexing_map g _ l).2 _ (index_reindexing_map g _ b).2))⟩

theorem cm_field_embedding_condition.discrete_lattice_basis_representation {ζ : algebraic_closure_Q_galois_stabilizer_arithmetic} {g N M : ℕ} {w : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (N * M) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (h : cm_field_embedding_condition ζ (M := M) w) (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ N) (hM : N ∣ M) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} (he : e ζ = ex (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), symmetric_positive_definite_imaginary Ω ∧ κ ≠ 0 ∧ ∀ l b, evaluation_2 N Ω (main_result_degree_four M (up l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := computable_equivalence_modular_forms
  obtain ⟨e', Ω, κ, coroot_commutes_with_other_e, k⟩ := h
  have inj (s : ℕ) : Function.Injective (pair_to_fin_equiv : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s → ℕ) :=
    Fin.val_injective.comp (index_reindexing_map g s).injective
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ l b, w l b = W (pair_to_fin_equiv l) (pair_to_fin_equiv b) :=
    ⟨Function.extend pair_to_fin_equiv (fun l => Function.extend pair_to_fin_equiv (w l) 0) 0, fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ z_sub_x_ne_zero hM he fun _ _ => rfl).2 ((key g N M W _ ζ e' M₀ z_sub_x_ne_zero hM coroot_commutes_with_other_e fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end matrix_quadratic_forms_2
