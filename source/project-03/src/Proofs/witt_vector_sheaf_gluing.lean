module
public import Proofs.monomial_degree_bound
public import Proofs.recursive_sequence_weight_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

theorem ev_X_coeff_zero_pow_p {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : tree_truncation_data p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (map_stab p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (teichm_ller_lift p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [teichm_ller_lift, WittVector.coeff_mk]
  rw [map_stab, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_coeff_at_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem option_equiv_nonzero_coeff {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

variable {F : Type} [Field F] [NumberField F]

theorem solution_constraints.distance_p1X_2L {s m κ d t : ℕ} {h o : ℝ} {z : finite_index_full_lattice (rank_bound_height_bound_monomial_system d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : solution_constraints d (rank_bound_height_bound_monomial_system d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : rank_bound_height_bound_monomial_system d t * o ≤ h) (j : ℕ) :
    indicator_nnreal_module_map_teichmuller d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ (fun x => log_house (z x)) j + h ≤
      degree_sequence d s (s_eq_lam s d t) m κ j * negation_vector (Algebra.norm ℤ (z (index_to_variable (rank_bound_height_bound_monomial_system d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two)
    have scaled_lambda : (rank_bound_height_bound_monomial_system d t : ℝ) = 22 * w := by rw [hw, rank_bound_height_bound_monomial_system]; push_cast; ring
    have el : (s_eq_lam s d t : ℝ) = 40 * (s + 1) * w := by rw [hw, s_eq_lam]; push_cast; ring
    have h_delta_eq : (1 / (t + 2) / 2 ^ (d + 2) : ℝ) = 1 / w := by rw [hw, div_div]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have algebra_extension_property_valuation_approximation_main : h = 22 * w * y := by rw [hy]; field_simp
    have h_y_ge_o : o ≤ y := by
      rw [hy, le_div_iff₀ (by positivity), mul_comm, ← scaled_lambda]
      exact hr
    have hy0 : 0 ≤ y := ho.trans h_y_ge_o
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have h1 := fd.sigma_tendsto_at_top finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J (by simp)
    have h2 := fd.sigma_tendsto_at_top finite_index_full_lattice.index_three (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [scaled_lambda, ← hy] at h3 h4
    have nonzero_weight_existence_main_implication_chains_2 : h * (1 / w - 6 / (22 * w)) = 16 * y := by rw [hy]; field_simp; ring
    rw [scaled_lambda, h_delta_eq, nonzero_weight_existence_main_implication_chains_2] at h5
    have hT : (1 : ℝ) ≤ spectral_decomposition_core m := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold spectral_decomposition_core; positivity))
    have := algebraic_inequality_main_bound (S := log_house (z finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J) + log_house (z finite_index_full_lattice.index_three)) (a := log_house (z finite_index_full_lattice.index_zero_index_type_convenience) + log_house (z finite_index_full_lattice.index_one_index_type_convenience))
      (N := negation_vector (Algebra.norm ℤ (z finite_index_full_lattice.constant_1))) hd' hT (Nat.cast_nonneg s) hw1 hy0 (by linarith) (by linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h5)
    simp only [indicator_nnreal_module_map_teichmuller, degree_sequence, index_to_variable]
    rw [Nat.cast_mul, Nat.cast_sub (lambda_parameter_lower_bound s d t), scaled_lambda, el]
    push_cast
    linarith
  | succ j =>
    have h1 := fd.sigma_tendsto_at_top finite_index_full_lattice.a (by simp)
    have h2 := fd.sigma_tendsto_at_top finite_index_full_lattice.b (by simp)
    have h3 := fd.sigma_tendsto_at_top finite_index_full_lattice.c (by simp)
    have h4 : (8 * d : ℝ) ≤ rank_bound_height_bound_monomial_system d t := by exact_mod_cast opaque_function_lower_bound_8d d t
    have := algebraic_inequality_with_parameters (κ := κ) (G := exists_renaming_subgroup d κ (j + 1)) (S := ∑ i ∈ Finset.range j, (exists_renaming_subgroup d κ (i + 1) : ℝ)) hd'
      (Nat.cast_nonneg κ) (by exact_mod_cast recursive_sequence_lower_bound hd κ j) (by exact_mod_cast recursive_sequence_partial_sum_bound hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3 fd.small fd.implies_E
    simp only [indicator_nnreal_module_map_teichmuller, degree_sequence, index_to_variable]
    rw [Finset.sum_range_succ]
    exact this

theorem piSum_of_families : field_structure_main_convergence := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ h_exists_f_3 x h0 h1
  by_contra hcon
  have hL := unit_lower_bound F
  have hN := nonneg_bounded_height_framework x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := at_least_two_bounded_height_framework d t
  have hr' : (2 : ℝ) ≤ rank_bound_height_bound_monomial_system d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * diophantine_approximation_height_bounds.normalized_varying_places_height x +
      (rank_bound_height_bound_monomial_system d t * (cF d (rank_bound_height_bound_monomial_system d t) * discr_log_bound_height_bound_monomial_system F) + J₀ * discr_log_bound_height_bound_monomial_system F + Q * discr_log_bound_height_bound_monomial_system F + discr_log_bound_height_bound_monomial_system F) < diophantine_approximation_height_bounds.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [linear_factor_bound_expression_positivity, discr_log_bound_height_bound_monomial_system]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (rank_bound_height_bound_monomial_system d t) * discr_log_bound_height_bound_monomial_system F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have h_o_nonneg : 0 ≤ o := by rw [ho]; positivity
  have h_mul_le_succ : (J₀ : ℝ) ≤ J₀ * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have lattice_eq_2 : (Q : ℝ) ≤ Q * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ rank_bound_height_bound_monomial_system d t * o := mul_le_mul_of_nonneg_right hr' h_o_nonneg
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * diophantine_approximation_height_bounds.normalized_varying_places_height x := by positivity
  have hδ : diophantine_approximation_height_bounds.normalized_varying_places_height x ≤ (1 - 1 / (t + 2)) * diophantine_approximation_height_bounds.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (rank_bound_height_bound_monomial_system d t) h_exists_f_3 hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have norm_le_one_2 : 1 ≤ h := by linarith
  have h_is_unit_diff : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have h_not_le_2 : 0 < J := by linarith
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := threshold_quantity_triple_lower_bound s (s_eq_lam s d t) m κ hd hr
  have action_intertwines_real : (50 * d : ℝ) ≤ threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ := by exact_mod_cast degree_formula_local_embedding_approximation
  have h_intro_47 : ∀ y, 0 ≤ log_house (z y) / J := fun y => div_nonneg (height_nonneg_height_bounds_and_polynomial_evaluation _) h_not_le_2.le
  have house_bound_by_sup_embeddings : ∀ y, negation_vector (Algebra.norm ℤ (z y)) ≤ d * log_house (z y) := fun y => h_exists_f_3 ▸ norm_bounded_by_height_number_field_approximation_and_witt_vectors (z y)
  have implies_E : negation_vector (Algebra.norm ℤ (z finite_index_full_lattice.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show log_house (z finite_index_full_lattice.c) ≤ 2 * h by linarith [fd.sigma_tendsto_at_top finite_index_full_lattice.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [house_bound_by_sup_embeddings finite_index_full_lattice.c]
  have nm : negation_vector (Algebra.norm ℤ (z finite_index_full_lattice.m)) ≤ d * h :=
    (house_bound_by_sup_embeddings finite_index_full_lattice.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, h_mem_filter_snd, hkp, hσ, h_forall_b_y⟩ := hO F h_exists_f_3 J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (rank_bound_height_bound_monomial_system d t) i)) (index_to_variable _) (degree_sequence d s (s_eq_lam s d t) m κ)
    (fun y => log_house (z y) / J) (indicator_nnreal_module_map_teichmuller d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ fun y => log_house (z y) / J)
    (Algebra.norm ℤ (z finite_index_full_lattice.c) * Algebra.norm ℤ (z finite_index_full_lattice.m)) (by linarith) (by change Q * discr_log_bound_height_bound_monomial_system F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ h_not_le_2.ne').ge, by
      rw [div_le_iff₀ h_not_le_2]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((rel_is_bounded_coeff hr i).1.trans ceiling_quotient_formula), fun a => by
      have := mul_le_mul_of_nonneg_left (height_of_small_integer_le_two (F := F) ((rel_is_bounded_coeff hr i).2 a)) h_log_height_nonneg_2
      rw [coeff_map, eq_intCast]
      change Q * log_house _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨unit_shift_lemma j hj, by
      cases j with
      | zero => have := fd.hi; simp only [index_to_variable]; linarith
      | succ j => simp only [index_to_variable]; linarith, weight_function_nonnegativity hd _ _ _ _ _ h_intro_47 j, by
      have h2 := fd.distance_p1X_2L (s := s) (m := m) (κ := κ) hd h_o_nonneg (by linarith) j
      have h3 : 1 / (threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) h_not_le_2]
        nlinarith
      rw [weight_function_scales_linearly _ _ _ _ _ _ _ h_not_le_2, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 h_not_le_2.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((log_height_mul_le_add_gaussian_theta_transformations_3 _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (s_eq_lam s d t) m κ d (rank_bound_height_bound_monomial_system d t) _ hc hd hr (lambda_parameter_lower_bound s d t) le_rfl p hkp _ h_intro_47
  have eval_relator_determinant_formula : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (finite_index_full_lattice (rank_bound_height_bound_monomial_system d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => teichm_ller_lift p (fun _ : finite_index_full_lattice (rank_bound_height_bound_monomial_system d t) × Fin d => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => teichm_ller_lift p (fun _ : finite_index_full_lattice (rank_bound_height_bound_monomial_system d t) × Fin d => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [eval_relator_determinant_formula] at h_forall_b_y
  have hz := h_forall_b_y _ hmem
  have nonunit_shift_preserves_nonunit := option_equiv_nonzero_coeff (hσ (z finite_index_full_lattice.c)) fun hdvd => h_mem_filter_snd (hdvd.mul_right _)
  have units_map_matrix := option_equiv_nonzero_coeff (hσ (z finite_index_full_lattice.m)) fun hdvd => h_mem_filter_snd (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, ev_X_coeff_zero_pow_p] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (nonunit_shift_preserves_nonunit i)))
    (pow_ne_zero _ (pow_ne_zero _ (units_map_matrix i)))) hz

end bounded_height_framework.height_bound_monomial_system
