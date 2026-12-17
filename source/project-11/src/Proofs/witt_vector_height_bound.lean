import Proofs.frobenius_lift_filtration
import Proofs.weight_function_inequality

section

noncomputable section
namespace bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

theorem ev_frobenius_on_variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : witt_vector_family p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (map_stab p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (teichm_ller_lift p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [teichm_ller_lift, WittVector.coeff_mk]
  rw [map_stab, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_witt_X_is_coeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem unit_product_nonzero_constant_coeff {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

variable {F : Type} [Field F] [NumberField F]

theorem solution_constraints.distance_p1X_2L {s m κ d t : ℕ} {h o : ℝ} {z : index_type_convenience (rank_bound_height_bound_monomial_system d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : solution_constraints d (rank_bound_height_bound_monomial_system d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : rank_bound_height_bound_monomial_system d t * o ≤ h) (j : ℕ) :
    indicator_nnreal_module_map_teichmuller d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ (fun x => log_house (z x)) j + h ≤
      degree_sequence d s (s_eq_lam s d t) m κ j * negation_vector (Algebra.norm ℤ (z (index_to_variable (rank_bound_height_bound_monomial_system d t) j))) := by
  exact multivariate_polynomial_homogeneous.main_inequality_with_norm hd fd ho hr j

theorem piSum_of_families : field_structure_main_convergence := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ h_exists_f_2 x h0 h1
  by_contra hcon
  have hL := multivariate_polynomial_homogeneous.discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F
  have hN := nonneg_bounded_height_framework x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := at_least_two_bounded_height_framework d t
  have hr' : (2 : ℝ) ≤ rank_bound_height_bound_monomial_system d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * diophantine_approximation_height_bounds.normalized_varying_places_height x +
      (rank_bound_height_bound_monomial_system d t * (cF d (rank_bound_height_bound_monomial_system d t) * discr_log_bound_height_bound_monomial_system F) + J₀ * discr_log_bound_height_bound_monomial_system F + Q * discr_log_bound_height_bound_monomial_system F + discr_log_bound_height_bound_monomial_system F) < diophantine_approximation_height_bounds.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [degree_bound_height_bound_monomial_system, discr_log_bound_height_bound_monomial_system]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (rank_bound_height_bound_monomial_system d t) * discr_log_bound_height_bound_monomial_system F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have h_o_nonneg : 0 ≤ o := by rw [ho]; positivity
  have h_mul_le_succ : (J₀ : ℝ) ≤ J₀ * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have lattice_eq : (Q : ℝ) ≤ Q * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ rank_bound_height_bound_monomial_system d t * o := mul_le_mul_of_nonneg_right hr' h_o_nonneg
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * diophantine_approximation_height_bounds.normalized_varying_places_height x := by positivity
  have hδ : diophantine_approximation_height_bounds.normalized_varying_places_height x ≤ (1 - 1 / (t + 2)) * diophantine_approximation_height_bounds.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (rank_bound_height_bound_monomial_system d t) h_exists_f_2 hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have norm_le_one_2 : 1 ≤ h := by linarith
  have h_is_unit_diff : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have h_not_le : 0 < J := by linarith
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := multivariate_polynomial_homogeneous.threshold_lower_bounds_multivariate_polynomial_homogeneous s (s_eq_lam s d t) m κ hd hr
  have action_intertwines_real : (50 * d : ℝ) ≤ threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ := by exact_mod_cast degree_formula_local_embedding_approximation
  have h_intro_15 : ∀ y, 0 ≤ log_house (z y) / J := fun y => div_nonneg (multivariate_polynomial_homogeneous.house_nonneg_multivariate_polynomial_homogeneous_2 _) h_not_le.le
  have house_bound_by_sup_embeddings : ∀ y, negation_vector (Algebra.norm ℤ (z y)) ≤ d * log_house (z y) := fun y => h_exists_f_2 ▸ multivariate_polynomial_homogeneous.abs_norm_bounded_by_house_times_degree (z y)
  have implies_E : negation_vector (Algebra.norm ℤ (z index_type_convenience.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show log_house (z index_type_convenience.c) ≤ 2 * h by linarith [fd.lam_ge_100 index_type_convenience.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [house_bound_by_sup_embeddings index_type_convenience.c]
  have nm : negation_vector (Algebra.norm ℤ (z index_type_convenience.m)) ≤ d * h :=
    (house_bound_by_sup_embeddings index_type_convenience.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, h_mem_filter_snd, hkp, hσ, h_forall_b_y⟩ := hO F h_exists_f_2 J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (rank_bound_height_bound_monomial_system d t) i)) (index_to_variable _) (degree_sequence d s (s_eq_lam s d t) m κ)
    (fun y => log_house (z y) / J) (indicator_nnreal_module_map_teichmuller d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ fun y => log_house (z y) / J)
    (Algebra.norm ℤ (z index_type_convenience.c) * Algebra.norm ℤ (z index_type_convenience.m)) (by linarith) (by change Q * discr_log_bound_height_bound_monomial_system F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ h_not_le.ne').ge, by
      rw [div_le_iff₀ h_not_le]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((multivariate_polynomial_homogeneous.rel_bound hr i).1.trans ceiling_quotient_formula), fun a => by
      have := mul_le_mul_of_nonneg_left (multivariate_polynomial_homogeneous.house_of_small_integer (F := F) ((multivariate_polynomial_homogeneous.rel_bound hr i).2 a)) h_log_height_nonneg_2
      rw [coeff_map, eq_intCast]
      change Q * log_house _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨unit_shift_lemma j hj, by
      cases j with
      | zero => have := fd.hi; simp only [index_to_variable]; linarith
      | succ j => simp only [index_to_variable]; linarith, multivariate_polynomial_homogeneous.nonnegativity_of_construction hd _ _ _ _ _ h_intro_15 j, by
      have h2 := fd.distance_p1X_2L (s := s) (m := m) (κ := κ) hd h_o_nonneg (by linarith) j
      have h3 : 1 / (threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) h_not_le]
        nlinarith
      rw [multivariate_polynomial_homogeneous.scaling_homogeneity_multivariate_polynomial_homogeneous _ _ _ _ _ _ _ h_not_le, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 h_not_le.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((multivariate_polynomial_homogeneous.abs_val_submultiplicative _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (s_eq_lam s d t) m κ d (rank_bound_height_bound_monomial_system d t) _ hc hd hr (multivariate_polynomial_homogeneous.two_s_plus_one_leq_bound s d t) le_rfl p hkp _ h_intro_15
  have eval_relator_determinant_formula : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (index_type_convenience (rank_bound_height_bound_monomial_system d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => teichm_ller_lift p (fun _ : index_type_convenience (rank_bound_height_bound_monomial_system d t) × Fin d => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => teichm_ller_lift p (fun _ : index_type_convenience (rank_bound_height_bound_monomial_system d t) × Fin d => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [eval_relator_determinant_formula] at h_forall_b_y
  have hz := h_forall_b_y _ hmem
  have nonunit_shift_preserves_nonunit := unit_product_nonzero_constant_coeff (hσ (z index_type_convenience.c)) fun hdvd => h_mem_filter_snd (hdvd.mul_right _)
  have units_map_matrix := unit_product_nonzero_constant_coeff (hσ (z index_type_convenience.m)) fun hdvd => h_mem_filter_snd (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, ev_frobenius_on_variable] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (nonunit_shift_preserves_nonunit i)))
    (pow_ne_zero _ (pow_ne_zero _ (units_map_matrix i)))) hz

theorem floor_nonneg_2 (x : ℤ) : 0 ≤ negation_vector x := Real.log_nonneg (le_max_left _ _)

end bounded_height_framework.height_bound_monomial_system
