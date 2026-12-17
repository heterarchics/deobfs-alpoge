import Proofs.fiber_nonvanishing_bounds
import Proofs.isogeny_lattice_decomposition
import Proofs.jacobian_det_expansion
import Proofs.quadratic_form_height
import Proofs.theta_series_norm_bounds
import Proofs.height_bound_quadratic_forms
import Proofs.factorial_pi_bound

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations multivariable_power_series_bounds

variable {g M : ℕ}

private theorem finite_state_space_of_nonzero_M (hM : M ≠ 0) : Finite (isogeny_structure g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (connected_decomposition_group_action (Fin g) M → connected_decomposition_group_action (Fin g) M) × (connected_decomposition_group_action (Fin g) M → connected_decomposition_group_action (Fin g) M) ×
    (doubled_state_space g M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ))) (fun s => (s.left, s.right,
      fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.root_of_unity_inner_product b)⟩)) fun s t e => ?_
  exact isogeny_structure.ext (congrArg (·.1) e) (congrArg (·.2.1) e)
    (funext fun b => congrArg Subtype.val (congrFun (congrArg (·.2.2) e) b))

private theorem evaluation_norm_map_identity (hM : M ≠ 0) (s : isogeny_structure g M) (P : matrix_vector_pair g) (r : doubled_state_space g M)
    (t : extended_index_type_matrix_quadratic_forms_3 g) : ‖s.prodLift_x P r t‖ = ‖derivative_coefficient_map M P (r.map s.left s.right) t‖ := by
  rw [isogeny_structure.prodLift_x, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.root_of_unity_inner_product r) (by positivity),
    one_mul]

private theorem norm_equality_via (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (b : connected_decomposition_group_action (Fin g) M) :
    ‖theta_series_zero_linear_term M Ω b‖ = ‖gaussian_lattice_product Ω (scaled_base_point b)‖ := by
  rw [twisted_eval_symmetric_case h.1, norm_mul, norm_eq_one_of_pow_eq_one (root_of_unity_order_bound_matrix_quadratic_forms b) (by positivity),
    one_mul]

private theorem composed_eval_norm_identity (hM : M ≠ 0) (s : isogeny_structure g M) {P : matrix_vector_pair g} (h : symmetric_positive_definite_imaginary P.1)
    (a : connected_decomposition_group_action (Fin g) M) : ‖s.prodLift_x P (.inl a) (.inl (.inl false))‖ = ‖gaussian_lattice_product P.1 (scaled_base_point (s.left a))‖ :=
  (evaluation_norm_map_identity hM s P (.inl a) (.inl (.inl false))).trans (norm_equality_via hM h (s.left a))

private theorem derivative_root_of_unity_scaling {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem det_power_relation (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → doubled_state_space g M) (u : ι → extended_index_type_matrix_quadratic_forms_3 g) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0)
    (hf : (Finset.univ.filter fun i => (f i).isRight).card = m)
    (law : ∀ (s : isogeny_structure g M) c d P Q, s.related_by_block_matrix c d P Q →
      (of fun i j => derivative_coefficient_map M P (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (of fun i j => s.prodLift_x Q (f i) (u j)).det ^ 4) :
    weighted_sum_condition M k m fun P => (of fun i j => derivative_coefficient_map M P (f i) (u j)).det := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have := finite_state_space_of_nonzero_M (g := g) hM
  have := Fintype.ofFinite {s : isogeny_structure g M // s.twist_surjectivity}
  rcases Set.eq_empty_or_nonempty {P : matrix_vector_pair g | symmetric_positive_definite_imag P.1} with e | ⟨P₀, h₀⟩
  · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
  obtain ⟨χ, hχ, ne⟩ := exists_character_nonvanishing_mod_M theta_quasi_periodicity_holds theta_nonvanishing_holds hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := isogeny_structure.exists_special (g := g) (M := M)
  obtain ⟨R, mv_poly_ring_weighted_homogeneity_frobenius_approximation, hR⟩ := exists_uniform_bound_for_height g
  have hC := main_norm_bound_natural g hM (mul_ne_zero two_ne_zero mv_poly_ring_weighted_homogeneity_frobenius_approximation)
  generalize ((3 ^ ((g + 4) * (2 * R)) * 4 ^ g : ℕ) : ℝ) = C at hC
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card ι) := ⟨_, rfl⟩
  have both : ∀ {s t : isogeny_structure g M} {P Q Z}, s.perm_preserves_agreement_sets P Q → t.perm_preserves_agreement_sets P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.prodLift_x Q (.inl a) (.inl (.inl false))) = c • (fun a => t.prodLift_x Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.prodLift_x Q (.inr b) (.inl (.inl true))) = d • (fun b => t.prodLift_x Z (.inr b) (.inl (.inl true))) ∧
      n * (of fun i j => s.prodLift_x Q (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (n * (of fun i j => t.prodLift_x Z (f i) (u j)).det ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.branch_scalar (.inl a) false).symm.trans (h₃.branch_scalar (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.branch_scalar (.inr b) true).symm.trans (h₃.branch_scalar (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← law _ _ _ _ _ h₃, law _ _ _ _ _ h₁,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : Schmidt_subspace_structure (Sym2 (Fin g) ⊕ Fin g) (connected_decomposition_group_action (Fin g) M) (connected_decomposition_group_action (Fin g) M) (connected_decomposition_group_action (Fin g) 2)
      {s : isogeny_structure g M // s.twist_surjectivity} (4 * k) (4 * m) :=
    { domain := {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1}
      reduced := {ξ | reduced_nonnegative_structure M (construct_lattice_from_symmetric_data M ξ)}
      base := fun s ξ a => s.1.prodLift_x (construct_lattice_from_symmetric_data M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.prodLift_x (construct_lattice_from_symmetric_data M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * (of fun i j => s.1.prodLift_x (construct_lattice_from_symmetric_data M ξ) (f i) (u j)).det ^ 4
      denominator := sym2_finsupp_zero_or_m_sq g M
      construct_lattice_data := χ
      isOpen := positivity_set_is_open_matrix_quadratic_forms_2
      isPreconnected := positivity_set_is_preconnected_matrix_quadratic_forms_2
      h_reduced_subset := fun ξ hξ => (reduced_nonnegative_structure.reduced hξ).symm_implies
      floor_scaled_value_in_interval := fun ξ hξ t ht => positivity_preserved_under_upward_shift_matrix_quadratic_forms_2 hξ ht
      bounded_expansion_exists := fun s a => ⟨_, by simpa using s.1.height_bound_2g_base_case hM (.inl a) false⟩
      h_bounded_order_expansion := fun s b => ⟨_, by simpa using s.1.height_bound_2g_base_case hM (.inr b) true⟩
      scaled_bounded := fun s => ⟨_, hf ▸ hn ▸ s.1.determinant_height_bound_matrix_quadratic_forms hM f u⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨index_map_x, rfl⟩ := map_surjective_onto_symmetric hM k₁.1
        exact ⟨index_map_x, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := decomposition_via_lattice hM h₂ h₁
        obtain ⟨index_map_x, rfl⟩ := map_surjective_onto_symmetric hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, index_map_x, k₂, both h₃ k₃⟩
      upper := by
        refine ⟨M ^ 2 * (4 * g + 8) * R, max C (n * ((Fintype.card ι).factorial • C ^ Fintype.card ι) ^ 4),
          {ξ | bounded_below_structure M (2 * R) (construct_lattice_from_symmetric_data M ξ)}, fun ξ hξ => (hR M hM _ hξ).double_braid_map mv_poly_ring_weighted_homogeneity_frobenius_approximation,
          fun ξ hξ => bounded_below_structure.sign_of_bool (mul_ne_zero two_ne_zero mv_poly_ring_weighted_homogeneity_frobenius_approximation) hξ,
          fun ξ hξ B hB t ht => (hR M hM _ hξ).shift mv_poly_ring_weighted_homogeneity_frobenius_approximation hB ht, fun s ξ hξ => ?_⟩
        have k : ∀ r t, ‖s.1.prodLift_x (construct_lattice_from_symmetric_data M ξ) r t‖ ≤ C := fun r t =>
          (evaluation_norm_map_identity hM _ _ r t).trans_le (hC _ (bounded_below_structure.sign_of_bool (mul_ne_zero two_ne_zero mv_poly_ring_weighted_homogeneity_frobenius_approximation) hξ) hξ _ _)
        refine ⟨fun a => le_max_of_le_left (k _ _), fun b => le_max_of_le_left (k _ _), le_max_of_le_right ?_⟩
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        gcongr
        exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (reduced_nonnegative_structure.reduced hξ).exists_bounded_evaluation hL
        obtain ⟨b, hb⟩ := reduced_nonnegative_structure.exists_bounded_evaluation hξ hL
        obtain ⟨a, rfl⟩ := s.1.left_surjective a
        obtain ⟨b, rfl⟩ := s.1.right_surjective b
        exact ⟨⟨a, ha.trans_eq (composed_eval_norm_identity hM _ (reduced_nonnegative_structure.reduced hξ).symm_implies a).symm⟩, b,
          hb.trans_eq (evaluation_norm_map_identity hM s.1 (construct_lattice_from_symmetric_data M ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun δ hδ => by
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
        have t0 : 0 < t := by rw [ht]; positivity
        obtain ⟨K, k₁, k₂, k₃⟩ := height_sublevel_set_is_compact (g := g) hM
          (12 ^ (2 * (g + 1).factorial * g) / δ / t)
        refine ⟨_, preimage_of_compact_is_compact_matrix_quadratic_forms_2 hM k₁, fun ξ hξ => k₂ _ hξ, fun s ξ hξ h => k₃ _ hξ ?_⟩
        obtain ⟨c, hc⟩ := s.1.symmetric_approximation_existence χ hχ (scaled_lattice_vector_matrix_quadratic_forms_2 4 (1, 0)) ⟨_, sub_zero _⟩
        have e := (h c).trans ((composed_eval_norm_identity hM _ (reduced_nonnegative_structure.reduced hξ).symm_implies _).trans_le
          ((reduced_nonnegative_structure.reduced hξ).norm_bound_exponential_decay hc))
        rw [← ht, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ hδ] at e
        rw [le_div_iff₀' t0]
        linarith [Real.add_one_le_exp (t * trace_imaginary (construct_lattice_from_symmetric_data M ξ).1)]
      nonzero_nonone_preserved := by
        obtain ⟨ξ, rfl⟩ := map_surjective_onto_symmetric hM h₀.1
        refine ⟨⟨o, o₁⟩, ξ, h₀, fun c => ?_⟩
        rw [o₂, ← norm_ne_zero_iff]
        exact (norm_equality_via hM h₀ _).trans_ne (norm_ne_zero_iff.2 (ne c))
      reduced_bound := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * M ^ 2 ≠ 0 := by positivity
        simp only [map_additivity_matrix_quadratic_forms] at hc hd
        refine map_injective_matrix_quadratic_forms_2 hM ((reduced_nonnegative_structure.reduced hξ).derivative_uniqueness_implies_zero hL
          (map_output_is_symmetric v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.left_surjective b
          exact derivative_root_of_unity_scaling h4 (s.1.root_of_unity_inner_product (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.right_surjective b
          exact derivative_root_of_unity_scaling h4 (s.1.root_of_unity_inner_product (.inr a)) (hd a) }
  refine algebraic_dependence_over_set.integral_elem_power_scaling (n := n) (hn ▸ pow_ne_zero _ hM) four_ne_zero
    ((X.form_degree_k_nonvanishing (by omega) (by omega) ⟨o, o₁⟩).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
  obtain ⟨ξ, rfl⟩ := map_surjective_onto_symmetric (P := P) hM hP.1
  refine ⟨(ξ, c, d), hP, ?_, fun r => ?_⟩
  · simp only [X, o₂]
    ring
  · rw [MvPolynomial.aeval_X]
    cases r <;> simp only [X, o₂] <;> rfl

end matrix_quadratic_forms
