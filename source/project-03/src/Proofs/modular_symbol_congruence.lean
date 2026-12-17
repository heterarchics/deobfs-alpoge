import Proofs.theta_shift_galois
import Proofs.lattice_basis_function
import Proofs.torsion_classification
import Proofs.field_degree_discriminant_bound

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T vanishing_ideal_cone_geometry sigma_decomposition_and_lattice lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion Matrix Filter Topology

variable {g m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {σ : RingAut ℂ}

theorem sigma_scales_basis_element (s : symmetric_positive_definite_imaginary Ω) {a a'} {d : ℂ} (h : ∀ b, σ (one_point_coords m Ω a b) = d * one_point_coords m Ω a' b) :
    sigma_equiv_mod_lattice (discrete_gaussian_lattice m Ω) σ (affine_transform Ω a) (affine_transform Ω a') := by
  simp only [s.gaussian_power_formula, Pi.smul_apply, smul_eq_mul, map_mul] at h
  exact ⟨_, funext fun b => ((eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _))).2 (h b)).trans (by
    rw [← mul_assoc d, ← mul_assoc]
    rfl)⟩

theorem scaling_preserves_relation_matrix_quadratic_forms {k : ℕ} (k₀ : k ≠ 0) {z w} (h : sigma_equiv_mod_lattice (discrete_gaussian_lattice (4 * k) Ω) σ z w) :
    sigma_equiv_mod_lattice (discrete_gaussian_lattice 4 Ω) σ (k • z) (k • w) := by
  have lt (a : Fin 4) : k * a < 4 * k := by nlinarith [a.2, k₀.bot_lt]
  have sub (b : connected_decomposition_group_action (Fin g) 4) : ∃ b', ∀ z, discrete_gaussian_lattice 4 Ω (k • z) b = discrete_gaussian_lattice (4 * k) Ω z b' := by
    refine ⟨(fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩), fun z => ?_⟩
    rw [discrete_gaussian_lattice, discrete_gaussian_lattice, show scaled_base_point (m := 4 * k) _ = scaled_base_point b by ext <;> simp only [scaled_base_point] <;> push_cast <;> field_simp,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, Nat.cast_mul, mul_assoc]
  refine h.imp fun c hc => funext fun b => ?_
  obtain ⟨b', e⟩ := sub b
  rw [Pi.smul_apply, e, e]
  exact congrFun hc b'

theorem E_invariant_under_U_mod_lattice {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors (Fin g) → algebraic_closure_Q_galois_stabilizer_arithmetic} (h : theta_function_axiomatization 2 E θ) {U : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)} (m₀ : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ → U a - a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _) {a b} (ha : m • a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _) (hb : m • b ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _) :
    E (alternating_dot_product (U a) (U b)) = E (alternating_dot_product a b) := by
  have key {a} (ha : m • a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry (Fin g)) : ∃ y ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _, U a = a + (2 * m) • y := by
    obtain ⟨b, rfl⟩ := divisibility_existence (m := 2 * m) (by positivity) a
    exact ⟨_, hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha),
      by rw [smul_sub, add_sub_cancel, map_nsmul]⟩
  obtain ⟨x, hx, p⟩ := key ha
  obtain ⟨y, hy, q⟩ := key hb
  obtain ⟨r, -, e₁, -⟩ := integral_lattice_valuation.integral_pair_integer_invariant ha hy
  obtain ⟨s, -, e₂, -⟩ := integral_lattice_valuation.integral_pair_integer_invariant hx hb
  obtain ⟨t, -, e₃, -⟩ := integral_lattice_valuation.integral_pair_integer_invariant hx hy
  rw [p, q, ← mul_one (E (alternating_dot_product a b)), ← exponential_even_integer_one h (r + s + 2 * m ^ 2 * t), ← h.add]
  congr 1
  simp only [antisymmetric_bilinear_lattice.bilinear_form_equals_definition, map_add, map_nsmul, LinearMap.smul_apply, LinearMap.add_apply] at e₁ e₂ e₃ ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ ⊢
  push_cast
  linear_combination 2 * e₁ + 2 * e₂ + 4 * m ^ 2 * e₃

variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e} {hσ : ∀ z ∈ K, σ (e z) = e z}

open CategoryTheory in
theorem torsion_point_lift (t : periodicity_data_structure A Ω j) {n : ℕ} {a'} (h : j (n • a') = 0) : ∃ a, j (n • a) = 0 ∧ tau_power_action A hσ (j a) = j a' := by
  obtain ⟨a, ha⟩ := t.surjective_cover (tau_power_action A (σ := σ.symm) (fun z m => σ.symm_apply_eq.2 (hσ z m).symm) (j a'))
  refine ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, h, map_zero], ?_⟩
  rw [ha]
  refine kz_exponential_property.tree_truncation_data.ext ?_
  change kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (σ : ℂ →+* ℂ) ≫ kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (σ.symm : ℂ →+* ℂ) ≫ (j a').additive_spec_hom_left_component = _
  rw [← Category.assoc, ← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp]
  simp

theorem torsion_implies_equivalence (t : periodicity_data_structure A Ω j) (h : ∀ (n : ℕ) a a', n ≠ 0 → j (n • a) = 0 → tau_power_action A hσ (j a) = j a' →
    sigma_equiv_mod_lattice (discrete_gaussian_lattice 4 Ω) σ (affine_transform Ω a) (affine_transform Ω a')) {a a'} (p : tau_power_action A hσ (j a) = j a') :
    sigma_equiv_mod_lattice (discrete_gaussian_lattice 4 Ω) σ (affine_transform Ω a) (affine_transform Ω a') := by
  have s := t.sg
  obtain ⟨Λ, -, joint_vanishing_ideal⟩ := exists_perfect_closure_with_property s
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  obtain ⟨q, hq⟩ := t.automorphism_preserves_structure hσ (P a')
  have key : ∀ i l, q (P a') i * discrete_gaussian_lattice 4 Ω (P a') l = q (P a') l * discrete_gaussian_lattice 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (joint_vanishing_ideal.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (rational_points_dense_complex_exponential_fundamentals a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨⟨n, v, n₀, r⟩, _, w⟩ => ?_)
    obtain ⟨k, k₀, hk⟩ := t.ker.2
    obtain ⟨b₀, z, y⟩ := torsion_point_lift (hσ := hσ) t (n := k * n) (a' := b) (by
      rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, r, hk _ (mem_lattice_iff_exists_index.2 ⟨v, rfl⟩)])
    obtain ⟨d, hd⟩ := w _ _ y (by rw [hP])
    obtain ⟨c, hc⟩ := h _ _ _ (mul_ne_zero k₀ n₀) z y
    have d0 : d ≠ 0 := fun z => (ring_aut_preserves_property (teichmuller_lift_degree_bound s) σ).ne b₀ (by rw [hd, z, zero_smul])
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun hc i
    simp only [s.gaussian_power_formula, map_mul, e2, Pi.smul_apply, smul_eq_mul] at e1
    refine mul_left_cancel₀ d0 ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← e1, ← e1, hP]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (s.even_index_theta_nonzero (m := 4) (by decide) four_ne_zero a')
  refine sigma_scales_basis_element s (d := d * q (P a') l / one_point_coords 4 Ω a' l) fun i => ?_
  rw [congrFun hd i, div_mul_eq_mul_div, eq_div_iff hl, s.gaussian_power_formula, ← hP]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, mul_left_comm (q _ i), key, mul_left_comm _ (q _ l), ← mul_assoc]

theorem main_congruence_result_matrix_quadratic_forms [NumberField K] (t : periodicity_data_structure A Ω j) (principal : ∀ l, j (energy_vector l) = 0) {M : ℕ} (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M)
    (root : σ (ex (1 / 8)) = ex (1 / 8)) (fixed : ∀ P, (4 * M ^ 2) • P = 0 → tau_power_action A hσ P = P) :
    (∀ b : connected_decomposition_group_action (Fin g) M, σ (bilinear_form_evaluation_matrix_quadratic_forms b) = bilinear_form_evaluation_matrix_quadratic_forms b) ∧
      ∀ a a', tau_power_action A hσ (j a) = j a' → sigma_equiv_mod_lattice (discrete_gaussian_lattice M Ω) σ (affine_transform Ω a) (affine_transform Ω a') := by
  have s := t.sg
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨_, _, X, π, sc_iterate_predicate, rfl, hπ⟩ := existence_of_number_field_model t hε
  obtain ⟨γ, hγ⟩ := ring_aut_extends_to_group_action e hσ
  have inj := kz_exponential_property.map_injective_for_fields A (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl
  have ker (a) : j a = 0 ↔ a ∈ polarization_lattice g := ⟨fun h => t.ker.1 h, fun h => (mem_lattice_iff_exists_index.1 h).elim fun l q => q ▸ principal l⟩
  have act (Q : kz_exponential_property.main_structure_unitary_approximation_setup A) : tau_power_action A hσ (kz_exponential_property.tree_truncation_data.map A e rfl Q) = kz_exponential_property.tree_truncation_data.map A e rfl (γ • Q) :=
    (is_fourier_type.module_map_composition_commutes rfl _ _ (ring_aut_fixes_composite_map hσ) Q).trans (is_fourier_type.module_map_composition_commutes (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * M ^ 2) (Q : kz_exponential_property.main_structure_unitary_approximation_setup A) (h : n • Q = 0) : γ • Q = Q := inj ((act Q).symm.trans
    (fixed _ (d.elim fun c q => by rw [← map_nsmul, q, mul_nsmul, h, nsmul_zero, map_zero])))
  have zero (a) (h : a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _) : π (1 • a) = 0 := inj (by rw [one_smul, hπ, map_zero, ker, lattice_membership_iff_rational_lattice]; exact h)
  obtain ⟨c, θ, half_dim_intersection, law⟩ := (sc_iterate_predicate.constant_color_count one_ne_zero zero).C_measure_equals
  replace law := law γ (sc_iterate_predicate.restrict_to_left_component one_ne_zero zero (e.injective (by rw [← hγ, hε]; simpa using root))
    (fix ((z_sub_x_ne_zero.trans (dvd_pow_self M two_ne_zero)).mul_left 4)))
  have left_mult_conjugation := X.mollified_convolution_smooth_mollification.left_mult_conjugation 2 le_rfl
  have up {m n : ℕ} {a : pair_of_rational_vectors (Fin g)} (d : m ∣ n) (h : m • a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _) : n • a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one {N : ℕ} {U : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)} (u : ∀ a, (4 * M ^ 2 * N) • a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ → Unit →
      γ • π a = π (U a)) (a) (h : (4 * M ^ 2) • a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _) : U a - a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ := sc_iterate_predicate.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← u a (up (dvd_mul_right _ _) h) (),
      fix dvd_rfl _ (by rw [← map_nsmul, ← zero _ h, one_smul]), sub_self])
  have c₀ : c ≠ 0 := (nonvanishing_bilinear_form half_dim_intersection 0).elim fun _ => left_ne_zero_of_mul
  have mem (a) : affine_transform X.Ω a ∈ torsion_subgroup_M X.Ω ↔ j a = 0 := by
    rw [ker, mem_lattice_iff_exists_index]
    exact ⟨fun ⟨l, q⟩ => ⟨_, P.injective (by rw [hP, ← q]; exact (matrix_column_identity_galois_lattice_torsion _ l).symm)⟩,
      fun ⟨l, q⟩ => ⟨Sum.elim l.1 l.2, q ▸ (matrix_column_identity_galois_lattice_torsion _ _).symm⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {a} (h : j (n • a) = 0) : ∃ b, replace_form b = a := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation
    ((mem_lattice_iff_exists_index.1 ((ker _).1 h)).elim fun l q => ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n a).trans q⟩)
  have val (m a b) : one_point_coords m X.Ω (replace_form a) b = c * e (theta_term_vanishing_ideal_cone_geometry m ε θ a b) := by
    rw [← polarization_lattice_membership.evaluation_identity_theta_term, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, map_mul, half_dim_intersection.ex, half_dim_intersection.sc_nnreal, mul_left_comm]
  have tor {m : ℕ} (h : Even m) (m₀ : m ≠ 0) : complex_analytic_structure e (torsion_subgroup_M X.Ω) (discrete_gaussian_lattice m X.Ω) :=
    have k := module_property_of_basis_function s h m₀
    ⟨k.1, k.2, k.4, k.3, k.5, fun z n n₀ q => by
      obtain ⟨a, rfl⟩ := P.surjective z
      rw [← map_nsmul, hP, mem] at q
      obtain ⟨a, rfl⟩ := rat n₀ q
      exact ⟨_ * c, theta_term_vanishing_ideal_cone_geometry m ε θ a, hP ▸ ((eq_inv_smul_iff₀ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _)).2 (s.gaussian_power_formula m (replace_form a)).symm).trans
        (funext fun b => by rw [Pi.smul_apply, val]; exact (mul_assoc _ _ _).symm)⟩⟩
  have fin {m : ℕ} (h : Even m) (d : m ∣ M) (n : ℕ) (a a') (n₀ : n ≠ 0) (q : j (n • a) = 0)
      (p : tau_power_action A hσ (j a) = j a') : sigma_equiv_mod_lattice (discrete_gaussian_lattice m X.Ω) σ (affine_transform X.Ω a) (affine_transform X.Ω a') := by
    have m₀ := ne_zero_of_dvd_ne_zero M₀ d
    obtain ⟨a, rfl⟩ := rat n₀ q
    replace q := up (dvd_mul_left n (4 * M ^ 2)) (scalar_mul_lattice_membership_equiv.1 ((ker _).1 q))
    obtain ⟨U, ⟨-, u₁⟩, sum_problem_instance_parameters⟩ := law (4 * M ^ 2 * n) (by positivity)
    refine (sigma_equiv_lattice_coset (tor h m₀) (sigma_scales_basis_element s (a' := replace_form (U a)) (d := σ c / c) fun b => ?_)).2 (by
      rw [← hP, ← map_sub, hP, mem, map_sub, ← p, ← hπ, ← hπ, act]
      exact sub_eq_zero.2 (congrArg _ (sum_problem_instance_parameters a q ()).symm))
    obtain ⟨y, y₁, y₂, y₃⟩ := linear_map_decomposition_sigma_decomposition_and_lattice left_mult_conjugation m₀ (fun x k => one sum_problem_instance_parameters x
      (up (mul_dvd_mul (by decide) (pow_dvd_pow_of_dvd d 2)) k)) (integer_valued_sequences.smul_representative_mem m₀ b)
    have countable_alg_closed := up ((d.trans (dvd_pow_self M two_ne_zero)).mul_left 4 |>.mul_right n) (integer_valued_sequences.smul_representative_mem m₀ b)
    have semiconj_map : (4 * M ^ 2 * n) • m • a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ := by rw [smul_comm]; exact nsmul_mem q m
    have perm_cond_apply := (linear_form_preservation s one_ne_zero).affine_transform (m • U a + scaled_rational_vector_pair b) y y₁
    beta_reduce at perm_cond_apply
    rw [half_dim_intersection.sc_nnreal, half_dim_intersection.sc_nnreal, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at perm_cond_apply
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, theta_term_vanishing_ideal_cone_geometry, theta_term_vanishing_ideal_cone_geometry, map_mul γ.1,
      (u₁ _ countable_alg_closed).2 _ semiconj_map, (u₁ _ (by rw [smul_add]; exact add_mem semiconj_map countable_alg_closed)).1, map_add, map_nsmul, y₂, ← add_assoc, perm_cond_apply,
      ← mul_assoc, ← left_mult_conjugation.add, ← mul_one (ε (alternating_dot_product (scaled_rational_vector_pair b) _)), ← y₃, ← left_mult_conjugation.add]
    congr 4
    simp only [alternating_dot_product, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (m • U a).1,
      dotProduct_comm (m • U a).2]
    ring
  have ev : Even M := even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)
  refine ⟨fun b => ?_, fun a a' p => ?_⟩
  · have := NeZero.mk M₀
    obtain ⟨U, ⟨-, u₁⟩, sum_problem_instance_parameters⟩ := law (4 * M ^ 2 * 1) (by positivity)
    have d : M ∣ 4 * M ^ 2 * 1 := ⟨4 * M, by ring⟩
    rw [show bilinear_form_evaluation_matrix_quadratic_forms b = e (ε (alternating_dot_product (scaled_rational_vector_pair (b.1, 0)) (scaled_rational_vector_pair (0, b.2)))) by
      simp [hε, bilinear_form_evaluation_matrix_quadratic_forms, alternating_dot_product, scaled_rational_vector_pair, scaled_base_point, embed_real_to_complex_complex_exponential_fundamentals, dotProduct], hγ, (u₁ _ (up d (integer_valued_sequences.smul_representative_mem M₀ _))).2 _
      (up d (integer_valued_sequences.smul_representative_mem M₀ _)), E_invariant_under_U_mod_lattice left_mult_conjugation M₀ (fun x k => one sum_problem_instance_parameters x (up ⟨2, by ring⟩ k)) (integer_valued_sequences.smul_representative_mem M₀ _)
      (integer_valued_sequences.smul_representative_mem M₀ _)]
  obtain ⟨φ, hφ⟩ : ∃ φ, ring_aut_compatibility (Λ := torsion_subgroup_M X.Ω) (discrete_gaussian_lattice M X.Ω) σ φ := by
    refine torsion_character_quotient_representation.quotient_endomorphism_existence (tor ev M₀) hγ (fun z n n₀ q => ?_) fun w w' n n₀ q q' => ?_
    · obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', ha⟩ := t.surjective_cover (tau_power_action A hσ (j a))
      rw [← map_nsmul, hP, mem] at q
      exact ⟨_, hP ▸ fin ev dvd_rfl n _ _ n₀ q ha.symm⟩
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    rw [← map_nsmul, hP, mem] at q q'
    obtain ⟨a, ha, ha'⟩ := torsion_point_lift (hσ := hσ) t q
    obtain ⟨b, hb, hb'⟩ := torsion_point_lift (hσ := hσ) t q'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨fin ev dvd_rfl n _ _ n₀ ha ha', fin ev dvd_rfl n _ _ n₀ hb hb', fin ev dvd_rfl n _ _ n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩
  have four := torsion_implies_equivalence t (fin (by decide) (.trans (by decide) z_sub_x_ne_zero)) p
  obtain ⟨k, rfl⟩ := (show 4 ∣ 8 by decide).trans z_sub_x_ne_zero
  have k₀ := right_ne_zero_of_mul M₀
  obtain ⟨z, hz⟩ : ∃ z, k • z = affine_transform X.Ω a :=
    ⟨(k : ℂ)⁻¹ • _, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀)]⟩
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (φ z)
  rw [← hz] at four ⊢
  refine hφ _ _ ?_
  rw [QuotientAddGroup.mk_nsmul, map_nsmul, ← hw, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem]
  exact (sigma_equiv_lattice_coset (tor (by decide) four_ne_zero) (scaling_preserves_relation_matrix_quadratic_forms k₀ (hφ _ _ hw.symm))).1 four

end matrix_quadratic_forms
