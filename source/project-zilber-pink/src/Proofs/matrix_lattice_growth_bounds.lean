import Proofs.descent_approximation_framework
import Proofs.galois_analytic_approximation
import Proofs.int_rat_matrix_embedding

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.analytic_root_selection
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 Matrix Filter Topology MvPolynomial
open W (integrality_conditions_main denominators_bounded_by over_morphism_component_properties)
open matrix_determinant_diophantine_approximation (poly_degree_bound_structure filtration_pair)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)
open transfer_structure_congruence (map_int_to_rat embedding_mul_vec)
variable {D : data_bundle_almost_complex_lattice_automorphic} {β β' : sq_matrix D.n ℚ} {d d' M : ℕ}

theorem span_element_scaling (h : ∀ i j, (β i j).den ∣ d) : ∃ A : sq_matrix D.n ℤ, map_int_to_rat A = (d : ℚ) • β := by
  choose c hc using h
  refine ⟨of fun i j => c i j * (β i j).num, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, hc i j, Nat.cast_mul, smul_eq_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  simp
theorem matrix_conjugate (h : ∀ x, β * ad D.L ℚ x = ad D.L ℚ (β *ᵥ x) * β) (im : (map_to_real_x β).mulVec '' D.X = D.X) (i : β * β' = 1) (i' : β' * β = 1)
    (a : ∀ i j, (β i j).den ∣ d) (b : ∀ i j, (β' i j).den ∣ d') {γ} (g : γ ∈ D.tag_of (M * (d * d'))) :
    ∃ δ ∈ D.tag_of M, gl_int_to_matrix_R ℝ δ * map_to_real_x β = map_to_real_x β * gl_int_to_matrix_R ℝ γ := by
  obtain ⟨A, a⟩ := span_element_scaling a
  obtain ⟨B, b⟩ := span_element_scaling b
  have o : ∀ (c : ℕ) (Z : sq_matrix D.n ℤ), map_int_to_rat (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • map_int_to_rat Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.tag_of (M * (d * d')), ∃ G : sq_matrix D.n ℤ, congruent_mod_n M G 1 ∧ map_int_to_rat G = β * int_vec_to_rat γ * β' := fun γ g => by
    choose Z z using (((field_property_instance D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : int_vec_to_rat γ = map_int_to_rat (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg map_int_to_rat (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : map_int_to_rat G * β = β * int_vec_to_rat γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := norm_injective (by
    rw [mul_integral_extension_automorphism_2, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show int_vec_to_rat γ * int_vec_to_rat γ⁻¹ = 1 from (gl_int_to_matrix_R_inv γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have property_N := (((field_property_instance D _).1 γ).1 g).1
  have s' : gl_int_to_matrix_R ℝ (⟨G, G', gg, mul_eq_one_comm.1 gg⟩ : gl_int D.n) * map_to_real_x β = map_to_real_x β * gl_int_to_matrix_R ℝ γ := by
    have q : ∀ γ : gl_int D.n, gl_int_to_matrix_R ℝ γ = map_to_real_x (int_vec_to_rat γ) := fun γ => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [q, q, ← rat_det_mul, ← rat_det_mul]; exact congrArg map_to_real_x s
  refine ⟨_, ((field_property_instance D M).1 _).2 ⟨⟨fun x => norm_injective ?_, ?_⟩, c⟩, s'⟩
  · rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, ad_compatibility_int_rational, ad_compatibility_int_rational, embedding_mul_vec, f]
    exact height_mul_le_add_height_log_max_one_inequalities (equiv_inverse_is_equiv h i i') (height_mul_le_add_height_log_max_one_inequalities ((field_property_instance D M).2 γ property_N).2.2.1 h) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ property_N.2).trans im))
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) s').trans (mulVec_mulVec _ _ _).symm)
theorem evaluation_preserves_set_membership {g : sq_matrix D.n ℝ} (h : ∀ y ∈ D.X, g *ᵥ y ∈ D.X) {f : vec_2 D.n ℝ → ℂ} (m : f ∈ D.tempered_analytic_functions) (a : D.smooth_decay_condition fun y => f (g *ᵥ y)) :
    (fun y => f (g *ᵥ y)) ∈ D.tempered_analytic_functions := by
  obtain ⟨-, C, k, b⟩ := m
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨a, |C| * (1 + A) ^ k, k, fun y hy => (b _ (h y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)
theorem group_action_jet_smoothness (proj_second_component : matrix_determinant_diophantine_approximation.domain_regular_axiom) (tr : matrix_determinant_diophantine_approximation.lie_algebra_padic_definitions) (D : data_bundle_almost_complex_lattice_automorphic) (α : sq_matrix D.n ℚ) (N : ℕ) (h : D.matroid_isomorphism D α) (a : denominators_bounded_by N α) (b : denominators_bounded_by N α⁻¹) :
    ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ M k f, D.symplectic_change_of_basis M k f →
      (D.symplectic_change_of_basis (M * q) k fun y => j y ^ k * f (integrality_conditions_main α y)) ∧ ∃ g, D.symplectic_change_of_basis (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (integrality_conditions_main α y) := by
  obtain ⟨d, d0, d1, a⟩ := a
  obtain ⟨d', h_finrank_nonneg_2, valuation_ring_result_2, b⟩ := b
  obtain ⟨α', i, i'⟩ := full_rank_square_matrix_invertible h.1 h.2.1
  rw [inv_eq_right_inv i] at b
  have v : ∀ y, map_to_real_x α' *ᵥ map_to_real_x α *ᵥ y = y := fun y => by rw [mulVec_mulVec, ← rat_det_mul, i', coe_matrix_one, one_mulVec]
  obtain ⟨commutator_maps_B_to_L, -, -, ho, j, delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := tr D D (map_to_real_x α) ⟨(rank_of_isUnit _ (mulVec_injective_iff_isUnit.1 (equiv_implies_bijective_and_image_containment h).1.1)).trans
    (Fintype.card_fin _), rfl, hom_equivariance_of_ad h.2.2, h.2.2.2 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V⟩
  have im_zero_is_lipschitz : (map_to_real_x α').mulVec '' D.X = D.X := by
    conv_lhs => rw [← commutator_maps_B_to_L.image_eq, Set.image_image]
    simp only [v, Set.image_id']
  have ring_int_embedding : ∀ y ∈ D.X, j y ≠ 0 := fun y m z => ((proj_second_component D y m).2.2.1 y m).2.1 (by rw [(proj_second_component D y m).2.1, ← (h_main_implication y m).1, z]; simp)
  have co : ∀ {L} γ, ∀ δ ∈ D.tag_of L, gl_int_to_matrix_R ℝ δ * map_to_real_x α = map_to_real_x α * gl_int_to_matrix_R ℝ γ → ∀ y ∈ D.X, multiplicative_action_instance δ (map_to_real_x α *ᵥ y) = map_to_real_x α *ᵥ multiplicative_action_instance γ y ∧
      D.twisted_determinant (gl_int_to_matrix_R ℂ δ) (map_to_real_x α *ᵥ y) * j y = j (multiplicative_action_instance γ y) * D.twisted_determinant (gl_int_to_matrix_R ℂ γ) y := fun γ δ m e y hy => by
    have u := (((field_property_instance D _).1 δ).1 m).1
    have := (commutator_prop_imp _ _ e).2.2 ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.galois_fixed_point_implies_condition u, fun y hy => u.2.le ⟨y, hy, rfl⟩⟩ y hy
    simp only [matrix_determinant_diophantine_approximation.real_part_of_2i_mu, gl_int_to_matrix_R, Matrix.map_map, Function.comp_def, Complex.ofReal_intCast] at this
    exact ⟨(mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm), this⟩
  refine ⟨d * d', fun y => (j y)⁻¹, Nat.mul_pos d0 h_finrank_nonneg_2, (Nat.mul_le_mul d1 valuation_ring_result_2).trans_eq (sq N).symm, fun y m => inv_ne_zero (ring_int_embedding y m),
    fun M k f m => ⟨⟨(symplectic_family_condition D).mul_mem ((symplectic_family_condition D).pow_mem delta_eq_difference k) (evaluation_preserves_set_membership commutator_maps_B_to_L.mapsTo m.1 ((ho f).1 m.1.1)), fun γ g y hy => ?_⟩,
      fun x => (j ^ k * f) (map_to_real_x α' *ᵥ x), ⟨?_, fun δ g x hx => ?_⟩, fun y hy => ?_⟩⟩
  · obtain ⟨δ, g', e⟩ := matrix_conjugate h.2.2.1 commutator_maps_B_to_L.image_eq i i' a b g
    obtain ⟨e1, e2⟩ := co γ δ g' e y hy
    have z := ring_int_embedding _ (((((field_property_instance D _).1 γ).1 g).1).2.le ⟨y, hy, rfl⟩)
    show _ * f (map_to_real_x α *ᵥ _) = _ * (_ * f (map_to_real_x α *ᵥ _))
    rw [← e1, m.2 δ g' _ (commutator_maps_B_to_L.mapsTo hy), eq_mul_inv_iff_mul_eq₀ (ring_int_embedding y hy) |>.2 e2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow,
      mul_assoc (j _), inv_mul_cancel_left₀ z]
  · have u := (symplectic_family_condition D).mul_mem ((symplectic_family_condition D).pow_mem delta_x_expansion_sum k) m.1
    exact evaluation_preserves_set_membership (fun y hy => im_zero_is_lipschitz.le ⟨y, hy, rfl⟩) u ((ho _).2 (by simpa only [v] using u.1))
  · obtain ⟨y, hy, rfl⟩ := commutator_maps_B_to_L.surjOn hx
    obtain ⟨γ, g', e⟩ := matrix_conjugate (equiv_inverse_is_equiv h.2.2.1 i i') im_zero_is_lipschitz i' i b a (mul_comm d d' ▸ g)
    obtain ⟨e1, e2⟩ := co γ δ g (by
      rw [← mul_one (map_to_real_x α * _), ← coe_matrix_one, ← i', rat_det_mul, mul_assoc, ← mul_assoc (gl_int_to_matrix_R ℝ γ), e, ← mul_assoc, ← mul_assoc, ← rat_det_mul, i, coe_matrix_one,
        one_mul]) y hy
    simp only [e1, v, Pi.mul_apply, Pi.pow_apply]
    rw [m.2 γ g' y hy, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, e2]
  · show _ = _ * (j ^ k * f) (map_to_real_x α' *ᵥ map_to_real_x α *ᵥ y)
    rw [v, Pi.mul_apply, Pi.pow_apply, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero k (ring_int_embedding y hy))]

theorem directional_derivative_via_chart_jacobian_chart_auxiliary (hc : Lie.main_structural_properties) (D : data_bundle_almost_complex_lattice_automorphic) (y) (hy : y ∈ D.X) : ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.tag_of 3, p.2 = multiplicative_action_instance γ p.1 → γ = 1 := by
  obtain ⟨C, C0, h⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.galois_coefficient_uniform_bound (D := D) hc
  obtain ⟨B, hB⟩ := exists_nat_ge (C * ((1 + (‖y‖ + 1)) * (1 + (‖y‖ + 1))))
  have f : {γ : gl_int D.n | ∀ i j, γ.1 i j ∈ Set.Icc (-B : ℤ) B}.Finite := (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
    Set.finite_Icc (-B : ℤ) B).preimage (f := fun γ : gl_int D.n => γ.1) Units.val_injective.injOn
  filter_upwards [(eventually_all_finite f).2 fun γ _ => eventually_all.2 fun n : y - multiplicative_action_instance γ y ≠ 0 =>
    (show ContinuousAt (fun p : vec_2 D.n ℝ × vec_2 D.n ℝ => p.2 - gl_int_to_matrix_R ℝ γ *ᵥ p.1) (y, y) by fun_prop).eventually_ne n,
    (continuousAt_fst.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖)),
    (continuousAt_snd.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖))] with p a b c m γ g e
  refine congrArg Subtype.val (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r field_property_instance dvd_rfl hy ⟨γ, g⟩ (by_contra fun n => a γ (fun i j => abs_le.1 ?_)
    (sub_ne_zero.2 (Ne.symm n)) (sub_eq_zero.2 e)))
  have := h γ (((field_property_instance D 3).1 γ).1 g).1 _ m i j
  rw [← e] at this
  exact_mod_cast this.trans (le_trans (by gcongr) hB)

theorem homogeneous_poly_eval_growth_bound {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ} (h : P.IsHomogeneous k) (v : ι → ℂ) :
    ‖eval v P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * ‖v‖ ^ k := by
  rw [eval_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m a => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [h.degree_eq_sum_deg_support a, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
theorem root_bound_from_coefficient_inequalities {n : ℕ} {a : ℕ → ℂ} {c : ℕ → ℝ} {z : ℂ} {t : ℝ} (t0 : 0 ≤ t) (c0 : ∀ m, 0 ≤ c m) (h : ∀ m, ‖a m‖ ≤ c m * t ^ (n - m))
    (e : ∑ m ∈ Finset.range n, a m * z ^ m + z ^ n = 0) : ‖z‖ ≤ (∑ m ∈ Finset.range n, c m + 1) * t := not_lt.1 fun l => by
  have s := mul_nonneg (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) => c0 m) t0
  rw [add_mul, one_mul] at l
  have z0 : 0 < ‖z‖ := by linarith
  have : ‖z‖ ^ n * ‖z‖ ≤ ‖z‖ ^ n * ((∑ m ∈ Finset.range n, c m) * t) := by
    conv_lhs => rw [← norm_pow, eq_neg_of_add_eq_zero_right e, norm_neg, ← norm_mul, Finset.sum_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun m k => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 k)
    have := h m
    have u : t ^ r ≤ ‖z‖ ^ r := pow_le_pow_left₀ t0 (by linarith) r
    have := c0 m
    rw [show m + r + 1 - m = r + 1 by omega] at *
    calc _ = ‖a m‖ * (‖z‖ ^ m * ‖z‖) := by rw [norm_mul, norm_mul, norm_pow, mul_assoc]
      _ ≤ c m * (‖z‖ ^ r * t) * (‖z‖ ^ m * ‖z‖) := by gcongr; exact le_trans ‹_› (by rw [pow_succ]; gcongr)
      _ = _ := by ring
  linarith [le_of_mul_le_mul_left this (pow_pos z0 n)]
theorem growth_bound_via_nonvanishing_function_nine_iteration_approximation (bs : divisibility_base_property) (proper_subgroup_existence : descent_approximation_framework.matrix_interpolation_property_descent_approximation_framework) (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (κ : Type) [Fintype κ] (u : vec_2 D.n ℝ → κ → ℂ) (kappa_injective : 0 < k)
    (h : ∀ j f, D.symplectic_change_of_basis 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j) : (∀ y ∈ D.X, u y ≠ 0) ∧
    ∀ Γ Y j f, filtration_pair D Γ Y → poly_degree_bound_structure D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  obtain ⟨w, w_is_grade_zero, triple_y_one_one_y_inv⟩ := b.full
  choose C hC using fun i => h w (fun y => θ y i ^ k) (mul_comm w k ▸ (triple_y_one_one_y_inv k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  have t : ∀ y ∈ D.X, ‖θ y‖ ^ k ≤ ‖C‖ * ‖u y‖ ^ w := fun y hy => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity)
    (Nat.cast_pos.2 kappa_injective)).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _)
      (by positivity) (Nat.cast_pos.2 kappa_injective)).2 (by
        rw [Real.rpow_natCast, ← norm_pow]
        exact (hC i y hy).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm C i)) (by positivity))))
      |>.trans' (Real.rpow_natCast _ _).ge
  refine ⟨fun y hy z => b.model.ne y hy (by simpa [z, w_is_grade_zero.ne', kappa_injective.ne'] using (t y hy).antisymm (by simp [z, w_is_grade_zero.ne'])),
    fun Γ Y j f l s => ?_⟩
  obtain ⟨A, -, hA⟩ := proper_subgroup_existence D 3 w r θ three_pos dvd_rfl w_is_grade_zero (fun i => mul_one w ▸ (triple_y_one_one_y_inv 1 _).2 ⟨X i, isHomogeneous_X ℂ i, by simp⟩)
    fun k f m => let ⟨_, p, e⟩ := (triple_y_one_one_y_inv k f).1 m; ⟨_, fun y hy => e y hy ▸ homogeneous_poly_eval_growth_bound p _⟩
  have fx : ∀ y ∈ D.X, y ∈ W.symplectic_structure D (over_morphism_component_properties 1) := fun y m => ⟨m, by rw [show over_morphism_component_properties 1 = 1 from coe_matrix_one, one_mulVec]⟩
  have m := (symplectic_family_condition D).pow_mem (show f ∈ D.tempered_analytic_functions from ⟨s.1.1, s.1.2.imp fun _ h => h.imp fun _ h y m => h y (fx y m)⟩) w
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := hA Γ Y (k * j) (f ^ w) l ⟨⟨m.1, m.2.imp fun _ h => h.imp fun _ h y m => h y m.1⟩, fun γ g c y m => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ g c y m, mul_pow, ← pow_mul, mul_comm w]⟩
  obtain ⟨B, e_base_sequence, hB⟩ := A.mulVecLin.toContinuousLinearMap.bound
  obtain ⟨E, mu_prime_at_base, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖f y ^ w‖ ≤ E * ‖A *ᵥ θ y‖ ^ (k * j) := ⟨_, by positivity, fun y hy =>
    root_bound_from_coefficient_inequalities (a := fun m => eval (A *ᵥ θ y) (P.coeff m)) (n := P.natDegree) (by positivity)
      (fun m => Finset.sum_nonneg fun μ (_ : μ ∈ (P.coeff m).support) => norm_nonneg ((P.coeff m).coeff μ))
      (fun m => by rw [← pow_mul, mul_comm (k * j)]; exact homogeneous_poly_eval_growth_bound (p2 m).1 _) (by
        simpa [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.leadingCoeff] using two_pow_le_ack_three y hy)⟩
  refine ⟨E * (B ^ k * ‖C‖) ^ j + 1, fun y hy => le_of_pow_le_pow_left₀ w_is_grade_zero.ne' (by positivity) ?_⟩
  have a : ‖A *ᵥ θ y‖ ≤ B * ‖θ y‖ := hB _
  have := t y hy
  calc _ ≤ E * (B * ‖θ y‖) ^ (k * j) := (norm_pow _ _).ge.trans ((hE y hy).trans (by gcongr))
    _ ≤ E * (B ^ k * (‖C‖ * ‖u y‖ ^ w)) ^ j := by rw [pow_mul, mul_pow]; gcongr
    _ = E * (B ^ k * ‖C‖) ^ j * (‖u y‖ ^ j) ^ w := by ring
    _ ≤ _ := by
      rw [mul_pow _ _ w]; gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) w_is_grade_zero.ne')

end fast_growing_bounds_algebraic.irreducible_triple_structure.analytic_root_selection
