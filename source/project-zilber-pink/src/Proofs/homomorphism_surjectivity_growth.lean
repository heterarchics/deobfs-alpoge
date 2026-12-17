import Proofs.nilpotent_matrix_exp

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module almost_complex_lattice_automorphic.transfer_structure_congruence IsUltrametricDist Filter Topology
open almost_complex_lattice_automorphic.E.p_adic_complete_regular hiding map_ad_map ring_hom_map_matVec_mul
open scoped almost_complex_lattice_automorphic.E.p_adic_complete_regular
open W (theta_functoriality integrality_conditions_main irreducibility_and_nonzero)
open frobenius_lift_framework (is_clearable_by_scaling)
variable {n N : ℕ} {D₀ D : data_bundle_almost_complex_lattice_automorphic} {ι α : compatible_embedding_structure D₀ D} {β : sq_matrix n ℚ}
theorem scalar_mul_matrix_map_commutes {K : Type} [Field K] [CharZero K] {a b : Type} (c : ℚ) (A : Matrix a b ℚ) : map_int_poly_to_rat K (c • A) = (c : K) • map_int_poly_to_rat K A :=
  Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem inverse_preserves_property_e7_padic_matrix_and_dense_action (h : is_clearable_by_scaling N β) : is_clearable_by_scaling N β⁻¹ :=
  let ⟨a, b, A, B, c, d⟩ := h
  ⟨a, (isUnit_nonsing_inv_det β b.isUnit).ne_zero, B, A, d, by rwa [nonsing_inv_nonsing_inv β b.isUnit]⟩
theorem divisor_preserves_property {M : ℕ} (h : is_clearable_by_scaling N β) (d : N ∣ M) (p : 0 < M) : is_clearable_by_scaling M β := by
  obtain ⟨k, rfl⟩ := d
  have e : frobenius_lift_framework.map_int_to_rat ((k : ℤ) • 1) = (k : ℚ) • (1 : sq_matrix n ℚ) := (int_matrix_to_R_smul _ _).trans (by rw [map_one, Int.cast_natCast])
  exact mul_one β ▸ norm_mul_product h ⟨Nat.pos_of_mul_pos_left p, by simp, _, _, e, by rwa [inv_one]⟩
theorem scaled_matrix_integrality_and_span (x : transfer_data_e7_padic_matrix_and_dense_action ι) {Y : ℕ} (b : theta_functoriality D₀ D ι 1 Y)
    (s : ∀ a, cast_vec_int_to_rat a ∈ Submodule.span ℤ {v | ∃ z x, E.commutant_of_lie_element D ⊤ z ∧ v = frobenius_lift_framework.map_int_to_rat z *ᵥ ι *ᵥ cast_vec_int_to_rat x}) {β : sq_matrix D.n ℚ} (a : D.Hom D β)
    (l : β ∈ height_inv_real_le_two D.L ℚ) (d : is_clearable_by_scaling N β) : theta_functoriality D₀ D (β * ι) N Y ∧ (∀ i j, ((β * ι) i j).den ∣ N) ∧
      (∀ ω ∈ W.commutant_of_lie_element D₀, ∃ ω' ∈ W.commutant_of_lie_element D, β * ι * ω = ω' * (β * ι) ∧ ι * ω = ω' * ι) ∧
      ∀ a, (N : ℚ) • cast_vec_int_to_rat a ∈ Submodule.span ℤ {v | ∃ z x, E.commutant_of_lie_element D ⊤ z ∧ v = frobenius_lift_framework.map_int_to_rat z *ᵥ (β * ι) *ᵥ cast_vec_int_to_rat x} := by
  obtain ⟨p, z, A, B, e, e'⟩ := d
  have i := mul_nonsing_inv β z.isUnit
  have c : ∀ X ∈ compose_single D.L ℚ, ∀ v, β *ᵥ X *ᵥ ι *ᵥ v = X *ᵥ (β * ι) *ᵥ v := fun X q v => by
    rw [mulVec_mulVec _ β, mem_congruent_subgroup_iff_approx.1 l X q, ← mulVec_mulVec, mulVec_mulVec v]
  have bounded_of_succ : ∀ i j, ((β * ι) i j).den ∣ N := fun i j => by
    have : transfer_structure_congruence.map_int_to_rat (A * x.J) = (N : ℚ) • (β * ι) := (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) e x.j).trans (Matrix.smul_mul _ _ _))
    rw [eq_div_of_mul_eq (Nat.cast_ne_zero.2 p.ne') ((mul_comm _ _).trans (congrFun₂ this i j).symm), ← Int.natCast_dvd_natCast]
    exact (show Rat.divInt ((A * x.J) i j) N = _ from Rat.divInt_eq_div _ _) ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨N, p, le_rfl, bounded_of_succ⟩, (rank_mul_eq_right_of_isUnit_det _ _ z.isUnit).trans b.2.1, x.log_house.mul a.1, fun y u =>
    matrix_product_composition_filtered_ring_approximation β ι y ▸ a.2 _ (b.2.2.2.1 y u), b.2.2.2.2.1, fun v _ => ?_⟩, bounded_of_succ, fun ω w => (x.exists_commute w).imp fun ω' q => ⟨q.1, by
      rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, centralizer_iff_commute_with_W.1 l _ q.1, Matrix.mul_assoc], q.2⟩, fun v => ?_⟩
  · rw [← one_mulVec v, ← i, ← mulVec_mulVec, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine x.top (fun X q v => ?_) _
    exact Submodule.subset_span ⟨X, v, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 q, c X q v⟩
  · rw [show (N : ℚ) • cast_vec_int_to_rat v = β.mulVecLin.restrictScalars ℤ (cast_vec_int_to_rat (B *ᵥ v)) from show _ = β *ᵥ _ by
      rw [embedding_mul_vec, show transfer_structure_congruence.map_int_to_rat B = _ from e', mulVec_mulVec, mul_smul_comm, i, smul_mulVec, one_mulVec], ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ (s _)
    rintro _ ⟨z, v, q, rfl⟩
    exact Submodule.subset_span ⟨z, v, q, c _ (integral_implies_rational q) _⟩
theorem rational_num_bound {l : ℕ} (h : 1 < l) (K Q c : ℕ) : ∃ m, 0 < m ∧ K * (Q * m) ^ c < l ^ m := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt c (Nat.one_lt_cast (α := ℝ).2 h)).const_mul (K * Q ^ c : ℝ)
  obtain ⟨m, a, b⟩ := ((eventually_gt_atTop 0).and (this.eventually_lt_const (u := 1) (by simp))).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), mul_assoc, ← mul_pow] at b
  exact ⟨m, a, by exact_mod_cast b⟩
variable {l : ℕ} [Fact l.Prime] {C₀ : D₀.galois_descent_data_approximation_admissibility} {C : D.galois_descent_data_approximation_admissibility} {k : vector_field_and_frame_conditions} {m : ℕ} {𝔥 : is_symplectic_form D.n ℚ_[l]} {ε : sq_matrix D.n ℚ_[l]}
theorem norm_bound_increases_exponent {d j c : ℕ} (h : is_clearable_by_scaling (d * l ^ j) β) (a : ‖le_pow_base_bound ℚ_[l] β‖ ≤ l ^ c) (b : ‖le_pow_base_bound ℚ_[l] β⁻¹‖ ≤ l ^ c) : is_clearable_by_scaling (d * l ^ c) β := by
  have q : ∀ (β : sq_matrix n ℚ) A, frobenius_lift_framework.map_int_to_rat A = ((d * l ^ j : ℕ) : ℚ) • β → ‖le_pow_base_bound ℚ_[l] β‖ ≤ l ^ c → ∃ A, frobenius_lift_framework.map_int_to_rat A = ((d * l ^ c : ℕ) : ℚ) • β :=
    fun β A e a => adic_norm_subgroup_structure.int (l := l) (evaluation_nonzero_etale_subring_valuation adic_norm_subgroup_structure.one_le_pow_2 (j := j) (A := (l ^ c : ℤ) • A) ((int_matrix_to_R_smul _ _).trans (by
      rw [show integer_cast_bound_at_level ℚ A = _ from e, smul_smul, smul_smul]; congr 1; push_cast; ring))) (by
        rw [map_q_matrix_smul, norm_smul, Rat.cast_natCast, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, mul_assoc]
        exact mul_le_one₀ (norm_natCast_le_one _ d) (by positivity) (inv_mul_le_one_of_le₀ a (by positivity)))
  obtain ⟨p, z, A, B, e, e'⟩ := h
  obtain ⟨A', f⟩ := q _ A e a
  obtain ⟨B', f'⟩ := q _ B e' b
  exact ⟨Nat.mul_pos (Nat.pos_of_mul_pos_right p) (one_le_pow_2 c), z, A', B', f, f'⟩
theorem exists_homomorphism_compatibility (triple_y_one_one_y_inv : homomorphism_compatibility) (a : D₀.Hom D α) {σ y u u'} {g : sq_matrix D₀.n ℚ_[l]} {g' : sq_matrix D.n ℚ_[l]} (p : C₀.is_Galois_equivariant_pair σ y y u) (q : C.is_Galois_equivariant_pair σ (integrality_conditions_main α y) (integrality_conditions_main α y) u')
    (t : structure_good_function u g) (t' : structure_good_function u' g') : ∃ β : compatible_embedding_structure D₀ D, D₀.Hom D β ∧ integrality_conditions_main α y = integrality_conditions_main β y ∧ g' * map_int_poly_to_rat ℚ_[l] α = map_int_poly_to_rat ℚ_[l] β * g := by
  obtain ⟨β, b, ⟨d, A, B, d0, e, e', c⟩, r⟩ := triple_y_one_one_y_inv D₀ D C₀ C σ α y y _ u u' a p q
  have := (padic_matrix_convergence.mul t' (.const A)).eq ((padic_matrix_convergence.const B).mul t) fun j => c _ (one_le_pow_2 j)
  rw [← integral_matrix_cast_to_l_adic, ← integral_matrix_cast_to_l_adic, e, e', scalar_mul_matrix_map_commutes, scalar_mul_matrix_map_commutes, Matrix.smul_mul, Matrix.mul_smul] at this
  exact ⟨β, b, r, smul_right_injective _ (by simpa using d0.ne') this⟩
theorem surjectivity_of_map_on_sets (triple_y_one_one_y_inv : homomorphism_compatibility) (poly_size_bound : central_element_commutation_transfer_structure_congruence) (opaque_implication_3 : diophantine_approximation_and_covering) (x : transfer_data_e7_padic_matrix_and_dense_action ι) (a : D₀.Hom D ι) {y} (theta_specialization : Top.complex_structure_matrix D₀ (D₀.minimal_sub_object y)) (h : C₀.monotone_predicate_le k y) {g' : sq_matrix D.n ℚ_[l]}
    (m : g' ∈ good_p_adic_elements l C k (integrality_conditions_main ι y)) : ∃ g ∈ good_p_adic_elements l C₀ k y, x.ex _ g = g' := by
  obtain ⟨u', ⟨σ, f, q⟩, t'⟩ := id m
  obtain ⟨u, p⟩ := (opaque_implication_3 D₀ C₀ k y h).2.1 σ f
  obtain ⟨g, t⟩ := coherent_sequence_yields_group_element (l := l) p
  have m' : g ∈ good_p_adic_elements l C₀ k y := ⟨u, ⟨σ, f, p⟩, t⟩
  obtain ⟨β, b, r, e⟩ := exists_homomorphism_compatibility triple_y_one_one_y_inv a p q t t'
  obtain rfl := fourier_expansion_as_linear_combination theta_specialization (matrix_action_agreement_on_domain a.1 b.1 r) fun ω w => (x.exists_commute w).imp fun ω' s => ⟨s.2, Matrix.map_injective Rat.cast_injective
    (show map_int_poly_to_rat ℚ_[l] _ = map_int_poly_to_rat ℚ_[l] _ by
      have : map_int_poly_to_rat ℚ_[l] (β * ω) * g = map_int_poly_to_rat ℚ_[l] (ω' * β) * g :=
        calc map_int_poly_to_rat ℚ_[l] (β * ω) * g = map_int_poly_to_rat ℚ_[l] β * (g * map_int_poly_to_rat ℚ_[l] ω) := by
              rw [matrix_map_rat_cast_mul, Matrix.mul_assoc, show g * map_int_poly_to_rat _ ω = map_int_poly_to_rat _ ω * g from implies_e7_padic_matrix_and_dense_action_2 poly_size_bound m' ω w]
          _ = g' * map_int_poly_to_rat ℚ_[l] (ι * ω) := by rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, matrix_map_rat_cast_mul]
          _ = _ := by rw [s.2, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, show g' * map_int_poly_to_rat _ ω' = map_int_poly_to_rat _ ω' * g' from implies_e7_padic_matrix_and_dense_action_2 poly_size_bound m ω' s.1, Matrix.mul_assoc, e,
              ← Matrix.mul_assoc, ← matrix_map_rat_cast_mul]
      simpa only [Matrix.mul_assoc, (stability_inverse (g_is_admissible m').1).1, Matrix.mul_one] using congrArg (fun A : algebraic_structure_data_centralizer_adjoin_approximation D.n D₀.n ℚ_[l] => A * g⁻¹) this)⟩
  exact ⟨g, m', x.ex_eq_ad_exp (centralizer_iff_padic_condition.1 (implies_e7_padic_matrix_and_dense_action_2 poly_size_bound m')) (centralizer_iff_padic_condition.1 (implies_e7_padic_matrix_and_dense_action_2 poly_size_bound m)) e⟩
theorem p_adic_norm_formula (m0 : galois_analytic_division_framework) {y} (h : ∀ g ∈ good_p_adic_elements l C k y, ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) (p : 0 < N) (d : 3 ∣ N) (d' : l ^ m ∣ N) (u) (q : rep_pair_admissibility C k y u) :
    ∀ γ ∈ atom_collection m 𝔥, ∃ γ' ∈ atom_collection m 𝔥, congruent_mod_n N (u N * γ.1) (γ'.1 * u N) := fun γ w => by
  obtain ⟨σ, f, r⟩ := id q
  obtain ⟨g, t⟩ := coherent_sequence_yields_group_element (l := l) r
  obtain ⟨x', v, r', c⟩ := (transfer_from_class C).tot N σ y y u p d r _ (group_action_preserves_subset w.1 (C.wf _ _ _ _ r).1)
  obtain ⟨β, b, -, c'⟩ := (m0 D (transfer_from_class C) σ y y u r).2.1 γ w.1 x' v r'
  have e := relation_M_transitive (approx_cong_mul (relation_M_symmetric c) congruent_mod_N_refl) (c' N p)
  obtain ⟨g, k, rfl⟩ := integral_unit_subgroup_surj (g_is_admissible ⟨u, q, t⟩)
  have gp : g ∈ matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥 := ⟨k, congruence_of_invariant_submodule (h _ ⟨u, q, t⟩)⟩
  have s := (nat_le_pow_T (by positivity)).2 (approximation_bound_from_coherent_sequence r t p d' congruent_mod_N_refl)
  have o : (teichmuller_to_units l β * g)⁻¹ * (g * teichmuller_to_units l γ) ∈ matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥 := close_elements_ratio_in_fixed_subgroup (mul_mem (comap_membership b) k) (mul_mem k (comap_membership w.1)) (by
    rw [Units.val_mul, Units.val_mul, teichmuller_to_units_val, teichmuller_to_units_val]
    refine three_way_shifted_sum (three_way_shifted_sum ?_ ((nat_le_pow_T (by positivity)).2 (equiv_mod_l_pow_iff_entrywise_bound.1 (approx_cong_of_dvd d' e)))) ?_
    · rw [padic_matrix_mul_map, ← sub_mul]; exact (fiber_norm_scaling (nz γ.1) _).trans s
    · rw [padic_matrix_mul_map, ← mul_sub]; exact (coordinate_cell (nz β.1) _).trans ((norm_sub_rev _ _).trans_le s))
  have := mul_mem (mul_mem (mul_mem gp (show teichmuller_to_units l γ ∈ _ from w.2)) (inv_mem o)) (inv_mem gp)
  rw [show g * teichmuller_to_units l γ * ((teichmuller_to_units l β * g)⁻¹ * (g * teichmuller_to_units l γ))⁻¹ * g⁻¹ = teichmuller_to_units l β by group] at this
  exact ⟨β, ⟨b, this⟩, e⟩
theorem conjugation_preserves_set_membership {γ : gl_int D.n} (w : γ ∈ D.tag_of 3) {x} (h : x ∈ D.X) {g} (m : g ∈ good_p_adic_elements l C k (multiplicative_action_instance γ x)) :
    zeta_eval_triple l γ⁻¹.1 * (g * zeta_eval_triple l γ.1) ∈ good_p_adic_elements l C k x :=
  let ⟨_, ⟨_, f, r⟩, t⟩ := m
  ⟨_, ⟨_, f, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ ((C.one x h _ fun _ => γ.1).2 ⟨γ, w, rfl, fun _ _ => congruent_mod_N_refl⟩) r)
    ((C.one _ (group_action_preserves_subset w h) x fun _ => γ⁻¹.1).2 ⟨γ⁻¹, inv_mem w, by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one], fun _ _ => congruent_mod_N_refl⟩)⟩,
    (padic_matrix_convergence.const _).mul (padic_matrix_convergence.mul t (.const _))⟩
variable (l) in
theorem lift_element_with_properties (ul : commutativity_condition) (x : transfer_data_e7_padic_matrix_and_dense_action ι) (a : D₀.Hom D ι) {γ : gl_int D₀.n} (w : γ ∈ D₀.tag_of 3) : ∃ γ' : gl_int D.n, weight_decomposition_proximity.parameterized_level_map γ' ∈ weight_decomposition_proximity.Q D ∧
    (weight_decomposition_proximity.parameterized_level_map γ').1 * ι = ι * frobenius_lift_framework.map_int_to_rat γ.1 ∧ (teichmuller_to_units l γ').1 = x.ex _ (zeta_eval_triple l γ.1) := by
  have q := component_in_rational ul w
  have i := x.exp_neg_exp_identity q (gl_int_to_matrix_R_inv γ).1
  have e := fun A => x.ex_base_change (Int.castRingHom ℚ) A
  have i' : x.ex ℤ γ.1 * x.ex ℤ γ⁻¹.1 = 1 := Matrix.map_injective (Int.castRingHom ℚ).injective_int
    (show Matrix.map _ _ = Matrix.map _ _ by rw [Matrix.map_mul, e, e, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  have y0_in_domain_X : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have r : x.ex ℚ (frobenius_lift_framework.map_int_to_rat γ.1) * ι = ι * frobenius_lift_framework.map_int_to_rat γ.1 := x.ex_right_commutes_with q
  have e' : (weight_decomposition_proximity.parameterized_level_map ⟨_, _, i', mul_eq_one_comm.1 i'⟩).1 = x.ex ℚ (frobenius_lift_framework.map_int_to_rat γ.1) := e _
  refine ⟨_, set_Q_membership (e' ▸ hom_of_invertible_with_X_condition (x.ex_preserves q (integral_matrix_maps_to_congruence_group two_pos w).1.1) i (a.2 _ y0_in_domain_X) ?_) (e' ▸ x.ex_in_integral_set q), e' ▸ r,
    (teichmuller_to_units_val _).trans (x.ex_base_change (Int.castRingHom ℚ_[l]) γ.1)⟩
  rw [show ι.map _ *ᵥ _ = integrality_conditions_main ι D₀.y₀ from rfl, ← matrix_product_composition_filtered_ring_approximation, r, matrix_product_composition_filtered_ring_approximation, action_of_embedding]
  exact a.2 _ (group_action_preserves_subset w y0_in_domain_X)
theorem idempotent_near_identity_in_set {c : ε ∈ compose_single D.L ℚ_[l]} {i : ε * ε = ε} (z : 0 < m) {u : bounded_at_level l D.L} (d : ‖ε * (u.1.1 - 1)‖ ≤ ‖(l : ℚ_[l])‖ ^ m) :
    schwarz_vanishing_approximation c i u ∈ matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥 := by
  rw [show ε * (u.1.1 - 1) = (schwarz_vanishing_approximation c i u).1 - 1 from show _ = term_soudpy ε _ - 1 by rw [term_soudpy]; noncomm_ring] at d
  obtain ⟨g', j, a, b⟩ := unit_near_one_has_bounded_inverse (d.trans_lt (pow_lt_one₀ height_zero_real.le height_one_real z.ne'))
  exact ⟨⟨idempotent_preserves_unitary c i u.2.1, a, Units.inv_eq_of_mul_eq_one_right j ▸ b⟩, congruence_perturbation (matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥).one_mem.2 d⟩
set_option maxHeartbeats 800000 in
theorem galois_descent (c : ε ∈ compose_single D.L ℚ_[l]) (i : ε * ε = ε) (e1 : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) {b t : weight_decomposition_proximity.algebraic_group_decomposition D.n} {γ : gl_int D.n}
    {ν g W v : gl_n_over_l D.n l} {κ G : sq_matrix D.n ℚ_[l]} {j d s : ℕ} (countable_alg_closed : b ∈ weight_decomposition_proximity.Q D) (finite_tiling_existence : t ∈ weight_decomposition_proximity.Q D) (h_ne : weight_decomposition_proximity.parameterized_level_map γ ∈ weight_decomposition_proximity.Q D) (t1 : t ≠ 1)
    (fourier_transform_sum_b_identity : is_clearable_by_scaling (l ^ j) b.1) (nb : ‖le_pow_base_bound ℚ_[l] b.1‖ ≤ l ^ j ∧ ‖le_pow_base_bound ℚ_[l] b.1⁻¹‖ ≤ l ^ j) (dt : is_clearable_by_scaling d t.1) (z : 0 < m) (three_p_pow_j_pos : m ≤ j)
    (matrix_right_inverse : ‖κ - 1‖ < ‖(l : ℚ_[l])‖ ^ m) (matrix_left_inverse : le_pow_base_bound _ b.1 = κ * G) (unit_shift_lemma : le_pow_base_bound _ b.1 * ε = κ * ε) (e : teichmuller_to_units l γ = ν * g * W * v)
    (hν : ν ∈ bounded_at_level l D.L) (n : ‖ν.1 - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (3 * j)) (hg : g ∈ bounded_at_level l D.L) (growth_subalgebra : g ∈ matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥) (matrix_map_subtype : Commute v (weight_decomposition_proximity.shifted_finsupp_construction l t))
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ T ∈ ({W * weight_decomposition_proximity.shifted_finsupp_construction l t * W⁻¹, (W * weight_decomposition_proximity.shifted_finsupp_construction l t * W⁻¹)⁻¹} : Set _), ‖G * g.1 * T.1 * (G * g.1)⁻¹‖ ≤ l ^ s) :
    b * weight_decomposition_proximity.parameterized_level_map γ * t * (b * weight_decomposition_proximity.parameterized_level_map γ)⁻¹ ∈ avg_det m 𝔥 (W * weight_decomposition_proximity.shifted_finsupp_construction l t * W⁻¹).1 c i (d * l ^ s) := by
  obtain ⟨κ', i_two_ge_one, -⟩ := unit_near_one_has_bounded_inverse (matrix_right_inverse.trans_le l_adic_norm_power_le_one)
  obtain ⟨κ, rfl⟩ := IsUnit.of_mul_eq_one _ i_two_ge_one
  obtain rfl : G = (κ⁻¹ * weight_decomposition_proximity.shifted_finsupp_construction l b).1 := ((Units.inv_mul_eq_iff_eq_mul κ).2 matrix_left_inverse).symm
  have q : weight_decomposition_proximity.shifted_finsupp_construction l (b * weight_decomposition_proximity.parameterized_level_map γ * t * (b * weight_decomposition_proximity.parameterized_level_map γ)⁻¹) = weight_decomposition_proximity.shifted_finsupp_construction l b * ν * g * (W * weight_decomposition_proximity.shifted_finsupp_construction l t * W⁻¹) * (weight_decomposition_proximity.shifted_finsupp_construction l b * ν * g)⁻¹ := by
    rw [map_mul, map_mul, map_inv, map_mul, show weight_decomposition_proximity.shifted_finsupp_construction l (weight_decomposition_proximity.parameterized_level_map γ) = _ from e, mul_assoc _ _ (weight_decomposition_proximity.shifted_finsupp_construction l t), mul_assoc _ v, matrix_map_subtype.eq]
    group
  have n1 : ‖(weight_decomposition_proximity.shifted_finsupp_construction l b * ν * (weight_decomposition_proximity.shifted_finsupp_construction l b)⁻¹).1 - 1‖ < 1 := by
    rw [show (weight_decomposition_proximity.shifted_finsupp_construction l b * ν * (weight_decomposition_proximity.shifted_finsupp_construction l b)⁻¹).1 - 1 = le_pow_base_bound _ b.1 * (ν.1 - 1) * le_pow_base_bound _ b.1⁻¹ by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← coe_units_inv, b.mul_inv, map_one]; rfl]
    refine ((norm_mul₃_le).trans (mul_le_mul (mul_le_mul nb.1 n (norm_nonneg _) (by positivity)) nb.2 (norm_nonneg _)
      (by positivity))).trans_lt (lt_of_eq_of_lt ?_ (pow_lt_one₀ (height_zero_real (l := l)).le height_one_real (z.trans_le three_p_pow_j_pos).ne'))
    have := (adic_norm_subgroup_structure.height_one_inv_le_two (l := l)).trans' one_pos
    rw [Padic.norm_p, inv_pow, inv_pow, pow_mul']
    field_simp
  obtain ⟨κ₁, inv_gamma_mul_eq_one, a1, a2⟩ := unit_near_one_has_bounded_inverse (norm_mul_close_to_one le_rfl n1 (matrix_right_inverse.trans_le l_adic_norm_power_le_one))
  rw [← Units.val_mul] at inv_gamma_mul_eq_one a1
  rw [← Units.inv_eq_of_mul_eq_one_right inv_gamma_mul_eq_one] at a2
  have compact_uniform_bound_adjoint_nilpotent_bilinear : ∀ T ∈ ({W * weight_decomposition_proximity.shifted_finsupp_construction l t * W⁻¹, (W * weight_decomposition_proximity.shifted_finsupp_construction l t * W⁻¹)⁻¹} : Set _),
      ‖(weight_decomposition_proximity.shifted_finsupp_construction l b * ν * g * T * (weight_decomposition_proximity.shifted_finsupp_construction l b * ν * g)⁻¹).1‖ ≤ l ^ s := fun T u => by
    have := extract_witness_from_existential_bounded_field_degree_framework T u
    rw [← Units.val_mul, ← coe_units_inv, ← Units.val_mul, ← Units.val_mul] at this
    rw [show weight_decomposition_proximity.shifted_finsupp_construction l b * ν * g * T * (weight_decomposition_proximity.shifted_finsupp_construction l b * ν * g)⁻¹ = weight_decomposition_proximity.shifted_finsupp_construction l b * ν * (weight_decomposition_proximity.shifted_finsupp_construction l b)⁻¹ * κ * (κ⁻¹ * weight_decomposition_proximity.shifted_finsupp_construction l b * g * T *
      (κ⁻¹ * weight_decomposition_proximity.shifted_finsupp_construction l b * g)⁻¹) * (weight_decomposition_proximity.shifted_finsupp_construction l b * ν * (weight_decomposition_proximity.shifted_finsupp_construction l b)⁻¹ * κ)⁻¹ by group]
    exact (fiber_norm_scaling a2 _).trans ((coordinate_cell a1 _).trans this)
  have d1 := norm_mul_product fourier_transform_sum_b_identity (unit_norm_one γ)
  refine ⟨mul_mem (mul_mem (mul_mem countable_alg_closed h_ne) finite_tiling_existence) (inv_mem (mul_mem countable_alg_closed h_ne)), fun z => t1 (conj_eq_one_iff.1 z),
    norm_bound_increases_exponent (j := j + j) ?_ ((congrArg (‖·.1‖) q).trans_le (compact_uniform_bound_adjoint_nilpotent_bilinear _ (.inl rfl))) ?_, ⟨_, Q_element_mapping countable_alg_closed⟩ * ⟨ν, hν⟩ * ⟨g, hg⟩,
    congrArg Units.val ((congrArg (· * _) q).trans (inv_mul_cancel_right _ _)), ?_⟩
  · have := norm_mul_product (norm_mul_product d1 dt) (inverse_preserves_property_e7_padic_matrix_and_dense_action d1)
    rwa [mul_one, mul_comm _ d, mul_assoc d, ← pow_add, ← Units.val_mul, ← coe_units_inv] at this
  · have := compact_uniform_bound_adjoint_nilpotent_bilinear _ (.inr rfl)
    rw [← conj_inv, ← q, ← map_inv] at this
    rwa [← coe_units_inv]
  · rw [map_mul, map_mul]
    refine mul_mem (mul_mem (idempotent_near_identity_in_set z ?_) (idempotent_near_identity_in_set z ((coordinate_cell e1 _).trans (n.trans (pow_le_pow_of_le_one height_zero_real.le height_one_real.le (by omega))))))
      ⟨scalar_mul_in_integral_subgroup e1 (norm_mul_le_one e1 growth_subalgebra.1.2.1) (norm_mul_le_one e1 growth_subalgebra.1.2.2), (scalar_mul_fixed_iff h).2 growth_subalgebra.2⟩
    rw [mul_sub, ← mem_congruent_subgroup_iff_approx.1 (Q_element_mapping countable_alg_closed).2 ε c, show (weight_decomposition_proximity.shifted_finsupp_construction l b).1 * ε = _ from unit_shift_lemma, mul_one, ← sub_one_mul]
    exact (fiber_norm_scaling e1 _).trans matrix_right_inverse.le
end almost_complex_lattice_automorphic.E7
