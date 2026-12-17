import Proofs.lifting_denominator_clearing

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.U
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers Matrix Set fast_growing_bounds_algebraic.U.minimal_idempotent_structure fast_growing_bounds_algebraic.K

theorem coeff_support_sigma_type_for_large_index (lv : F.theta_abelian_variety_heights) (D : data_bundle_almost_complex_lattice_automorphic) {i : ℕ} (l : 3 ^ (D.n * D.n) ≤ i) : witt_eval2_map_commute D.L D.y₀ (tag_of D.L D.y₀ 3) i := by
  classical
  refine ⟨fun γ g => gamma_in_level3_implies_L_property lv (M := 3) g, Finset.univ.image fun m : Fin D.n × Fin D.n → ZMod 3 => Classical.epsilon fun t : gl_int D.n =>
    preserves_structure D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = m, Finset.card_image_le.trans (by simpa using l),
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun p => (γ.1 p.1 p.2 : ZMod 3)), ?_⟩⟩
  suffices k : ∀ t : gl_int D.n, (preserves_structure D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) =
      fun p => (γ.1 p.1 p.2 : ZMod 3)) → t⁻¹ * γ ∈ D.tag_of 3 from k _ (Classical.epsilon_spec (p := fun t : gl_int D.n => preserves_structure D.L D.y₀ t ∧
        (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = fun p => (γ.1 p.1 p.2 : ZMod 3)) ⟨γ, g, rfl⟩)
  rintro t ⟨a, b⟩
  refine ((lv D 3).1 _).2 ⟨gamma_in_level3_implies_L_property lv (mul_mem (inv_mem (congruent_implies_filtration_one lv a)) (congruent_implies_filtration_one lv g)), fun i j => ?_⟩
  rw [Units.val_mul, ← t.inv_mul, ← Matrix.mul_sub, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun b (k, j))) _
theorem bounded_finiteness_monotone_increasing {n : ℕ} {L : structure_alt_jac n} {J Γ} {c c' : ℕ → ℕ} (h : bounded_finiteness_of_irreducible_components L J Γ c) (l : ∀ δ, c δ ≤ c' δ) : bounded_finiteness_of_irreducible_components L J Γ c' :=
  fun V v => ⟨(h V v).1, fun δ u => let ⟨a, b, d⟩ := (h V v).2 δ u; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z =>
    ⟨z.1.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t.2⟩, z.2⟩⟩⟩
theorem ackermann_bound_with_offset {b t x : ℕ} (h : b ≤ t) (l : x ≤ ack 21 t) : A 1 (x + b) ≤ ack 21 (t + 2) := by
  have := lt_ack_right 21 t
  refine (ack_le_ack (show 6 ≤ 20 by omega) (le_trans ?_ ((ack_mono_left _ (show 2 ≤ 20 by omega)).trans_eq
    (ack_succ_succ 20 t).symm))).trans_eq (ack_succ_succ 20 (t + 1)).symm
  simp only [ack_two]
  change _ ≤ 2 * ack 21 t + 3
  omega
theorem iterate_eq_power_99 {F : ℕ → ℕ} (g : fast_growing_structure F) (h : ∀ R, growth_param_conditions R → F R ≤ ack 18 R) {a y : ℕ} (b : growth_param_conditions a) (l : a + 99 ≤ y) (m : ℕ) :
    (fun d => iterate_99 F (d + a))^[m] y ≤ ack 21 (y + m) := by
  induction m with
  | zero => exact (lt_ack_right _ _).le
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := lt_ack_right 21 (y + m)
    obtain ⟨z, e⟩ : ∃ z, ack 21 (y + m) = z + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have b' : growth_param_conditions (z + 1 + a) := b.trans le_add_self
    have k : ∀ j, (sc_from_growth g b').tower_10_pow_100 j ≤ ack 19 (z + 1 + a + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
      ((sc_from_growth g b').bounded_succ_instance j).trans_le ((h _ ((sc_from_growth g b').f_preserves_bound j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
    refine (g.mono.iterate 99 (Nat.add_le_add_right (ih.trans_eq e) a)).trans ((k 99).trans (((ack_mono_right 19 (le_trans ?_
      (ack_mono_left z (show 2 ≤ 20 by omega)))).trans_eq (ack_succ_succ 19 z).symm).trans_eq
        ((congrArg (ack 20) e.symm).trans (ack_succ_succ 20 _).symm)))
    simp only [ack_two]
    omega

theorem rational_vector_in_submodule (fx : approximation_growth_bounds.symplectic_structure) (lv : F.theta_abelian_variety_heights) (sp : sl2_decomposition_existence) (witt_ideal : lie_ideal_nerette_bound) (alternating_form : bounded_equivalence_instance_one) : U.iterated_bound_conclusion := fun conditional_select main_convergence_proved m_divisible_by_three fintype_index mv F ok weight_div_mul_left n L J Γ s m submatrix_2 i => by
  have g := ok.to_onnf_abbrev.1.tofast_growing_structure
  have b : growth_param_conditions (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (sc_from_growth g b).tower_10_pow_100 i := fun i => le_self_add.trans ((sc_from_growth g b).up (Nat.zero_le i))
  have subspace_rank_closure : ∀ i, choice_admissibility L ((sc_from_growth g b).tower_10_pow_100 i) := fun i => ⟨submatrix_2.1.trans (o i), fun a j k => (submatrix_2.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', delta_x_expansion_sum, delta_eq_difference⟩ := ok.y0_in_domain_X n L _ b (subspace_rank_closure 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : data_bundle_almost_complex_lattice_automorphic, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ delta_x_expansion_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : bounded_integral_element_bounded_integrality D ((sc_from_growth g b).tower_10_pow_100 1) := ⟨(sc_from_growth g b).f_preserves_bound 1, subspace_rank_closure 1, delta_eq_difference⟩
  have l : OpSubgroupStructure 3 ((sc_from_growth g b).tower_10_pow_100 1) := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  obtain ⟨S, N, implies_E⟩ := universal_constructible_structure_exists ok.product_height
  have up : ∀ j, F ((sc_from_growth g b).tower_10_pow_100 1) ≤ (sc_from_growth g b).tower_10_pow_100 (2 + j) := fun j => ((sc_from_growth g b).bounded_succ_instance 1).ge.trans (sc_from_growth g b).up
  have u0 := fun j => (ok.to_onnf_abbrev.1.f_i_nonzero _).trans (up j)
  obtain ⟨n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := N.nm D 3 _ sd l
  have : sc_reaches_class (sc_from_growth g b) ((S.C D).r 3) 2 := ⟨n1.trans (u0 0)⟩
  have : sc_reaches_class (sc_from_growth g b) D.n 0 := ⟨(subspace_rank_closure 0).1⟩
  have : sc_reaches_class (sc_from_growth g b) (A 27 ((sc_from_growth g b).tower_10_pow_100 2)) 5 := ⟨construct_submodule_family g b 2 3 le_rfl⟩
  have monomial_to_poly := ((S.C D).base 3 three_pos dvd_rfl).1.model
  obtain ⟨α, a1, a2, a3⟩ := G.algebra_map_preserves_structure (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.to_onnf_abbrev D D α 0 3 3 _ sd sd l l a1 (fun _ => idempotent_is_integral sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have dg := good_triples_height.A.parametric_algebraic_dependence.mono ((good_triples_height.A.fiber_card_bound_and_dim_bound fx monomial_to_poly (δ := (sc_from_growth g b).tower_10_pow_100 6) (lt_def_2 ((sc_from_growth g b).f_preserves_bound 2) (count_in_set _ _ _) (count_in_set _ _ _) witt_ideal alternating_form
    (fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer gp (u0 0)) monomial_to_poly) (count_in_set _ _ _) (count_in_set _ _ _) (V := D.X) ⟨∅, nofun, by simp⟩).2 _
      ⟨⟨((sp S D).sub _ (sp S D).top).1, subset_rfl⟩, fun _ u _ => u.2⟩) (ω' := (sc_from_growth g b).tower_10_pow_100 15) (by rw [good_triples_height.A.ceil_t_pow]; exact count_in_set _ _ _)
  have f1 : Monotone fun d => iterate_99 F (d + (sc_from_growth g b).tower_10_pow_100 1) := fun _ _ h => g.mono.iterate 99 (Nat.add_le_add_right h _)
  have f2 : Monotone fun δ => (fun d => iterate_99 F (d + (sc_from_growth g b).tower_10_pow_100 1))^[3 * (sc_from_growth g b).tower_10_pow_100 15 + 9] (δ + (sc_from_growth g b).tower_10_pow_100 15) :=
    fun _ _ h => f1.iterate _ (Nat.add_le_add_right h _)
  obtain ⟨a, x1, r, θ, ζ, -, c0_prime_bound, n0_times_c0_cubed_bound⟩ := weight_div_mul_left D _ 3 _ sd (implies_E D) l
  obtain ⟨one_le_y_x, T, y2, h_zero_set_cover⟩ := ((mv _ _ J m _ delta_x_expansion_sum).1 Γ s id).1 i
  refine ((mv _ _ J m _ delta_x_expansion_sum).1 Γ s _).2 (bounded_finiteness_monotone_increasing (fintype_index _ _ _ D.mem _ Γ _ _ ((sc_from_growth g b).f_preserves_bound 15) (coeff_support_sigma_type_for_large_index lv D (count_in_set _ _ _)) ⟨one_le_y_x, T, y2.trans (o 15), h_zero_set_cover⟩
    (fun _ _ h => ack_mono_right 6 (Nat.add_le_add_right (f2 h) _)) (m_divisible_by_three D _ _ _ r θ ζ a ((sc_from_growth g b).f_preserves_bound 15)
      ⟨n1.trans (u0 13), shift_two.imp fun _ k => ⟨k.1.trans (u0 13), k.2⟩, degree_triple, integral_element_ring_monotone square_cubic_bound (u0 13), triple_product_cubic_bound⟩ (x1.trans (up 13)) f2 (G.monotone_in_bound_lifting_and_denominator_clearing c0_prime_bound (up 13)) n0_times_c0_cubed_bound
      (main_convergence_proved D _ _ _ ((sc_from_growth g b).f_preserves_bound 15) (count_in_set _ _ _) dg f1 (fun x => (infl_bound_via_A g (by omega) x).trans (g.mono.iterate 99 le_self_add))
        (conditional_select F ok D _ _ sd (implies_E D))))) fun δ => ?_)
  have b' : growth_param_conditions (δ + s + 65536) := le_add_self
  have : sc_reaches_class (sc_from_growth g b') ((sc_from_growth g b).tower_10_pow_100 15) 15 := ⟨g.mono.iterate 15 (Nat.add_le_add_right le_add_self _)⟩
  have : sc_reaches_class (sc_from_growth g b') δ 0 := ⟨le_self_add.trans le_self_add⟩
  have : sc_reaches_class (sc_from_growth g b') (A 1 (δ + (sc_from_growth g b).tower_10_pow_100 15)) 17 := ⟨construct_submodule_family g b' 16 1 (count_in_set _ _ _)⟩
  refine (ackermann_bound_with_offset (by omega) (ackermann_bound_with_offset (by omega) (iterate_eq_power_99 g ok.to_onnf_abbrev.2 ((sc_from_growth g b).f_preserves_bound 1) ((count_in_set (sc_from_growth g b) _ 15).trans le_add_self) _))).trans
    ((ack_mono_right 21 (((count_in_set (sc_from_growth g b') _ 99).trans (G.ackermann_bounded_rank g ok.to_onnf_abbrev.2 _ b')).trans ?_)).trans_eq (ack_succ_succ 21 _).symm)
  exact ((ack_mono_right 20 (le_trans (by omega) (add_add_one_le_ack 21 (δ + s)))).trans_eq (ack_succ_succ 20 _).symm).trans
    (ack_succ_right_le_ack_succ_left 21 _)

end fast_growing_bounds_algebraic.U
