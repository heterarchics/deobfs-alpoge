import Proofs.ackermann_function_growth
import Proofs.ackermann_valuation_transfer
import Proofs.diophantine_approx_bounds_2
import Proofs.adjoint_action_invariance
import Proofs.coherent_approximation

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.algebraic_integrality_bounds
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K Matrix Filter Topology
variable {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ}
theorem finsupp_of_tuple : {p : sq_matrix D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x}.Countable := by
  have : SecondCountableTopology (sq_matrix D.n ℂ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℂ))
  have := (discreteTopology_subtype_iff (S := {p : sq_matrix D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x})).2 fun p ⟨a, b⟩ => by
    have k : Continuous fun x : sq_matrix D.n ℂ => (1 - (x - p) * (x - p)).det :=
      (continuous_const.sub ((continuous_id.sub continuous_const).matrix_mul (continuous_id.sub continuous_const))).matrix_det
    refine inf_principal_eq_bot.2 (eventually_nhdsWithin_iff.2 (((k.continuousAt (x := p)).eventually_ne (y := 0) (by simp)).mono
      fun x n m ⟨a', b'⟩ => m (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 n.isUnit).mul_left_eq_zero.1 ?_))))
    have c : p * x = x * p := galois_descent_framework.adjoint_action_invariant_subspace.is_idempotent_adjoint_compatible.special_perm_commutes_with_product b b'
    have e1 : x * (x * p) = x * p := by rw [← mul_assoc, a']
    have e2 : p * (x * p) = x * p := by rw [← c, ← mul_assoc, a]
    simp only [mul_sub, sub_mul, mul_one, a, a', c, e1, e2]
    abel
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
theorem idempotent_entries_bounded (h : bounded_integral_element_bounded_integrality D R) {p : sq_matrix D.n ℂ} (a : p * p = p) (b : ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x) (i j) : vanishing_ideal_cone_geometry (A 4 R) (p i j) := by
  have : bounded_by_s_class (iterated_ack_right_bound h.1) D.L 0 := ⟨h.2.1⟩
  have d : complex_invariance (A 1 R) fun q : Unit × sq_matrix D.n ℂ => q.2 * q.2 = q.2 ∧ ∀ x, ad D.L ℂ x * q.2 = q.2 * ad D.L ℂ x := valuation_bound_implies_coverage h.1
  have c : to_lex_ordering ℂ (sq_matrix D.n ℂ) ≤ A 1 R := ackermann_bound_index_leq_A1 h.1 _
  have r : triangular_group_structure ℂ (A 2 (A 1 R)) () p := ((holds_free_lattice_evaluation.main_K_tensor_ranking_instance Unit _ _ ((sc_from_ack_two h.1).f_preserves_bound 1) (Nat.zero_le _) c _ d () () p ⟨a, b⟩).2 finsupp_of_tuple).1
  rw [tower_additivity] at r
  have t : coordinate_integrality ℂ (A 1 (A 3 R)) p := holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit _ _ ((sc_from_ack_two h.1).f_preserves_bound 3) (Nat.zero_le _) (c.trans (ackermann_level_ordering (by omega) R)) _ _ (·.elim) r
  rw [tower_additivity] at t
  exact t (i, j, ())
theorem idempotent_entries_bounded_over_field (h : bounded_integral_element_bounded_integrality D R) {k : Type} [Field k] (f : k →+* ℂ) {p : sq_matrix D.n k} (c : galois_descent_framework.adjoin_generator_algebraic_structure.is_idempotent_adjoint_compatible p) (i j) : vanishing_ideal_cone_geometry (A 4 R) (p i j) :=
  P.height_of_map_injective f (idempotent_entries_bounded h (c.map f).id (fun x => ((c.map f).r x).trans ((c.map f).l x).symm) i j)
theorem twenty_bounded (central_idempotent_axioms_conclusion : galois_descent_framework.central_idempotent_axioms) : entrywise_bound_from_embedding (A 20) := fun _ R _ h e i j => elem_pred_monotone (idempotent_entries_bounded_over_field h Complex.ofRealHom (galois_descent_framework.convergent_subalgebra_idempotent.e_is central_idempotent_axioms_conclusion e) i j) (ackermann_level_ordering (by omega) R)

theorem rel {ι τ : Type} [Fintype ι] (b : growth_param_conditions R) (l : Fintype.card (Option ι) ≤ R) (w : Option ι → τ → ℚ) (hw : ∀ o t, vanishing_ideal_cone_geometry R (w o t))
    {c : ι → ℚ} (e : ∀ t, ∑ j, c j * w (some j) t = w none t) :
    ∃ c : ι → ℚ, (∀ t, ∑ j, c j * w (some j) t = w none t) ∧ ∀ j, ∃ z : ℤ, ((A 1 R).factorial : ℚ) * c j = z := by
  have u : ∀ x : Option ι → ℚ, (∀ l ∈ Set.range fun t o => (w o t : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔
      ∀ t, w none t * x none + ∑ j, w (some j) t * x (some j) = 0 := fun x => Set.forall_mem_range.trans (forall_congr' fun t => by
    rw [dotProduct, Fintype.sum_option]; norm_cast)
  obtain ⟨x, ⟨x1, c0_prime_bound⟩, n0_times_c0_cubed_bound⟩ := (holds_free_lattice_evaluation.property_implies_bounded_rational_solution_existence (Option ι) R (Set.range fun t o => (w o t : ℂ)) b l (by
    rintro _ ⟨t, rfl⟩ o; exact P.algebraic_element_preserved_forward (Rat.castHom ℂ) (hw o.1 t))).2 (.X none) (by
      rw [MvPolynomial.totalDegree_X]; exact le_trans (by norm_num) b) ⟨fun o => o.elim (-1) c, (u _).2 fun t => by
        simp only [Option.elim, mul_comm (w _ t), e]; ring, by simp⟩
  rw [MvPolynomial.eval_X, Rat.cast_ne_zero] at n0_times_c0_cubed_bound
  choose y hy using fun o => (⟨_, (Rat.den_eq_one_iff _).1 (c0_prime_bound o).1⟩ : ∃ z : ℤ, (z : ℚ) = x o)
  refine ⟨fun j => -x (some j) / x none, fun t => ?_, fun j => ?_⟩
  · refine mul_right_cancel₀ n0_times_c0_cubed_bound ?_
    rw [eq_neg_of_add_eq_zero_left ((u x).1 x1 t), Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  · have a := (c0_prime_bound none).2
    rw [← hy] at a n0_times_c0_cubed_bound
    have a' : |y none| ≤ A 1 R := by exact_mod_cast a
    obtain ⟨q, hq⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (Int.cast_ne_zero.1 n0_times_c0_cubed_bound))
      (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le a'))))
    refine ⟨-(q * y (some j)), ?_⟩
    show _ * (-x (some j) / x none) = _
    rw [← Int.cast_natCast, hq, ← hy none, ← hy (some j)]
    push_cast
    field_simp
theorem submodule_span_bounded_generators {n b : ℕ} {Γ : Subgroup (gl_int n)} (nb : n ≤ b) (index_three : 1 ≤ b) (gen : Γ ≤ Subgroup.closure {γ ∈ Γ | pure_shimura_bounds_composite_structure b γ}) :
    Submodule.span ℚ ((fun γ => int_vec_to_rat γ - 1) '' (Γ : Set (gl_int n))) ≤
      Submodule.span ℚ ((fun γ => int_vec_to_rat γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (n * n + 1) : ℕ)}) := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Submodule ℚ (sq_matrix n ℚ), ∀ k, W k =
    Submodule.span ℚ ((fun γ => int_vec_to_rat γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (k + 1) : ℕ)}) := ⟨_, fun _ => rfl⟩
  have monomial_to_poly : Monotone W := fun k l q => by
    rw [hW, hW]
    exact Submodule.span_mono (Set.image_mono fun γ m => ⟨m.1, fun i j => (m.2 i j).trans
      (Int.ofNat_le.2 (Nat.pow_le_pow_right (Nat.mul_pos index_three index_three) (Nat.succ_le_succ q)))⟩)
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ : ∃ k ≤ n * n, W (k + 1) ≤ W k := by_contra fun z => by
    have a : ∀ k ≤ n * n + 1, k ≤ Module.finrank ℚ (W k) := fun k => k.rec (fun _ => Nat.zero_le _) fun k ih l =>
      (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (monomial_to_poly k.le_succ) fun q => z ⟨k, by omega, q⟩))
    have := (a _ le_rfl).trans (Submodule.finrank_le _)
    simp [Module.finrank_matrix] at this
  have st : ∀ s ∈ Γ, (∀ i j, |s.1 i j| ≤ b) → ∀ γ, int_vec_to_rat γ - 1 ∈ W k → int_vec_to_rat (s * γ) - 1 ∈ W k := fun s m q γ x => by
    have s1 : int_vec_to_rat s - 1 ∈ W k := monomial_to_poly k.zero_le (by
      rw [hW]
      exact Submodule.subset_span ⟨s, ⟨m, fun i j => (q i j).trans (Int.ofNat_le.2 (by simpa using Nat.le_mul_self b))⟩, rfl⟩)
    have id : ∀ γ, int_vec_to_rat (s * γ) - 1 = int_vec_to_rat s * (int_vec_to_rat γ - 1) + (int_vec_to_rat s - 1) := fun γ => by
      rw [show int_vec_to_rat (s * γ) = int_vec_to_rat s * int_vec_to_rat γ from L.gl_int_to_matrix_R_mul _ _, mul_sub, mul_one, sub_add_sub_cancel]
    have : W k ≤ (W k).comap (LinearMap.mulLeft ℚ (int_vec_to_rat s)) := (hW k).trans_le (Submodule.span_le.2 (by
      rintro _ ⟨δ, ⟨d1, d2⟩, rfl⟩
      refine (Submodule.add_mem_iff_left _ s1).1 ((id δ).subst (motive := (· ∈ W k)) (matrix_left_inverse ?_))
      rw [hW]
      refine Submodule.subset_span ⟨s * δ, ⟨mul_mem m d1, fun i j => ?_⟩, rfl⟩
      rw [Units.val_mul, mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
        (mul_le_mul (q i l) (d2 l j) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
      rw [Finset.card_fin, nsmul_eq_mul, pow_succ' (b * b) (k + 1), ← mul_assoc]
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ nb)))
    rw [id]
    exact add_mem (this x) s1
  rw [← hW]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, m, rfl⟩
  refine monomial_to_poly matrix_right_inverse (Subgroup.closure_induction_left (p := fun γ _ => int_vec_to_rat γ - 1 ∈ W k) ?_ (fun s a γ _ => st s a.1 (fun i j => (a.2 i j).1) γ)
    (fun s a γ _ => st _ (inv_mem a.1) (fun i j => (a.2 i j).2) γ) (gen m))
  rw [show int_vec_to_rat (1 : gl_int n) = 1 from L.gl_int_to_matrix_R_one, sub_self]
  exact zero_mem _
open galois_descent_framework in
theorem existence_bounded_exponent (le_H_plus_one_times_pi : F.gram_matrix_determinant) (extract_witness_from_existential_bounded_field_degree_framework : special_submodule_idempotent.orbit_boundedness) (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (el : group_action_closure_axioms) (fx : unique_fixed_point_nearby) (iterated_power_tower_bounded_height_finiteness : idempotent_commutation_property_galois_descent_framework) (field_descent_valuation_3 : F.field_descent_valuation) (field_special_element_in_closure : F.special_element_in_closure)
    (h : bounded_integral_element_bounded_integrality D R) (gen : bounded_group_generation D 3 R) {e} (he : idempotent_projection D e) : ∃ N₀, 0 < N₀ ∧ N₀ ≤ A 7 R ∧ good_pair_approximation.approximation_property.approximation_property_approximation_property_3 D e N₀ := by
  obtain ⟨V, t, s, sp⟩ := extract_witness_from_existential_bounded_field_degree_framework D 3 three_pos dvd_rfl
  obtain ⟨π, p, t_is_divisible_by_p⟩ := good_pair_approximation.linear_map_lift le_H_plus_one_times_pi term_soudpy central_idempotent_axioms_conclusion he t s
  have r1 : 1 ≤ R := le_trans (by norm_num) h.1
  obtain ⟨g, g1, g2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    ((fun γ => int_vec_to_rat γ - 1) '' {γ ∈ D.tag_of 3 | ∀ i j, |γ.1 i j| ≤ ((R * R) ^ (D.n * D.n + 1) : ℕ)})
  have derivation_expansion := fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2.ge (submodule_span_bounded_generators h.2.1.1 r1 gen.1 (sp _ (t_is_divisible_by_p (Pi.single i 1)))))
  have weight_div_mul_left := (Submodule.finrank_le (Submodule.span ℚ ((fun γ => int_vec_to_rat γ - 1) '' {γ ∈ D.tag_of 3 | ∀ i j, |γ.1 i j| ≤
    ((R * R) ^ (D.n * D.n + 1) : ℕ)}))).trans_eq (show _ = D.n * D.n by simp [Module.finrank_matrix])
  choose γ h_gamma_lt h_intro_104 using g1
  have : bounded_by_s_class (iterated_ack_right_bound h.1) D.L 0 := ⟨h.2.1⟩
  have n1 : D.n * D.n + 1 ≤ A 1 R := ackermann_bound_index_leq_A1 h.1 _
  have shift_two : (R * R) ^ (D.n * D.n + 1) ≤ A 1 R := ackermann_bound_index_leq_A1 h.1 _
  have degree_triple : vanishing_ideal_cone_geometry (A 1 R) (transpose_relation D.L ℂ).det := elem_pred_monotone (K.cons_bit (K := ℂ) (iterated_ack_right_bound h.1) 99 (b := (transpose_relation D.L ℂ).det) (by decide) ()) (iterated_ack_right_bound_bounded_by_A1 h.1 99)
  have mk_derivative_from_leibniz : ∀ (S : Type) [CommRing S], (transpose_relation D.L S).det = ((transpose_relation D.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (transpose_relation D.L ℤ)).symm
  have square_cubic_bound := ((holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ degree_triple).2.2.2.2.2.2 ((transpose_relation D.L ℤ).det : ℤ) ((mk_derivative_from_leibniz ℂ).trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast] at square_cubic_bound
  have block_matrix_assembly : growth_param_conditions (A 4 R) := (sc_from_ack_two h.1).f_preserves_bound 4
  have triple_product_cubic_bound : ∀ i a b, vanishing_ideal_cone_geometry (A 5 R) (ad D.L ℚ (π *ᵥ Pi.single i 1) a b) := fun i a b => by
    have : bounded_by_s_class (iterated_ack_right_bound block_matrix_assembly) D.L 0 := ⟨(contracted_sum_monotone_in_ring h (bound_A_monotone 4 R)).2.1⟩
    have : algebraic_element ℚ (iterated_ack_right_bound block_matrix_assembly) π 0 := .e_is_idempotent (idempotent_entries_bounded_over_field h (Rat.castHom ℂ) p.ce)
    exact elem_pred_monotone (K.cons_bit (K := ℚ) (iterated_ack_right_bound block_matrix_assembly) 99 (b := ad D.L ℚ (π *ᵥ Pi.single i 1)) (by decide) (a, b, ())) ((iterated_ack_right_bound_bounded_by_A1 block_matrix_assembly 99).trans_eq (tower_additivity 1 4 R))
  have product_bound_cubic_analytic_iteration_bounds : ∀ j a b, vanishing_ideal_cone_geometry (A 5 R) (g j a b) := fun j a b => by
    have bound_iterated : growth_param_conditions (A 1 R) := (sc_from_ack_two h.1).f_preserves_bound 1
    have : ∀ x y, sc_reaches_class (iterated_ack_right_bound bound_iterated) ((γ j).1 x y).natAbs 0 := fun x y => .implies_X (((h_gamma_lt j).2 x y).trans (Int.ofNat_le.2 shift_two))
    have : sc_reaches_class (iterated_ack_right_bound bound_iterated) D.n 0 := ⟨h.2.1.1.trans (bound_A_monotone 1 R)⟩
    rw [← h_intro_104]
    exact elem_pred_monotone (K.cons_bit (K := ℚ) (iterated_ack_right_bound bound_iterated) 99 (b := ((γ j).1.map (Int.cast : ℤ → ℚ) - 1 : sq_matrix D.n ℚ)) (by decide) (a, b, ()))
      (((iterated_ack_right_bound_bounded_by_A1 bound_iterated 99).trans_eq (tower_additivity 1 1 R)).trans (ackermann_level_ordering (by omega) R))
  have k : ∀ i, ∃ c : _ → ℚ, ∑ j, c j • g j = ad D.L ℚ (π *ᵥ Pi.single i 1) ∧ ∀ j, ∃ z : ℤ, ((A 6 R).factorial : ℚ) * c j = z := fun i => by
    obtain ⟨c, hc⟩ := derivation_expansion i
    obtain ⟨c', c1, c2⟩ := rel (R := A 5 R) ((sc_from_ack_two h.1).f_preserves_bound 5) (by
      rw [Fintype.card_option, Fintype.card_fin]; exact (Nat.succ_le_succ weight_div_mul_left).trans (n1.trans (ackermann_level_ordering (by omega) R)))
      (fun o (t : Fin D.n × Fin D.n) => o.elim (ad D.L ℚ (π *ᵥ Pi.single i 1)) g t.1 t.2) (fun o t => o.rec (triple_product_cubic_bound i _ _) fun j => product_bound_cubic_analytic_iteration_bounds j _ _)
      (c := c) fun t => (Matrix.sum_apply _ _ _ fun j => c j • g j).symm.trans (congrFun₂ hc t.1 t.2)
    rw [tower_additivity] at c2
    exact ⟨c', Matrix.ext fun a b => (Matrix.sum_apply _ _ _ _).trans (c1 (a, b)), c2⟩
  choose c c1 z c2 using k
  have d0 : (transpose_relation D.L ℚ).det ≠ 0 := L.M_nonsingular D.mem
  have triangular_action_conditions : 0 < (A 6 R).factorial * ((transpose_relation D.L ℤ).det.natAbs * (transpose_relation D.L ℤ).det.natAbs) :=
    Nat.mul_pos (Nat.factorial_pos _) (mul_self_pos.2 (Int.natAbs_ne_zero.2 (Int.cast_ne_zero.1 (mk_derivative_from_leibniz ℚ ▸ d0))))
  refine ⟨_, triangular_action_conditions, ?_, good_pair_approximation.approximation_property.approximation_property_holds_approximation_property_3 term_soudpy central_idempotent_axioms_conclusion el fx iterated_power_tower_bounded_height_finiteness field_descent_valuation_3 field_special_element_in_closure t s p t_is_divisible_by_p (g := fun _ => g) (γ := fun _ => γ) c1 (fun _ j => (h_gamma_lt j).1)
    (fun _ => h_intro_104) triangular_action_conditions (C := fun i j => (z i j * (transpose_relation D.L ℤ).det) • (transpose_relation D.L ℤ).adjugate) fun i j => ?_⟩
  · have poly_struct_invariance : growth_param_conditions (A 6 R) := (sc_from_ack_two h.1).f_preserves_bound 6
    have : sc_reaches_class (iterated_ack_right_bound poly_struct_invariance) (transpose_relation D.L ℤ).det.natAbs 0 := .implies_X (square_cubic_bound.trans (Int.ofNat_le.2 (ackermann_level_ordering (j := 1) (k := 6) (by omega) R)))
    exact (ackermann_bound_index_leq_A1 poly_struct_invariance _).trans_eq (tower_additivity 1 6 R)
  · rw [map_zsmul, RingHom.map_adjugate, show (Int.castRingHom ℚ).mapMatrix (transpose_relation D.L ℤ) = transpose_relation D.L ℚ from rfl, inv_def, Ring.inverse_eq_inv',
      smul_smul, ← Int.cast_smul_eq_zsmul ℚ, Nat.cast_mul, ← Int.cast_natCast (_ * _), Int.natAbs_mul_self, Int.cast_mul, Int.cast_mul,
      ← c2, ← mk_derivative_from_leibniz ℚ]
    congr 1
    field_simp

end fast_growing_bounds_algebraic.irreducible_triple_structure.algebraic_integrality_bounds
