import Proofs.growth_function_iteration
import Proofs.lie_algebra_representation
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.integral_dependence_proof
open almost_complex_lattice_automorphic Matrix fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Submodule
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition)
open almost_complex_lattice_automorphic.LT.M (structure_lt_m normal_basis_data trace_zero_sl2_subalgebra norm_at_infty cast_rational_vector_eq_symm_fst lie_algebra_realization rho_linear_decomposition)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F G : Sc} {R n r : ℕ} {L : structure_alt_jac n} {ι σ τ : Type} [Fintype ι] [DecidableEq ι] {E : filtration_structure_filtration_weight_decomposition} {h : ι → ℂ} {J : vec_2 n ℝ}

theorem scalar_mul_preserves_valuation [Fintype σ] [DecidableEq σ] (g : fast_growing_structure F) (b : growth_param_conditions R) (c : Fintype.card σ ≤ R) (ψ : τ → (σ → ℚ) →+ ℂ)
    (m : ∀ t s, vanishing_ideal_cone_geometry R (ψ t (Pi.single s 1))) {x : σ → ℚ} (e : ∀ t, ψ t x = 0) :
    x ∈ span ℚ {y | (∀ t, ψ t y = 0) ∧ vector_weight_support (F R) y} := by
  have z := (K.holds_free_lattice_evaluation.property_implies_bounded_rational_solution_existence σ R (Set.range fun t s => ψ t (Pi.single s 1)) b c (by rintro _ ⟨t, rfl⟩ k; exact m t k.1)).1
  have U : ∀ y : σ → ℚ, (∀ l ∈ Set.range fun t s => ψ t (Pi.single s 1), l ⬝ᵥ (fun i => (y i : ℂ)) = 0) ↔ ∀ t, ψ t y = 0 :=
    fun y => Set.forall_mem_range.trans (forall_congr' fun t => Eq.congr_left (by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_rat_smul, Rat.smul_def, dotProduct, mul_comm]))
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {y | (∀ t, ψ t y = 0) ∧ vector_weight_support (F R) y}).toAddSubgroup).2
    (fun y a => subset_span (s := {y | (∀ t, ψ t y = 0) ∧ vector_weight_support (F R) y}) ⟨(U y).1 a.1, fun i => ?_⟩)
    (z _ ((U _).2 fun t => by rw [map_rat_smul, e, smul_zero]) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact alpha_k_is_integer (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (a_k_r_le_f_r_small_k (F := F) g R (k := 1)))) (k_leq_R_bound (f_preserves_bound (F := F) g b))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem span_element_scaling (g : fast_growing_structure F) (b : growth_param_conditions R) {q : ℚ} (h : vanishing_ideal_cone_geometry R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q ∧ |z| ≤ F R := by
  have w := (K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (algebraic_element_preserved_forward (Rat.castHom ℂ) h)).2.2.2.2.2.2 _ rfl
  obtain ⟨t, e⟩ := Nat.dvd_factorial q.den_pos w.1
  refine ⟨t * q.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring, ?_⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ e.symm))) w.2 (abs_nonneg _)
    (Int.natCast_nonneg _)).trans (by exact_mod_cast (gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.A_factorial_bound (j := 0) b le_rfl) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)).trans (a_k_r_le_f_r_small_k (F := F) g R))
theorem equiv_under_embedding (ln : bounded_coefficient_growth F) (b : growth_param_conditions R) (c : n ≤ R) (e : trace_zero_sl2_subalgebra E h ≃ₗ[ℚ] vec_2 n ℚ) (s : ∀ k, theta_function_properties_trace_identities_and_valuation_bounds R (e.symm (Pi.single k 1)).1) (N : trace_zero_sl2_subalgebra E h)
    (m : theta_function_properties_trace_identities_and_valuation_bounds R N.1) : vector_weight_support (F R) (e N) := by
  let Θ := of fun (t : ι × ι) k => (e.symm (Pi.single k 1)).1 t.1 t.2
  have M : ∀ y : vec_2 n ℚ, Θ *ᵥ (fun j => (y j : ℂ)) = fun t => (e.symm y).1 t.1 t.2 := fun y => funext fun t => by
    rw [← cast_rational_vector_eq_symm_fst e y]; simp [Θ, norm_at_infty, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v⟩ := (ln R _ _ Θ (fun t => N.1 t.1 t.2) ⊤ b ((Fintype.card_fin n).trans_le c) (fun t k => s k t.1 t.2)
    fun t => m t.1 t.2).2 (e N) ((M _).trans (by rw [e.symm_apply_apply]))
  rwa [← e.symm_apply_eq.1 (Subtype.ext (Matrix.ext fun p q => congrFun ((M y).symm.trans u) (p, q)) : e.symm y = N)]
theorem integrality_under_galois (ln : bounded_coefficient_growth F) (b : growth_param_conditions R) (c : n ≤ R) (Q : structure_lt_m L J E ι) (s : ∀ k, theta_function_properties_trace_identities_and_valuation_bounds R (Q.ρ (Pi.single k 1))) {x : vec_2 n ℂ}
    (m : ∀ σ : fixed_weight_structure, theta_function_properties_trace_identities_and_valuation_bounds R (Q.ρ (σ ∘ x))) : vector_weight_support (F R) x := by
  let Θ := of fun (t : fixed_weight_structure × ι × ι) k => t.1 (Q.ρ (Pi.single k 1) t.2.1 t.2.2)
  have M : ∀ y, Θ *ᵥ y = fun t => t.1 (Q.ρ (t.1.symm ∘ y) t.2.1 t.2.2) := fun y => funext fun t => by
    rw [rho_linear_decomposition Q.ρ (_ ∘ y)]; simp [Θ, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v, -⟩ := ((ln R _ _ Θ (fun t => t.1 (Q.ρ (t.1.symm ∘ x) t.2.1 t.2.2)) ⊤ b ((Fintype.card_fin n).trans_le c)
    (fun t k => algebraic_element_preserved_forward t.1.toRingHom (s k _ _)) fun t => algebraic_element_preserved_forward t.1.toRingHom (m t.1.symm _ _)).1
      fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x (M x)
  have : y - x = 0 := Q.inj _ fun σ => Matrix.ext fun p q => by
    have := congrFun (M (y - x)) (σ.symm, p, q)
    rw [mulVec_sub, u, M, sub_self] at this
    exact (map_eq_zero σ.symm).1 this.symm
  rwa [← sub_eq_zero.1 this]
theorem iterated_integrality (g : fast_growing_structure F) (relation_B_unique : lie_bound_existence F) (s : bounded_by_s_class R L) {A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r} {U} (P : almost_complex_lattice_automorphic.Lie.root_data_structure L J E A U) (i) (h : vector_weight_support R (P.e i)) :
    vector_weight_support (F^[5] R) (P.f i) := fun k => by
  have t := LT.A.three_way_shifted_sum P
  have block_extract_lower_right : vector_weight_support R (star (P.e i)) := fun k => algebraic_element_preserved_forward (starRingEnd ℂ) (h k)
  have e : ad L ℂ (ad L ℂ (P.e i) *ᵥ star (P.e i)) *ᵥ P.e i = (P.c i * 2) • P.e i := by
    rw [(P.mem i).2.2, mulVec_smul, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mul_smul]; exact congrArg _ (t.ad_B_E_L_identity i)
  have a := (relation_B_unique _ _ (iterate_preserves_bound g s.1 3) ((Fintype.card_fin n).trans_le (s.2.1.trans (up g R 0 3)))).2 _ _ _
    (adjoint_mult_preserves_integrality (F := F) g (s.mono (up g R 0 2)) (adjoint_vec_mult_double_integrality (F := F) g s h block_extract_lower_right)) (t.e0 i) e
  have : P.f i k = (P.c i * 2)⁻¹ * (star (P.e i) k + star (P.e i) k) := by
    rw [(P.mem i).2.2, Pi.smul_apply, smul_eq_mul, ← mul_two, mul_right_comm, inv_mul_cancel_left₀ (mul_ne_zero (t.c_i_nonzero i) two_ne_zero)]
  exact this ▸ height_mul_basis_existence_decomposition (F := F) g (iterate_preserves_bound g s.1 4) (property_preserved_under_inverse a) (denominator_monotone (height_add_basis_existence_decomposition (F := F) g s.1 (block_extract_lower_right k) (block_extract_lower_right k)) (up g R 1 4))
section
variable [FiniteDimensional ℚ E] (g : fast_growing_structure F) (b : growth_param_conditions R) (c : Fintype.card ι ≤ R) (sh : vector_weight_support R h) (κ : normal_basis_data E) (d : κ.d ≤ R) (a : vector_weight_support R κ.a)
include g b c sh d a
theorem finrank_and_span_bound : Module.finrank ℚ (trace_zero_sl2_subalgebra E h) ≤ F R ∧ ⊤ ≤ span ℚ {N : trace_zero_sl2_subalgebra E h | theta_function_properties_trace_identities_and_valuation_bounds (F^[5] R) N.1} := by
  let Φ : ((ι × ι) × Fin κ.d → ℚ) →+ Matrix ι ι ℂ := .mk' (fun y => of fun p q => ∑ k, (y ((p, q), k) : ℂ) * κ.a k)
    fun x y => Matrix.ext fun p q => by simp [add_mul, Finset.sum_add_distrib]
  have sig_preservation_result : ∀ j y, vector_weight_support (F^[j] R) y → theta_function_properties_trace_identities_and_valuation_bounds (F (F^[j] R)) (Φ y) := fun j y s p q => height_dot_product (F := F) g (iterate_preserves_bound g b j)
    ((Finset.card_fin _).trans_le (d.trans (up g R 0 j))) (fun k => algebraic_element_preserved_forward (Rat.castHom ℂ) (s ((p, q), k))) (a.mono (up g R 0 j))
  have on : ∀ N : trace_zero_sl2_subalgebra E h, ∃ x, Φ x = N.1 := fun N => by
    choose q _ e using fun p p' => κ.exp (N.2.1 p p')
    exact ⟨fun s => q s.1.1 s.1.2 s.2, Matrix.ext e⟩
  have cs : Fintype.card ((ι × ι) × Fin κ.d) ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact (gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.filter_mul_step (j := 0) b c c) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer d)).trans (a_k_r_le_f_r_small_k (F := F) g R)
  let T : Option (ι × ι) → Matrix ι ι ℂ →+ ℂ := fun t => t.elim (traceAddMonoidHom ι ℂ) fun p =>
    .mk' (fun N => (Nᴴ * diagonal h + diagonal h * N) p.1 p.2) fun M N => by
      rw [conjTranspose_add, add_mul, mul_add, add_add_add_comm]; rfl
  refine ⟨(Submodule.finrank_mono (s := (trace_zero_sl2_subalgebra E h).toSubmodule) (t := LinearMap.range Φ.toRatLinearMap) fun N m => on ⟨N, m⟩).trans
    ((LinearMap.finrank_range_le _).trans ((Module.finrank_fintype_fun_eq_card ℚ).trans_le cs)), fun N _ => ?_⟩
  obtain ⟨x, e⟩ := on N
  have l := scalar_mul_preserves_valuation g (iterate_preserves_bound g b 3) (cs.trans (up g R 1 3)) (fun t => (T t).comp Φ) (fun t s => by
    have u := sig_preservation_result 0 _ (sup_norm_single_one b s)
    have v := sh.mono (r_le_f_r (F := F) g R)
    rcases t with _ | p
    · exact denominator_monotone (height_finset_sum_basis_existence_decomposition (F := F) g (f_preserves_bound (F := F) g b) (c.trans (r_le_f_r (F := F) g R)) fun i _ => u i i) (up g R 2 3)
    · show vanishing_ideal_cone_geometry _ (((Φ (Pi.single s 1))ᴴ * diagonal h) p.1 p.2 + (diagonal h * Φ (Pi.single s 1)) p.1 p.2)
      rw [mul_diagonal, diagonal_mul]
      exact height_add_basis_existence_decomposition (F := F) g (iterate_preserves_bound g b 2) (height_mul_basis_existence_decomposition (F := F) g (f_preserves_bound (F := F) g b) (algebraic_element_preserved_forward (starRingEnd ℂ) (u _ _)) (v _)) (height_mul_basis_existence_decomposition (F := F) g (f_preserves_bound (F := F) g b) (v _) (u _ _)))
    (x := x) fun t => by
      rw [AddMonoidHom.comp_apply, e]
      rcases t with _ | p
      exacts [N.2.2.1, congrFun₂ N.2.2.2 p.1 p.2]
  obtain ⟨N', m, e'⟩ := (span_le (p := ((span ℚ {N : trace_zero_sl2_subalgebra E h | theta_function_properties_trace_identities_and_valuation_bounds (F^[5] R) N.1}).map (trace_zero_sl2_subalgebra E h).toSubmodule.subtype).comap
    Φ.toRatLinearMap)).2 (fun y u => ⟨⟨Φ y, fun p q => show ∑ k, (y ((p, q), k) : ℂ) * κ.a k ∈ E from
      sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (κ.mem k).1,
      u.1 none, Matrix.ext fun p q => u.1 (some (p, q))⟩, subset_span (sig_preservation_result 4 y u.2), rfl⟩) l
  exact (Subtype.ext (e'.trans e) : N' = N) ▸ m
theorem existence_of_lie_algebra_isomorphism_with_ad (ln : bounded_coefficient_growth F) : ∃ (n : ℕ) (L : structure_alt_jac n) (e : trace_zero_sl2_subalgebra E h ≃ₗ[ℚ] vec_2 n ℚ), (∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y) ∧
    bounded_by_s_class (F^[10] R) L ∧ ∀ k, theta_function_properties_trace_identities_and_valuation_bounds (F^[10] R) (e.symm (Pi.single k 1)).1 := by
  obtain ⟨f, sp⟩ := finrank_and_span_bound g b c sh κ d a
  obtain ⟨β, s⟩ : ∃ β : Module.Basis (Fin (Module.finrank ℚ (trace_zero_sl2_subalgebra E h))) ℚ (trace_zero_sl2_subalgebra E h), ∀ k, theta_function_properties_trace_identities_and_valuation_bounds (F^[5] R) (β k).1 :=
    ⟨(Module.Basis.ofSpan sp).reindex ((Module.Basis.ofSpan sp).indexEquiv (Module.finBasis ℚ _)), fun k => by
      rw [Module.Basis.reindex_apply]; exact Module.Basis.ofSpan_subset sp ⟨_, rfl⟩⟩
  have e1 : ∀ k, β.equivFun.symm (Pi.single k 1) = β k := fun k => by simp [Pi.single_apply]
  have m := fun i j => strong_pred_mul_left (F := F) g (iterate_preserves_bound g b 5) (c.trans (up g R 0 5)) (s i) (s j)
  choose t t1 t2 using fun p : _ × _ × _ => span_element_scaling (F := F) g (iterate_preserves_bound g b 8) (equiv_under_embedding (F := F) ln (iterate_preserves_bound g b 7) (f.trans (up g R 1 7)) β.equivFun
    (fun k => (e1 k).symm ▸ (s k).mono (up g R 5 7)) ⁅β p.1, β p.2.2⁆ (fun i j => height_sub_basis_existence_decomposition (F := F) g (iterate_preserves_bound g b 6) (m _ _ i j) (m _ _ i j)) p.2.1)
  obtain ⟨L, e, he, cl, prime_bound⟩ := lie_algebra_realization (LinearMap.mk₂ ℚ (fun x y : trace_zero_sl2_subalgebra E h => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul)
    (fun x y => (lie_skew x y).symm) (fun x y z => (lie_lie x y z).symm) β (Nat.cast_ne_zero.2 (F^[8] R).factorial_ne_zero) t t1
  refine ⟨_, L, e, he, ⟨iterate_preserves_bound g b 10, f.trans (up g R 1 10), fun i k j => cl i k j ▸ (t2 _).trans (Int.ofNat_le.2 (up g R 9 10))⟩,
    fun k p q => ?_⟩
  rw [prime_bound]
  show vanishing_ideal_cone_geometry _ (((F^[8] R).factorial : ℚ) • (β k).1 p q)
  rw [Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
  exact height_mul_basis_existence_decomposition (F := F) g (iterate_preserves_bound g b 9) (alpha_k_is_integer ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((gl_scaling_invariance.A_factorial_bound (j := 0) (iterate_preserves_bound g b 8) le_rfl).trans (a_k_r_le_f_r_small_k (F := F) g _))))
    (k_leq_R_bound (iterate_preserves_bound g b 9))) (denominator_monotone (s k p q) (up g R 5 9))
end
theorem transfer_property_between_fields (h : separable_property F G) (ln : bounded_coefficient_growth F) (relation_B_unique : lie_bound_existence F) (kt : sc_algebraic_structure_property F) (ad_scaling_real_extended : abelian_range_decomposition F) : nonzero_basepoint_extension G := fun D E r A P R s cm sp z ad_orthogonality => by
  have g := h.1
  obtain ⟨t, ne, Q, c, sh, h_vanishing_height⟩ := ad_scaling_real_extended D E r A P R s cm sp ad_orthogonality
  obtain ⟨_, -, ⟨κ, d, a, -⟩, -⟩ := kt R E s.1 sp.1
  have p := ne.card_pos
  obtain ⟨Q', e1, e2⟩ := Q.representation_index_reindexing (Fintype.equivFinOfCardEq (α := t × Fin 3) (n := t.card * 3 - 1 + 1) (by simp; omega)).symm
  have b := iterate_preserves_bound g s.1
  have c' : Fintype.card (Fin (t.card * 3 - 1 + 1)) ≤ F^[2] R := by
    rw [Fintype.card_fin, Nat.sub_add_cancel (by omega)]
    exact (gl_scaling_invariance.filter_mul_step (j := 0) (b 1) ((Fintype.card_coe t).ge.trans c) (k_leq_R_bound (b 1))).trans (a_k_r_le_f_r_small_k (F := F) g _)
  have h' : vector_weight_support (F R) Q'.h := e1 ▸ fun j => sh _
  have ρ' : ∀ k, theta_function_properties_trace_identities_and_valuation_bounds (F R) (Q'.ρ (Pi.single k 1)) := fun k p q => by
    rw [e2, submatrix_apply, blockDiagonal_apply]; split_ifs; exacts [h_vanishing_height k _ _, zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (b 1))]
  obtain ⟨n, L, e, he, sl, property_embedding_monotone_in_R⟩ := existence_of_lie_algebra_isomorphism_with_ad g (b 2) c' (h'.mono (r_le_f_r (F := F) g _)) κ (d.trans (r_le_f_r (F := F) g _)) (a.mono (r_le_f_r (F := F) g _)) ln
  rw [← Function.iterate_add_apply] at sl property_embedding_monotone_in_R
  obtain ⟨α, pt, p_lifts_to_ring, P', ⟨triple_y_one_one_y_inv, mu⟩, Q'', h2, rho_eq_s_on_G2, k, v⟩ := Q'.extension_of_representation cm (by omega) z e he
  have real_span_lie := fun x m => (integrality_under_galois (F := F) ln (b 12) sl.2.1 Q'' (x := x) (fun k => by
    rw [rho_eq_s_on_G2, norm_at_infty, Fintype.linearCombination_apply_single, one_smul]; exact property_embedding_monotone_in_R k) m).mono (Function.iterate_succ_apply' F 12 R).ge
  have sα : theta_function_properties_trace_identities_and_valuation_bounds (F^[13] R) α := fun i l => height_of_map_injective (Rat.castHom ℂ) Rat.cast_injective (real_span_lie (fun i => (α i l : ℂ)) (fun σ => by
    rw [show σ ∘ (fun i => (α i l : ℂ)) = Top.U.map_int_poly_to_rat ℂ α *ᵥ Pi.single l 1 from
      (funext fun _ => map_ratCast σ _).trans (mulVec_single_one (Top.U.map_int_poly_to_rat ℂ α) l).symm, k]
    exact (ρ' l).mono (up g R 1 12)) i)
  have norm_estimate_quadratic_remainder : ∀ i, vector_weight_support (F^[13] R) (P'.e i) := fun i => real_span_lie _ fun σ p q => by
    have o : ∀ p q, vanishing_ideal_cone_geometry (F R) (Q''.ρ (P'.e i) p q) := fun p q => by
      rw [(v i).1, single_apply]; split_ifs; exacts [limit_coordinate_one (b 1), zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (b 1))]
    rcases structure_lt_m.sigma_action_trichotomy σ cm (v i).2 (fun k => ((P'.mem i).2.1 k).1) with u | u | u <;> rw [u]
    · exact denominator_monotone (o p q) (up g R 1 12)
    · rw [(eq_inv_mul_iff_mul_eq₀ (Q''.h_nonzero p)).2 (Q''.sc_from_ack _ p q), h2]
      exact denominator_monotone (height_mul_basis_existence_decomposition (F := F) g (b 3) (property_preserved_under_inverse (denominator_monotone (h' p) (up g R 1 3))) (height_mul_basis_existence_decomposition (F := F) g (b 2)
        (height_neg_basis_existence_decomposition (F := F) g (b 1) (algebraic_element_preserved_forward (starRingEnd ℂ) (o q p))) (denominator_monotone (h' q) (up g R 1 2)))) (up g R 4 12)
    · exact zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (b 12))
  exact ⟨⟨n, L, _, pt⟩, α, p_lifts_to_ring, sα.mono (h.iterate_le_g_r R 13), property_iff.2 ⟨sl.mono (h.iterate_le_g_r R 12), (matrix_vec_mult_preserves_integer_entries (F := F) g (b 13) ((Fintype.card_fin _).trans_le
    (s.2.1.1.trans (up g R 0 13))) (sα.map (Rat.castHom ℝ)) ((property_iff.1 s).2.mono (up g R 0 13))).mono
      ((Function.iterate_succ_apply' F 13 R).ge.trans (h.iterate_le_g_r R 14))⟩, _, by omega, P', triple_y_one_one_y_inv, mu, sp.1.mono (h.iterate_le_g_r R 0), fun i =>
    ⟨(norm_estimate_quadratic_remainder i).mono (h.iterate_le_g_r R 13), (iterated_integrality g relation_B_unique (sl.mono (up g R 12 13)) P' i (norm_estimate_quadratic_remainder i)).mono
      ((Function.iterate_add_apply F 5 13 R).ge.trans (h.iterate_le_g_r R 18))⟩⟩

end fast_growing_bounds_algebraic.basis_existence_decomposition.integral_dependence_proof
