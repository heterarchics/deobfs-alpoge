import Proofs.growth_function_iteration
import Proofs.galois_fixed_field_membership

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.integral_dependence_proof
open almost_complex_lattice_automorphic Matrix fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Submodule IntermediateField
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition main_hypothesis_bundle_derivation_property_equivalence)
open almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors (integrality_conditions_main T membership_via_bilinear_vanishing_galois_span_eigenvectors t_is_image_of_T_p d_fixes_t bilinear_form_eigenvector e_le_k_via_span_condition pair_preserves_property_F integral_adjoin_is_field tower_one_lower_bound)
variable {F G : Sc} {R : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {E : filtration_structure_filtration_weight_decomposition} {p : main_hypothesis_bundle_derivation_property_equivalence D E}

theorem bounded_sum_inductive_composition (g : fast_growing_structure F) (al : p.holds_free_lattice_evaluation) (s : bounded_integral_element_bounded_integrality D R) : bounded_sum_inductive (F (F R)) (integrality_conditions_main (T p)) := fun x m => by
  obtain ⟨sl, e2_matrix_product⟩ := property_iff.1 s
  have z := (K.holds_free_lattice_evaluation.property_implies_bounded_rational_solution_existence (Fin D.n) (F R) (Set.range fun q : fixed_weight_structure × Fin D.n => ad D.L ℂ (LT.A.S q.1 (unit_conjugate D.y₀)) q.2) (f_preserves_bound g s.1)
    ((Fintype.card_fin _).trans_le (sl.2.1.trans (r_le_f_r g R))) (by
      rintro _ ⟨q, rfl⟩ k
      exact adjoint_mult_preserves_integrality g sl (fun i => algebraic_element_preserved_forward q.1.toRingHom (algebraic_element_preserved_forward Complex.ofRealHom (e2_matrix_product i))) q.2 k.1)).1
  have U : ∀ y : vec_2 D.n ℚ, y ∈ integrality_conditions_main (T p) ↔ ∀ l ∈ Set.range fun q : fixed_weight_structure × Fin D.n => ad D.L ℂ (LT.A.S q.1 (unit_conjugate D.y₀)) q.2,
      l ⬝ᵥ (fun i => (y i : ℂ)) = 0 := fun y => (membership_via_bilinear_vanishing_galois_span_eigenvectors al).trans ⟨fun h => Set.forall_mem_range.2 fun q => congrFun (h q.1) q.2,
    fun h σ => funext fun k => h _ ⟨(σ, k), rfl⟩⟩
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {x ∈ integrality_conditions_main (T p) | vector_weight_support (F (F R)) x}).toAddSubgroup).2
    (fun y a => subset_span (s := {x ∈ integrality_conditions_main (T p) | vector_weight_support (F (F R)) x}) ⟨(U y).2 a.1, fun i => ?_⟩)
    (z _ ((U _).1 (Submodule.smul_mem _ _ m)) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact alpha_k_is_integer (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (a_k_r_le_f_r_small_k g (F R) (k := 1)))) (k_leq_R_bound (f_preserves_bound g (f_preserves_bound g s.1)))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem pre (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (g : fast_growing_structure F) (relation_B_unique : lie_bound_existence F) (ad_scaling_real_extended : existence_axiom F) (s : bounded_integral_element_bounded_integrality D R) (al : p.holds_free_lattice_evaluation) (n0 : 0 < D.n) :
    integral_decomposition_existence (F^[5] R) D E main_hypothesis_bundle_derivation_property_equivalence.holds_free_lattice_evaluation := by
  obtain ⟨𝔱, b⟩ := tower_one_lower_bound a2 D ⟨E, p, al⟩
  obtain rfl := t_is_image_of_T_p a2 al b
  have sl := (property_iff.1 s).1
  have t := bounded_sum_inductive_composition g al s
  obtain ⟨j⟩ : Nonempty (Fin p.m) := by_contra fun z => by
    have := not_nonempty_iff.1 z
    have e := p.sum.1
    rw [iSup_of_empty] at e
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℚ).1 (e.ge (Submodule.mem_top (x := 1)))) ⟨0, n0⟩)
  have sf : bounded_moment_condition (F^[4] R) E := e_le_k_via_span_condition a2 (adjoin_le_iff.2 fun _ a => a.1) j ⟨0, (p.P j).eval_shift_hom.2⟩ t (fun a m => m.1) fun a m l lE e =>
    subset_adjoin _ _ ⟨lE, (relation_B_unique _ _ (iterate_preserves_bound g s.1 3) ((Fintype.card_fin _).trans_le (sl.2.1.trans (up g R 0 3)))).2 _ l _
      (adjoint_mult_preserves_integrality g (sl.mono (up g R 0 2)) fun i => algebraic_element_preserved_forward (Rat.castHom ℂ) (m.2 i)) ((p.P j).mem _).1 e⟩
  choose P' hP using fun j => ad_scaling_real_extended D _ D.y₀ E _ _ _ (p.P j) _ E (sl.mono (up g R 0 4)) b.1 (d_fixes_t b) (t.mono (up g R 2 4)) sf
    fun a m i => bilinear_form_eigenvector a2 m j i
  refine ⟨diag_bound_mono (up g R 0 5) s, sf.mono (up g R 4 5), { p with
    P := P'
    opaque_composition_claim := fun j => ⟨pair_preserves_property_F (p.opaque_composition_claim j).1 (hP j).2.2, (p.opaque_composition_claim j).2.1, (p.opaque_composition_claim j).2.2.1, (hP j).2.1 ▸ (p.opaque_composition_claim j).2.2.2⟩ },
    fun j => ?_, fun j => (hP j).1⟩
  show ∀ σ μ, almost_complex_lattice_automorphic.Lie.W_x_T_l (p.A j) ((P' j).μ σ) μ → ∃ σ', (P' j).μ σ' = μ
  rw [(hP j).2.1]
  exact al j
theorem ite_choice (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (h : separable_property F G) (relation_B_unique : lie_bound_existence F) (ad_scaling_real_extended : existence_axiom F) : consequences G := fun D R s sl => by
  have g := h.1
  have matrix_left_inverse : ∀ 𝔱, matrix_degree_bounded.growth_param_conditions D D.y₀ 𝔱 → good_trivialization_at_R (G R) D D.y₀ 𝔱 := let ⟨_, _, al⟩ := sl; fun 𝔱 b =>
    ⟨diag_bound_mono (h.iterate_le_g_r R 0) s, b, (t_is_image_of_T_p a2 al b).symm ▸ (bounded_sum_inductive_composition g al s).mono (h.iterate_le_g_r R 2), (property_iff.1 s).2.mono (h.iterate_le_g_r R 0)⟩
  have pair_four_eq_neg_2 := fun E (p : main_hypothesis_bundle_derivation_property_equivalence D E) al n0 => (pre (p := p) a2 g relation_B_unique ad_scaling_real_extended s al n0).mono (h.iterate_le_g_r R 5)
  refine ⟨(tower_one_lower_bound a2 D sl).imp matrix_left_inverse, matrix_left_inverse, D.n.eq_zero_or_pos.elim (fun n0 => ?_) fun n0 => sl.imp fun E ⟨p, al⟩ => pair_four_eq_neg_2 E p al n0, pair_four_eq_neg_2⟩
  have i : vanishing_ideal_cone_geometry (G R) Complex.I := K.P.root_of_power_implies_root (s.1.trans (h.iterate_le_g_r R 0)) 1 (by omega) (by simp)
  exact ⟨adjoin ℚ {Complex.I}, diag_bound_mono (h.iterate_le_g_r R 0) s, adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 ⟨mem_adjoin_simple_self ℚ _, i⟩),
    ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      integral_adjoin_is_field (IsIntegral.of_pow two_pos (Complex.I_sq ▸ isIntegral_one.neg)),
      ⟨top_le_iff.1 fun x _ => (show x = 0 from funext fun i => (i.cast n0).elim0) ▸ Submodule.zero_mem _, fun j => j.elim0⟩,
      fun j => j.elim0⟩, fun j => j.elim0, fun j => j.elim0⟩

end fast_growing_bounds_algebraic.basis_existence_decomposition.integral_dependence_proof
