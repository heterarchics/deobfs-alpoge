import Proofs.adic_lifting_admissibility

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open algebraic_group_decomposition (G approx_condition_A unit_separated_ring)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : sq_matrix n A}
variable {m : ℕ} {R W : Type} [CommRing R] [CommRing W] {σ : W →+* W} {a : matrix_inverse_data n m R} {U J : presentation_data_pade_approximation_main p W m}

theorem ring_hom_image_preserves (h : henselian_generic_fiber_condition H g) (f : A →+* B) : henselian_generic_fiber_condition H (g.map f) := ⟨invertibility_preserved_under_map h.1 f, fun F _ f' => h.2 F (f'.comp f)⟩
theorem degree_preservation_mul (h : henselian_generic_fiber_condition H g) (h' : henselian_generic_fiber_condition H g') : henselian_generic_fiber_condition H (g * g') := ⟨(bounded_mul_F (weight_condition_top_lattice_iff_field_extension.2 h.1) (weight_condition_top_lattice_iff_field_extension.2 h'.1)).1, fun F _ f => by
  rw [Matrix.map_mul]; exact mul_mem (h.2 F f) (h'.2 F f)⟩
theorem degree_preservation_inv (γ : unit_separated_ring H A) (h : henselian_generic_fiber_condition H g) : henselian_generic_fiber_condition H g⁻¹ := ⟨(action_inverse_id (weight_condition_top_lattice_iff_field_extension.2 h.1)).1, fun F _ f => by
  rw [inv_map_ring_hom (bounded_det_F (weight_condition_top_lattice_iff_field_extension.2 h.1))]; exact inverse_in_group (γ.map f).tohypothesis_structure_nonzero_weights (h.2 F f)⟩
theorem map_commutes_with_compatible_homomorphisms {φ : A →+* A} {ψ : B →+* B} {f : A →+* B} (e : ψ.comp f = f.comp φ) : (g.map φ).map f = (g.map f).map ψ :=
  Matrix.ext fun _ _ => (DFunLike.congr_fun e _).symm
theorem map_composition_matrix {φ : A →+* A} {ψ : B →+* B} {f : A →+* B} (e : ψ.comp f = f.comp φ) (h : has_relatively_compact_range p k (g.map φ * g') g) :
    has_relatively_compact_range p k ((g.map f).map ψ * g'.map f) (g.map f) := by
  rw [← map_commutes_with_compatible_homomorphisms e, ← Matrix.map_mul]; exact prod_X_sub_C_map h f
theorem param_matrix (twisted_eval_hom : p_henselian_dual_basis) (option_degree_weight : growth_condition_siegel_parabolic_covering p W) (γ : unit_separated_ring H J.S) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (I : lifting_data_pade_approximation_main p H μ σ 0 a J) {u h : sq_matrix n J.S}
    (property_N : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u) (e : I.c.G = weight_condition_commute_frobenius p H μ _ * u) (recursive_sequence_def : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) h) (ih : henselian_generic_fiber_condition H h)
    (s : has_relatively_compact_range p k (h.map I.c.φ * u) h) : ∃ I' : lifting_data_pade_approximation_main p H μ σ k a J, I'.x = I.x ∧ I'.e = h * I.e := by
  obtain ⟨-, d, -, ch, -⟩ := twisted_eval_hom p W m J option_degree_weight
  have ht : ∀ i, J.t i = I.c.t i := fun i => (I.block_embed i).2.symm
  have hd : ∀ i f, I.c.d i f = d i f := fun i f =>
    (ch _ (.id _) _ J.pad.2.toIsHausdorff f).trans (by simp [ht, I.ok.1.dt])
  have a' := bounded_mul_F (bounded_mul_F (map_weight_support_and_adic_conditions_3 recursive_sequence_def I.c.φ) property_N) (action_inverse_id recursive_sequence_def)
  have e' := nonsing_inv_mul_cancel_right h (h.map I.c.φ * u) (bounded_det_F recursive_sequence_def)
  have cm : commutes_with_all_tovs I.c.φ I.c.G (weight_condition_commute_frobenius p H μ _ * (h.map I.c.φ * u * h⁻¹)) h := by
    rw [commutes_with_all_tovs, mul_assoc, e', e, ← mul_assoc, weight_condition_element_commutes_with_algebraic_factor (map_weight_support_and_adic_conditions_3 recursive_sequence_def _), mul_assoc]
  obtain ⟨A', ok, fl⟩ := lift_is_valuation γ w I.ok.1 (fun x δ f => by simpa only [hd, ← ht] using ch _ x δ J.pad.2.toIsHausdorff f) recursive_sequence_def.1
    (weight_condition_implies_strictly_upper_triangular recursive_sequence_def) ⟨_, weight_condition_top_lattice_iff_field_extension.2 a'.1, rfl⟩ cm
  obtain ⟨G₀, fb, c⟩ := I.fr.2.2.2
  exact ⟨⟨I.x, ⟨I.c.t, I.c.d, A', I.c.φ, weight_condition_commute_frobenius p H μ _ * (h.map I.c.φ * u * h⁻¹)⟩, h * I.e,
     I.block_embed, ⟨ok, I.ok.2.1, _, a', congruence_mod_p_k_cancellation (bounded_det_F recursive_sequence_def) (by rw [e', one_mul]; exact s), rfl⟩, degree_preservation_mul ih I.fr.1,
    relation_mul_limit_integral_valuation (weight_condition_implies_strictly_upper_triangular recursive_sequence_def) I.fr.2.1, fun δ => (trans_compatibility_relation (I.fr.2.2.1 δ) h).trans ((congrArg (· * I.e) (fl (.id _) δ)).trans (mul_assoc _ _ _)),
    G₀, fb, by rw [commutes_with_all_tovs, ← mul_assoc, show _ * h = _ from cm, mul_assoc, show _ * I.e = _ from c, Matrix.map_mul, mul_assoc]⟩, rfl, rfl⟩
theorem iterate_R_ge_two (el : formal_etale_algebraic_uniqueness) (quarter_min : theta_functoriality) (hc : c < p) (κ : minimal_idempotent_structure H c) (option_degree_weight : growth_condition_siegel_parabolic_covering p W) (σ : W →+* W) {π : R →+* B} (etale_and_subring : induces_etale_map_mod_p p π) (Q : p_adic_complete_regular p B)
    {φ ψ} (l : Lift p ψ) (e : ψ.comp π = π.comp φ) {u : sq_matrix n R} {h : sq_matrix n B} (recursive_sequence_def : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) h) (ih : henselian_generic_fiber_condition H h)
    (s : has_relatively_compact_range p (k + 1) (h.map ψ * u.map π) h) (P : p_adic_complete_regular p A) (q : (project_onto_lie_g p A).IsPrime) (j : W →+* A) {z z' : B →+* A}
    (x : z.comp π = z'.comp π) : ∃ g ∈ galois_fixed_set H μ σ, has_relatively_compact_range p (k + 1) (h.map z') (g.map j * h.map z) := by
  obtain ⟨T, _, i, i', PT, e1, y, matrix_of_pair_index⟩ := quarter_min p R B B π option_degree_weight.1 Q etale_and_subring π Q.1
  obtain ⟨χ, l', c1⟩ := lift_exists_congruence_adic_lifting el option_degree_weight.1 PT e1 l
  have c2 : χ.comp i' = i'.comp ψ := lift_commutes_with_frobenius el option_degree_weight.1 Q etale_and_subring PT l l' e (by
    rw [y, ← RingHom.comp_assoc, c1, RingHom.comp_assoc, e, RingHom.comp_assoc])
  obtain ⟨w, ⟨rfl, rfl⟩, -⟩ := matrix_of_pair_index A z z' P.2 x.symm
  obtain ⟨f, ratio_sequence, twisted_determinant, eval_shifted⟩ : ∃ f, weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) f ∧ henselian_generic_fiber_condition H f ∧ f * h.map i = h.map i' := ⟨_, bounded_mul_F (map_weight_support_and_adic_conditions_3 recursive_sequence_def i') (action_inverse_id (map_weight_support_and_adic_conditions_3 recursive_sequence_def i)),
    degree_preservation_mul (ring_hom_image_preserves ih i') (degree_preservation_inv (κ.parameterized_level_map T (factorial_unit_in_local_ring option_degree_weight.1 hc (twisted_discriminant PT))).1 (ring_hom_image_preserves ih i)),
    nonsing_inv_mul_cancel_right _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 recursive_sequence_def i))⟩
  have s2 := map_composition_matrix c2 s
  rw [← eval_shifted, Matrix.map_mul, mul_assoc, show (u.map π).map i' = (u.map π).map i from
    Matrix.ext fun _ _ => DFunLike.congr_fun y _] at s2
  have := congruence_mod_p_k_cancellation (bounded_det_F (map_weight_support_and_adic_conditions_3 recursive_sequence_def i)) (equiv_trans_divisibility_relation_filtration (block_diagonal_map_mul congruence_mod_p_k_reflexive (equiv_symm_divisibility_relation_filtration (map_composition_matrix c1 s))) s2)
  choose t ht using fun r r' => frobenius_approximation_congruence_adic_lifting option_degree_weight.1 PT.1 l' w q (k + 1) _ (Ideal.mem_span_singleton.1 (this r r'))
  obtain ⟨g, hg, e⟩ := lifting_with_ring_hom option_degree_weight.1 hc κ σ option_degree_weight.2.1 option_degree_weight.2.2.1 j P q (map_weight_support_and_adic_conditions_3 ratio_sequence w) (ring_hom_image_preserves twisted_determinant w) (z := of t)
    fun r r' => Ideal.mem_span_singleton.2 (ht r r')
  refine ⟨g, hg, equiv_trans_divisibility_relation_filtration ?_ (block_diagonal_map_mul e congruence_mod_p_k_reflexive)⟩
  rw [show h.map (w.comp i') = (h.map i').map w from rfl, ← eval_shifted, Matrix.map_mul]; exact congruence_mod_p_k_reflexive

theorem main_result_combined_congruence_adic_lifting (h : algebraic_group_decomposition.structural_axioms) (h' : algebraic_group_decomposition.frobenius_twist_conjugation) (ex : etale_mod_p_lifting) (el : formal_etale_algebraic_uniqueness) (quarter_min : theta_functoriality) (cl : main_inductive_statement_pade_approximation_main) (e1 : p_henselian_ring_conditions) (g_inverse_lipschitz : p_henselian_dual_basis) (fb : frobenius_lift_theta_axioms_bundle) : inductive_step_statement_pade_approximation_main :=
    fun n l H s => by
  obtain ⟨c, c0, κ, p_lifts_to_ring⟩ := symplectic_subring_embedding h h' s
  obtain ⟨c₁, -, cl⟩ := cl n l H s
  obtain ⟨c₂, -, fb⟩ := fb n l H s
  refine ⟨c + c₁ + c₂, by omega, fun Λ p μ hp hc w m R _ a ok W _ hΛ σ U option_degree_weight card_le_g I k hu => ?_⟩
  rcases k with _ | k
  · exact ⟨U, I, .id _, ⟨⟨rfl, fun _ => rfl⟩, rfl, .id _, fun _ => id⟩, fun _ _ _ y _ _ _ _ _ _ _ _ _ _ =>
      ⟨y, ⟨rfl, congruence_mod_p_zero_trivial⟩, fun _ z => z.1⟩, fun _ _ _ _ _ _ _ => ⟨1, ⟨one_mem _, map_one_eq_one_congruence_adic_lifting σ⟩, congruence_mod_p_zero_trivial⟩⟩
  obtain ⟨pl, cn⟩ := (cl Λ p μ hp (by omega) w m R a ok W hΛ σ U option_degree_weight card_le_g).2 0 I
  replace fb := fb Λ p μ hp (by omega) w m R a ok
  replace hc : c < p := by omega
  have γ : ∀ {T : Type} [CommRing T], p_adic_complete_regular p T → unit_separated_ring H T := fun P => (κ.parameterized_level_map _ (factorial_unit_in_local_ring hp hc (twisted_discriminant P))).1
  obtain ⟨u, property_N, -, gb_result⟩ := I.ok.2.2
  obtain ⟨B, _, i, ψ, g, b⟩ := inductive_ring_extension_step_construction ex el hp hc κ p_lifts_to_ring U.pad I.ok.1.pad.2 property_N (hu u gb_result) k
  let V : presentation_data_pade_approximation_main p W m := ⟨B, i.comp U.j, fun r => i (U.t r), b.pad, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ p_etale_comp U.etale_and_subring b.etale_and_subring⟩
  obtain ⟨-, -, -, -, loc, r, ε, co, pr⟩ := e1 p W m V option_degree_weight
  obtain ⟨η, choose_property_2, hη⟩ := P_idempotent hp hc κ b.pad b.aut.1 co pr
  obtain ⟨J, π, hm, un, trace_zero_sl2_subalgebra, property_B_monotone_in_R, ub⟩ := loc η
  have hm' : parabolic_automorphism_structure U J (π.comp i) := hm
  obtain ⟨I', -, x', e', φ', G', -⟩ := pl J _ hm'
  have dynamical_system : I'.c.φ.comp π = π.comp ψ := lift_commutes_with_frobenius el hp b.pad b.etale_and_subring J.pad b.p_lifts_to_ring I'.ok.1.pad.2 b.mapped_G_satisfies_condition φ'
  have pair_relation_preserves_integrality : henselian_generic_fiber_condition H (g.map π) := ⟨invertibility_preserved_under_map b.aut.1 π, fun F _ f => (hη F (f.comp π)).1 (un.map f).ne_zero⟩
  have sl := map_composition_matrix dynamical_system b.eq
  obtain ⟨I₁, x₁, e₁⟩ := param_matrix g_inverse_lipschitz option_degree_weight (γ J.pad) w I' (map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 property_N i) π) (by rw [G', gb_result, Matrix.map_mul, map_weight_support_and_adic_conditions_4]; rfl)
    (map_weight_support_and_adic_conditions_3 b.aut π) pair_relation_preserves_integrality sl
  have ev : ∀ {T : Type} [CommRing T] (z : J.S →+* T), I₁.e.map z = g.map (z.comp π) * I.e.map (z.comp (π.comp i)) := fun z => by
    rw [e₁, e', Matrix.map_mul]; rfl
  refine ⟨J, I₁, π.comp i, ⟨hm', x₁.trans x', (adic_complete_finite π b.pad.2 J.pad.2 (.of_surjective _ fun y => ?_)).comp b.fin, fun y d => ?_⟩,
    fun A _ φ y G _ θ P l f h_closure_ops h_fintype ⟨v, volume_bound_measure, matrix_compatibility_under_map, eq⟩ cm => ?_, fun A _ z z' P q e => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, j, d⟩ := trace_zero_sl2_subalgebra y
    rw [un.mul_left_cancel ((map_mul π η η).symm.trans ((congrArg π choose_property_2).trans (mul_one _).symm)), one_pow, one_mul] at d
    exact ⟨x, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 d)).symm⟩
  · obtain ⟨j, d⟩ := property_B_monotone_in_R (i y) d
    refine Ideal.mem_span_singleton.1 ((e1 p W m U option_degree_weight).2.1 ?_)
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨le, q⟩
    obtain ⟨F, _, _, f, rfl⟩ := exists_shift_adjusting Q q
    have z := (map_natCast f p).symm.trans (le (Ideal.mem_span_singleton_self _))
    obtain ⟨f, rfl, t⟩ := b.surjectivity_alpha F f z
    have := smul_zero_is_zero z f _ (Ideal.mem_span_singleton.2 d)
    rw [map_mul, map_pow] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ((hη F f).2 z t))
  · subst eq
    have d := bounded_det_F (map_weight_support_and_adic_conditions_3 (weight_condition_top_lattice_iff_field_extension.2 h_closure_ops.1) φ)
    have cayley_transform_cayley_transform_exponential := (cn A φ y G P l f).1 (nonsing_inv_mul_cancel_left _ G d ▸ relation_mul_limit_integral_valuation (product_inverse_in_S (quotient_ker_map_first h_fintype φ) d)
      (cm ▸ relation_mul_limit_integral_valuation (relation_mul_limit_integral_valuation existence_of_special_element_congruence_adic_lifting (weight_condition_implies_strictly_upper_triangular volume_bound_measure)) h_fintype))
    obtain ⟨G₀, f₀, c₀⟩ := I.fr.2.2.2
    obtain rfl : G = G₀.map y := (fb A φ _ P l).1.unique f (divisibility_height_preserved_under_ring_homomorphism f₀ y cayley_transform_cayley_transform_exponential)
    have i_e_anticommutation := ring_hom_image_preserves I.fr.1 y
    have de := bounded_det_F (weight_condition_top_lattice_iff_field_extension.2 i_e_anticommutation.1)
    obtain ⟨θ, i', f', rfl⟩ : ∃ θ', henselian_generic_fiber_condition H θ' ∧ strict_weight_vanishing H μ θ' ∧ θ' * I.e.map y = θ := ⟨_, degree_preservation_mul h_closure_ops (degree_preservation_inv (γ P) i_e_anticommutation),
      relation_mul_limit_integral_valuation h_fintype (product_inverse_in_S (quotient_ker_map_first I.fr.2.1 y) de), nonsing_inv_mul_cancel_right _ _ de⟩
    have c₁ : commutes_with_all_tovs φ (weight_condition_commute_frobenius p H μ A * u.map y) (weight_condition_commute_frobenius p H μ A * v) θ := right_cancel_invertible_matrix de (by
      rw [mul_assoc, show _ * (θ * _) = _ from cm, Matrix.map_mul, mul_assoc, ← map_commutes_with_compatible_homomorphisms cayley_transform_cayley_transform_exponential.symm, ← Matrix.map_mul (f := y),
        ← show _ * I.e = _ from c₀, gb_result, Matrix.map_mul, Matrix.map_mul, map_weight_support_and_adic_conditions_4, mul_assoc (θ.map φ)])
    have a_convex_comb_tags : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) θ := ⟨i'.1, preservation_under_map_congruence_adic_lifting w P (map_weight_support_and_adic_conditions_3 property_N y) volume_bound_measure f' c₁⟩
    rw [commutes_with_all_tovs, ← mul_assoc, ← weight_condition_element_commutes_with_algebraic_factor (map_weight_support_and_adic_conditions_3 a_convex_comb_tags φ), mul_assoc, mul_assoc] at c₁
    obtain ⟨z, ⟨rfl, total_scale⟩, root_of_unity_or_theta⟩ := b.un A φ y θ P l cayley_transform_cayley_transform_exponential.symm a_convex_comb_tags congruence_mod_p_zero_trivial (by
      rw [← regular_element_cancellation_weight_support_and_adic_conditions P.1 c₁]; simpa only [one_mul] using block_diagonal_map_mul matrix_compatibility_under_map (congruence_mod_p_k_reflexive (g := θ)))
    obtain ⟨t, rfl, unit_l_adic_element⟩ := ub A z P.2 (by
      by_contra z0
      obtain ⟨M, hM, z0⟩ := exists_max_ideal_of_mem_nonunits z0
      obtain ⟨F, _, _, f, rfl⟩ := exists_shift_adjusting M hM.isPrime
      have p0 := (map_natCast f p).symm.trans (prime_in_maximal_ideal_congruence_adic_lifting P hM)
      exact (hη F (f.comp z)).2 p0 (Set.mem_of_eq_of_mem (map_eq_of_congruent_mod_p_pow total_scale p0) (i'.2 F f)) z0)
    refine ⟨t, ⟨rfl, by rw [ev]; exact block_diagonal_map_mul total_scale congruence_mod_p_k_reflexive⟩, fun t' ⟨one_le_y_x, y2⟩ => unit_l_adic_element _ (root_of_unity_or_theta _ ⟨one_le_y_x, ?_⟩)⟩
    rw [ev, one_le_y_x] at y2
    exact congruence_mod_p_k_cancellation de y2
  · obtain ⟨f, hf, t⟩ := iterate_R_ge_two el quarter_min hc κ option_degree_weight σ ((g_inverse_lipschitz p W m U option_degree_weight).1 J _ hm') J.pad I'.ok.1.pad.2 φ' (map_weight_support_and_adic_conditions_3 b.aut π) pair_relation_preserves_integrality sl P q (z.comp J.j) e
    exact ⟨f, hf, by rw [ev, ev, ← e, ← mul_assoc]; exact block_diagonal_map_mul t congruence_mod_p_k_reflexive⟩

end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
