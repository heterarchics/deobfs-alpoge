import Proofs.exponential_lattice_decomp
import Proofs.bilinear_integrality_criterion
import Proofs.lattice_basis_extension
import Proofs.block_diagonal_sigma_decomp
import Proofs.tensor_factorization_galois
import Proofs.galois_lattice_liftability

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {K M L : field_structure_def} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
  {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)}

theorem good_data_structure_galois_lattice_torsion.ad_equiv_t_scalar_action (z : good_data_structure_galois_lattice_torsion X π W φ l) :
    ∃ c θ, noetherian_condition e W c ε θ ∧ ∀ γ : stabilizer_of_intermediate_field K, morphism_data_spectral_diophantine_framework ε π φ γ → ∀ N : ℕ, N ≠ 0 → ∃ U, group_action_lifting.commutes_with_family ε θ γ.1 N U ∧
      ∀ a, N • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.sc_iterate_predicate
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ : ∃ (d : ℂ) (G : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic), ∀ a, relation_data_fast_growing_bounds_algebraic W (replace_form a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.sum_adjugate_product_bound s X.ex_mem_degree_sum
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := nonvanishing_bilinear_form ⟨s, X.ex_mem_degree_sum.ex, y2⟩ 0
  have box_power := integer_valued_sequences.smul_representative_mem two_ne_zero β
  generalize project_to_tail β = b at box_power hβ
  have g_at_base : G b ≠ 0 := fun z => hβ (by simp [bilinear_exponential_form, z])
  obtain ⟨c, θ, ex_mem_degree_sum, h_lift_indep⟩ : ∃ c θ, noetherian_condition e W c ε θ ∧ θ b = 1 := ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.ex_mem_degree_sum.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ g_at_base]⟩, div_self g_at_base⟩
  have c0 := left_ne_zero_of_mul (nonvanishing_bilinear_form ex_mem_degree_sum 0).choose_spec
  have t' : theta_function_axiomatization 2 ε θ := theta_function_axiomatization.independence_descend e.injective (RingHom.id _) c0 (by
    convert linear_form_preservation s two_ne_zero using 2
    exacts [ex_mem_degree_sum.ex _, (ex_mem_degree_sum.coefficient_true_branch _).symm])
  obtain ⟨R, r₁, r₂⟩ := tensor_product_factorization_galois_lattice_torsion iso s X.ex_mem_degree_sum.sg
  refine ⟨c, θ, ex_mem_degree_sum, fun γ ⟨f, k, var_index_eq, hk⟩ N theta_nonvanishing_bound => ?_⟩
  have : Countable algebraic_closure_Q_galois_stabilizer_arithmetic := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).trans (by simp))
  obtain ⟨σ, hσ⟩ := ring_automorphism_lifting.K.embeddings_differ_by_ring_aut e (e.comp (γ.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.project_family_to_universe f
  have integral_operator_analytic := iso.ne
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [left_kernel_of_one_minus_eps]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _, U' a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ := fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have e_operator_linear_combination := multiplicative_map_sum_to_product t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → ∀ a', J • a' ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → γ.1 (ε (cross_term_matrix a a')) = ε (cross_term_matrix (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), e_operator_linear_combination, e_operator_linear_combination, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := exists_continuous_linear_extension U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have range_x_subset_elim_x_y : ∀ x, ∃ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n, replace_form a = lattice_span x := fun x =>
    (integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (approximation_hypotheses_valuation_definitions.is_rat_theta_exponential_symmetry_2 x)).imp fun a k => ⟨integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨x, k⟩, k⟩
  have corrected_q_module_map : 16 * l ∣ J := left_kernel_of_one_minus_eps ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := triple_constraint_set.index_type_constructor (σ := σ) (m := 16 * l) s s ⟨8 * l, by ring⟩ (r₂ _ X.ex_mem_degree_sum.sg.c_prime_is_valid).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := nonvanishing_bilinear_form X.ex_mem_degree_sum 0
      obtain ⟨a, ha⟩ := z.mvpoly_eq_sum_monomials_from_support fun _ => project_to_tail β
      refine Function.ne_iff.2 ⟨replace_form a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.ex_mem_degree_sum.coefficient_true_branch]
      intro o
      refine k ?_
      rw [bilinear_exponential_form, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := range_x_subset_elim_x_y x
      rw [← q, ← map_smul_sigma_decomposition_and_lattice]
      refine (r₂ _ X.ex_mem_degree_sum.sg.c_prime_is_valid).2 _ fun i => ?_
      obtain ⟨y, p⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by ring, mul_smul, map_smul_sigma_decomposition_and_lattice, mul_smul, p]
      exact periodic_scaled X.ex_mem_degree_sum.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := range_x_subset_elim_x_y x
      rw [← q, ← map_smul_sigma_decomposition_and_lattice]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _).comap (nsmulAddMonoidHom J)).map to_rat_linear_map.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := range_x_subset_elim_x_y x
      obtain ⟨a, rfl⟩ := divisibility_existence two_ne_zero a
      obtain ⟨y, p⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 (fx a (integer_valued_sequences.up (by decide) m))
      refine ⟨y, ?_⟩
      rw [approximation_hypotheses_valuation_definitions.isogeny_addition_formula, approximation_hypotheses_valuation_definitions.embed_int_smul, ← p, ← q, Int.cast_ofNat, ← Nat.cast_ofNat (R := ℝ), ← map_smul_sigma_decomposition_and_lattice,
        ← additive_sigma_decomposition_and_lattice, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := range_x_subset_elim_x_y x
      obtain ⟨a', m', q'⟩ := range_x_subset_elim_x_y x'
      obtain ⟨a, rfl⟩ := divisibility_existence m0 a
      rw [← q, ← q', ← map_smul_sigma_decomposition_and_lattice] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (integral_lattice_valuation.injective_integral_lattice_valuation ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 (integrality_criterion_sigma_decomposition_and_lattice (a := a) fun w n => by
        obtain ⟨j, hj⟩ := integer_valued_sequences.bilinear_form_integer_valued m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (integer_valued_sequences.up corrected_q_module_map m) w (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), antisymmetric_bilinear_lattice.e_two_mul_eq_one_of_mem t', map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := ex_eq_one_implies_integer_complex_exponential_fundamentals (r := (cross_term_matrix a w : ℚ)) (by
          rw [← map_one e, ← u, ex_mem_degree_sum.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, map_smul_sigma_decomposition_and_lattice, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, relation_data_fast_growing_bounds_algebraic X.Ω (R i (replace_form a))) = _ * ∏ i, F (R i (V' (replace_form a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.ex_mem_degree_sum.coefficient_true_branch, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (ex (sym (replace_form a) (replace_form a'))) = ex (sym (V' (replace_form a)) (V' (replace_form a')))
      rw [hV, hV, sym_eq_inner_product, sym_eq_inner_product, Complex.ofReal_ratCast, Complex.ofReal_ratCast, ← ex_mem_degree_sum.ex, ← ex_mem_degree_sum.ex,
        hσ, sg a m a' m'])
    (fun x => (range_x_subset_elim_x_y x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨project_to_tail β, integer_valued_sequences.up corrected_q_module_map (integer_valued_sequences.smul_representative_mem m0 β), equals_sigma_decomposition_and_lattice β⟩
  have key : ∀ a, J • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) := fun a m => by
    have : σ (relation_data_fast_growing_bounds_algebraic W (replace_form a)) = d' * relation_data_fast_growing_bounds_algebraic W (V' (replace_form a)) := hd _ ⟨a, m, rfl⟩
    rwa [hV, ex_mem_degree_sum.coefficient_true_branch, ex_mem_degree_sum.coefficient_true_branch, map_mul, hσ, ← mul_assoc] at this
  have var_index_eq := key b (integer_valued_sequences.up (Dvd.dvd.trans ⟨8 * l, by ring⟩ corrected_q_module_map) box_power)
  obtain ⟨w, period_matrix_col0, period_matrix_col1, third_moment_residual⟩ := linear_map_decomposition_sigma_decomposition_and_lattice t' two_ne_zero fx box_power
  rw [period_matrix_col1, t'.affine_transform b w period_matrix_col0, third_moment_residual, h_lift_indep, one_mul, map_one, map_one, mul_one, mul_one] at var_index_eq
  have up : ∀ {a : pair_of_rational_vectors n}, N • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → J • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ := integer_valued_sequences.up (left_kernel_of_one_minus_eps ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), var_index_eq]

end lattice_reindexing_linear_maps.finite_cover_structure

end
