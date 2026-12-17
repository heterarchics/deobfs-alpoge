import Proofs.lie_representation_classification
import Proofs.lattice_generator_induction
import Proofs.sign_form_column_eval
import Proofs.lie_algebra_star_map
import Proofs.lattice_embedding_galois
import Proofs.cartan_image_integer_matrix

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Complex Finset Lie
open W (integrality_conditions_main over_morphism_component_properties irreducibility_and_nonzero)
open matrix_determinant_diophantine_approximation (map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs algebra_homomorphism_data growth_param_conditions exists_good_structure_data)
open LT.A (fixed_weight_structure mu_independent_on_E mu_negates_under_star)
variable {n r : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} {E : filtration_structure_filtration_weight_decomposition} {A : Matrix (Fin r) (Fin r) ℤ}

theorem mu_is (P : root_data_structure L J E A ⊤) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (cm : matrix_entrywise_bounded_analytic E) (σ : fixed_weight_structure) : dominant_weight_condition A (P.μ σ) := by
  rintro _ ⟨i, m, o, rfl⟩
  have nat_literal_bound := (LT.M.bounded_commuting_family.nat_literal_bound P cm σ).2
  have k : ∀ (w : LT.M.G L) (c : ℂ), ad L ℂ (unit_conjugate J) *ᵥ w = (I * c) • w ↔ ⁅show LT.M.G L from (2 : ℂ) • unit_conjugate J, w⁆ = (c * (2 * I)) • w :=
    fun w c => (smul_right_injective (vec_2 n ℂ) (two_ne_zero' ℂ)).eq_iff.symm.trans (Eq.congr
      ((smul_mulVec _ _ _).symm.trans (congrArg (· *ᵥ w) (almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds _ _).symm)) ((smul_smul _ _ _).trans (congrArg (· • w) (by ring))))
  obtain ⟨w, z, -, e⟩ : LT.M.weight_vector_with_integer_data (LT.M.G L) (show LT.M.G L from (2 : ℂ) • unit_conjugate J) (P.μ σ i * (2 * I)) A (fun i => σ ∘ P.e i)
      (fun i => σ ∘ P.f i) (P.μ σ) (A i) m := by
    induction o with
    | z => exact ⟨_, Top.U.bounded_commuting_family.spectrum_ncard P σ i, fun j => (nat_literal_bound.he i j).trans (by rw [zero_vecMul, sub_zero]; exact (Int.cast_smul_eq_zsmul ℂ (A i j) (σ ∘ P.e i)).symm),
        ((k _ _).1 (P.eigenvalue_equation_for_P_e σ i)).trans (by simp)⟩
    | s m j _ ih => exact ih.s nat_literal_bound P.eval_shift_hom.1.two (Top.U.bounded_commuting_family.spectrum_ncard P σ) (fun i => ⟨(k _ _).1 (P.eigenvalue_equation_for_P_e σ i),
        neg_mul (P.μ σ i : ℂ) _ ▸ (k _ _).1 (mul_neg I (P.μ σ i : ℂ) ▸ LT.M.bounded_commuting_family.unit_factor_of_two P cm σ i)⟩) j
  rw [← sub_mul, ← k, ← Int.cast_sub] at e
  rw [sub_dotProduct, single_dotProduct, one_mul]
  generalize P.μ σ i - m ⬝ᵥ P.μ σ = t at e
  change vec_2 n ℂ at w
  replace e : ad L ℂ (unit_conjugate J) *ᵥ w = (I * t) • w := e
  have b := congrArg (· *ᵥ w) (almost_complex_lattice_automorphic.L.ad_left_cubed_is_neg_self left_kernel_of_one_minus_eps)
  simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at b
  have d : ((t * ((t - 1) * (t + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ z b - ((t : ℂ) ^ 3 * (I * I - 1) + t) * I_mul_I
  simp only [Int.cast_eq_zero, mul_eq_zero] at d
  exact abs_le.2 (by omega)
theorem unit_factor_two (cm : matrix_entrywise_bounded_analytic E) : ∃ p : fixed_weight_structure → Prop, ∀ σ τ : fixed_weight_structure, ((∀ x ∈ E, τ x = σ x) → (p τ ↔ p σ)) ∧
    ((∀ x ∈ E, τ x = star (σ x)) → (p τ ↔ ¬ p σ)) := by
  obtain ⟨a, m, z⟩ := cm.2.1
  refine ⟨fun σ => 0 < (σ a).im, fun σ τ => ⟨fun h => by simp only [h a m], fun h => ?_⟩⟩
  have : (σ a).im ≠ 0 := fun e => z (conj_eq_iff_im.1 (σ.injective ((cm.2.2 σ a m).2.trans (conj_eq_iff_im.2 e))))
  simp [h a m, this.le_iff_lt]
def submatrix_reindex (P : root_data_structure L J E A ⊤) (e : Fin r ≃ Fin r) : root_data_structure L J E (A.submatrix e e) ⊤ :=
  ⟨P.e ∘ e, P.f ∘ e, P.c ∘ e, fun σ => P.μ σ ∘ e, ⟨⟨fun i => P.eval_shift_hom.1.two _, fun i j h => P.eval_shift_hom.1.neg _ _ (e.injective.ne h),
    let ⟨d, a, b⟩ := P.eval_shift_hom.1.pos; ⟨d ∘ e, fun i => a _, (congrArg PosDef (Matrix.ext fun i j => by simp)).mp (b.submatrix e.injective)⟩,
    fun S a b => Set.eq_univ_of_forall fun i => e.injective.mem_set_image.1 ((P.eval_shift_hom.1.con (e '' S) (a.image e)
      (Set.forall_mem_image.2 fun i m => e.surjective.forall.2 fun j z => ⟨j, b i m j z, rfl⟩)).ge trivial)⟩, P.eval_shift_hom.2⟩,
    fun i => P.mem _, fun i j => (P.rel _ _).imp_right fun h k => h (e.injective.ne k), fun σ i => P.eigenvalue_equation_for_P_e σ _,
    fun σ i j => P.tor σ _ _, ⟨⟨P.gen.1.1, fun σ i => P.gen.1.2 σ _⟩, fun _ h => P.gen.2 ⟨h.1, fun σ =>
      e.surjective.forall.2 (h.2 σ)⟩⟩, fun W a b σ i j => P.witt_ideal W a (e.surjective.forall.2 b) σ _ _⟩
theorem exists_structure_with_range_property (mv : conjugate_symmetry_step) (tb : lie_algebra_diagonalization_property) {D : data_bundle_almost_complex_lattice_automorphic} (a : irreducibility_and_nonzero D) (b : exists_good_structure_data D) : ∃ J ∈ D.X, ∃ (E : filtration_structure_filtration_weight_decomposition) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) ℤ) (P : root_data_structure D.L J E A ⊤), matrix_entrywise_bounded_analytic E ∧ P.normalization_structure ∧ root_system_properties_root_system_killing_form A (Set.range P.μ) := by
  classical
  obtain ⟨J, x, E, r, A, P, cm, F, witt_trunc_lift, r2⟩ := b
  have x' := connectedComponentIn_subset _ _ x
  have idempotent_commutes_with_ad : D.X = affine_set D.L J := connectedComponentIn_eq x
  obtain ⟨p, hp⟩ := unit_factor_two cm
  have star_pair_index : ∀ σ, ¬ p σ → -P.μ σ ∈ P.μ '' {σ | p σ} := fun σ h =>
    ⟨σ.trans LT.A.matrix_conjugate, ((hp σ _).2 fun _ _ => rfl).2 h, mu_negates_under_star P fun _ _ => rfl⟩
  obtain ⟨σ, z⟩ := Top.U.nonzero_mu_component P x' fun z => a.1 (by
    obtain ⟨Y, -, -, e⟩ := (L.lie_algebra_property_instance _ _ J x').2.2.2.2.2.1 _ (idempotent_commutes_with_ad.le (mem_connectedComponentIn D.mem))
    rw [e, z, mulVec_zero])
  obtain ⟨e, f, h, t⟩ := tb r A (P.μ '' {σ | p σ}) P.eval_shift_hom.1 witt_trunc_lift r2 (Set.forall_mem_image.2 fun σ _ => mu_is P x' cm σ)
    ((em (p σ)).elim (fun k => ⟨_, ⟨σ, k, rfl⟩, z⟩) fun k => ⟨_, star_pair_index σ k, neg_ne_zero.2 z⟩)
  obtain ⟨J', y, P', F', m⟩ := mv _ _ J x' E r _ (submatrix_reindex P e) cm (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (W_x_T_l _ · _) (neg_neg _)).mp (Top.U.negation_of_bounded_function (h _ (star_pair_index σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, mu_negates_under_star P k]
  refine ⟨J', idempotent_commutes_with_ad.ge y, E, r, _, P', cm, F', m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, star_pair_index σ k, (neg_neg _).symm⟩]
theorem trace_quadratic_form_identity {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {ϱ : Fin D.n → sq_matrix m ℚ} {q : ℚ} (h : ∀ x, (complex_matrix_linear_combination ϱ x * complex_matrix_linear_combination ϱ x).trace = q * (x ⬝ᵥ transpose_relation D.L ℂ *ᵥ x))
    (v : vec_2 D.n ℝ) : ((∑ k, v k • over_morphism_component_properties (ϱ k)) ^ 2).trace = q * (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) := ofReal_injective (by
  rw [ofReal_mul, LT.A.real_bilinear_form_complex_coeq, ofReal_ratCast, ← h]
  simp [sq, trace, mul_apply, complex_matrix_linear_combination, map_ofReal_formula, over_morphism_component_properties, unit_conjugate, Matrix.sum_apply])

theorem comprehensive_property_bundle_matrix_factorization_inductive : comprehensive_ten_hypotheses_imply_eleventh := by
  intro mv tb lv compose_power_map psi main_existence_with_fiber_data cut sub main_structural_instance complex_vanishing_condition_from_trace_rank gen teichm_ller_lift D h_remaining_16 weighted_j_derivative diag_combine
  classical
  obtain ⟨J, left_kernel_of_one_minus_eps, E, r, A, P, cm, F, ϖ, s, col, I', β₀, π, t⟩ := exists_structure_with_range_property mv tb h_remaining_16 diag_combine
  obtain ⟨p, hp⟩ := unit_factor_two cm
  choose! N hN using fun μ m => (t.mu μ m).2
  obtain ⟨n, n1, shift_two⟩ : ∃ n : fixed_weight_structure → ℤ, (∀ σ τ : fixed_weight_structure, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) →
      n τ = -n σ - 1)) ∧ ∀ i σ, ∀ q ∈ p_adic_field_data s (I' i) (π i), q.1 ⬝ᵥ P.μ σ = n σ ∨ q.1 ⬝ᵥ P.μ σ = n σ + 1 := by
    refine ⟨fun σ => if p σ then N (P.μ σ) else -N (-P.μ σ) - 1, fun σ τ => ⟨fun k => by simp only [(hp σ τ).1 k, mu_independent_on_E P k],
      fun k => by by_cases q : p σ <;> simp [(hp σ τ).2 k, q, mu_negates_under_star P k]⟩, fun i σ q m => ?_⟩
    have a := hN _ ⟨σ, rfl⟩ i q q.2 (mem_filter.1 m).2
    have b := hN _ ⟨σ.trans LT.A.matrix_conjugate, mu_negates_under_star P (σ := σ) fun _ _ => rfl⟩ i q q.2 (mem_filter.1 m).2
    rw [dotProduct_neg] at b
    dsimp only
    omega
  obtain ⟨η, hη, ρ, m, β, ϱ, ψ, a, z, M⟩ := main_existence_with_fiber_data D J E r A P ϖ s col n left_kernel_of_one_minus_eps cm F t.ws n1
  have extract_witness_from_existential_bounded_field_degree_framework := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, choice_q_H_pi_bound⟩ := lv r A ϖ s col E η P.μ t.ws hη extract_witness_from_existential_bounded_field_degree_framework
  replace compose_power_map := compose_power_map r A ϖ s col E η P.μ t.ws hη extract_witness_from_existential_bounded_field_degree_framework
  replace psi := psi r A ϖ s col E η P.μ t.ws hη extract_witness_from_existential_bounded_field_degree_framework
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : algebraic_structure_data_centralizer_adjoin_approximation s), main_structure_graded_algebra_evaluation_complex J E h ν (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col univ) ρ β ϱ ψ a z n →
      kl_pair_conditions E h ν (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col univ) K K' → ∀ i, main_structure_graded_algebra_evaluation_complex J E h ν (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col univ) (![ρ, matrix_conjugate ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (main_structural_instance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', matrix_right_inverse, -, unit_shift_lemma, pair_four_eq_neg_2⟩ := compose_power_map univ I' β₀ π t.matrix_entry_bound_conjTranspose
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.matrix_int_to_zmod.1).2 _ _ K K' (fun i => (choice_q_H_pi_bound _ _ _ t.matrix_entry_bound_conjTranspose i (π i)).1) (matrix_right_inverse _ subset_rfl) unit_shift_lemma h_remaining_16 weighted_j_derivative diag_combine
  have bounded_integral_matrix := two ρ β K K' M (matrix_right_inverse _ subset_rfl)
  have ad : ∀ i, local_data_structure_p_adic_valuation_galois_2 (![ρ, matrix_conjugate ρ K K'] i) (trace_sequence (p_adic_field_data s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (main_structural_instance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bounded_integral_matrix i)).2.1 (linear_map_lift (p_adic_field_data s (I' i) (π i))) fun p q => by
    rw [linear_map_lift, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  obtain ⟨o, N₀, triangular_action_conditions, ho⟩ := t.pr
  have p1 := fun i => complex_vanishing_condition_from_trace_rank _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bounded_integral_matrix i) _ _ _ _ N₀ _ (choice_q_H_pi_bound _ _ _ t.matrix_entry_bound_conjTranspose i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (shift_two i) ((ho i).2 ▸ (choice_q_H_pi_bound _ _ _ t.matrix_entry_bound_conjTranspose i (π i)).2 o (ho i).1)
  obtain ⟨-, -, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := main_structural_instance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (matrix_right_inverse _ subset_rfl) (pair_four_eq_neg_2 col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.transpose_relation
  have height_bound_implications : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.exists_weight_one o).imp fun _ => mem_filter.2)
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 height_bound_implications
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, integrality_conditions_main (τ i) y = y → ∀ v ∈ D.pp y, integrality_conditions_main (τ i) v = v →
      ((∑ k, v k • over_morphism_component_properties (ϱ k)) ^ 2 * over_morphism_component_properties (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 double_submodule_via_product v triple_product_of_t_minus_one_is_zero u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 double_submodule_via_product).2 v triple_product_of_t_minus_one_is_zero u4), trace_quadratic_form_identity hq]
    push_cast
    ring⟩
  refine ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨c, ⟨⟨q_bracket_bound, pm_identity, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, left_kernel_of_one_minus_eps, fun i => (c.inv i).2.2.2, c.tr⟩, ev_negation_identity⟩, four_arg_typed_product,
    fun i => (p1 i).2.1, g2, fun i => ?_⟩, field_extension_rational_function_closure, _, pr⟩
  have lv := (choice_q_H_pi_bound _ _ _ t.matrix_entry_bound_conjTranspose i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2, cancellation_mod_three, existence_bound_nat_param, R⟩ := sub _ _ _ _ _ _ _ _ (bounded_integral_matrix i).matrix_int_to_zmod.1 _ _ _ lv (ad i) (c.inv i).1 (c.inv i).2.2.2 weighted_j_derivative
  obtain ⟨k, g, β', t1, t2⟩ := t.property_downward i
  obtain ⟨G, G', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, -⟩ := compose_power_map _ _ β' 0 t1
  obtain ⟨u1, double_submodule_via_product⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', index_three, bound_iterated⟩ := double_submodule_via_product _ _ G G' (fun j => (choice_q_H_pi_bound _ _ _ t1 j 0).1) (matrix_right_inverse _ subset_rfl) unit_shift_lemma s1.hom.1 cancellation_mod_three existence_bound_nat_param
  obtain ⟨U', un⟩ := psi _ _ _ g t2 (t1.sub 0).2
  have M' := two _ _ G G' (bounded_integral_matrix i) (matrix_right_inverse _ (subset_univ _))
  have coroot_commutes_with_other_e := he i
  generalize ![ρ, matrix_conjugate ρ K K'] i = ρ at M' R u1 index_three bound_iterated
  generalize ![β, K' * β] i = β at M' coroot_commutes_with_other_e
  have all : ∀ j, algebraic_conditions H J' E h ν (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col (I' i)) (![ρ, matrix_conjugate ρ G G'] j ∘ₗ (map_ofReal_formula φ).mulVecLin) ∧ local_data_structure_p_adic_valuation_galois_2 (![ρ, matrix_conjugate ρ G G'] j ∘ₗ
      (map_ofReal_formula φ).mulVecLin) (trace_sequence (p_adic_field_data s (univ.image g) 0)) (τ' j) ∧ point_satisfies_conditions (![β, G' * β] j) (linear_map_lift (p_adic_field_data s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, index_three, coroot_commutes_with_other_e⟩, u1 G G' (matrix_right_inverse _ subset_rfl), bound_iterated, ?_⟩
    have i_two_ge_one := (matrix_right_inverse _ subset_rfl).inv.1
    show G' * β * map_ofReal_formula (e i) = linear_map_lift (p_adic_field_data s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * map_ofReal_formula (e i) = _ from coroot_commutes_with_other_e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← i_two_ge_one, ← mul_assoc, mul_assoc G', matrix_left_inverse _ lv.submatrix_2.2.2, ← mul_assoc,
      mul_eq_one_comm.1 i_two_ge_one, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1, c', fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, h_approx_field, v1, -, -, -, R''⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ (choice_q_H_pi_bound _ _ _ t1 j 0).1 b (c'.inv j).1 (c'.inv j).2.2.2 cancellation_mod_three
  obtain ⟨e', w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := teichm_ller_lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) H H' φ (φ * φ') J' h_approx_field _ _ _ U' (e i) R' (by
    rwa [show map_ofReal_formula (φ * φ') = map_ofReal_formula φ * map_ofReal_formula φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1, w_of_EE_identity, w_of_WEx_identity, s2.symm ▸ W_cubed_zero⟩

end almost_complex_lattice_automorphic.matrix_factorization_inductive
