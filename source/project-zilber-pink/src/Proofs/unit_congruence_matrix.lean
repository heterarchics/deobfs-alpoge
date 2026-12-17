import Proofs.block_diagonal_symplectic
import Proofs.level3_conjugation_embedding

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
open Matrix matrix_quadratic_form_bounds matroid_structure_entropy_decomposition_determinant_4
open W (integrality_conditions_main over_morphism_component_properties height_growth_structure symplectic_structure Pair denominators_bounded_by)
open matrix_determinant_diophantine_approximation (transformed_trace_formula data_structure_height_bounds_and_theta_series_approximation evaluation_norm_bound admissible_automorphism transfer_structure_embedding_tower_proportionality threshold_count delta_approximation_relation good_element_structure_valuation_integral_closure_convergence map_int_to_rat)
variable {m g g' X Y B : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a e' e₂ : sq_matrix m ℚ} {z : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
  {x x' y : vec_2 D.n ℝ} {q : ℚ} {i : Fin 2} {l l' : sq_matrix D.n ℚ} {S T : Matrix (fin_g_coproduct g) (Fin m ⊕ fin_g_coproduct g') ℚ}
  {S' T' : Matrix (Fin m ⊕ fin_g_coproduct g') (fin_g_coproduct g) ℚ} {σ : triplet_structure g'} {h k : sq_matrix D.n ℝ}
variable (R : lie_algebra_data ρ ψ a z y t e X q) (V : OpSubgroupStructure ρ ψ a e' z e y q i l) (F : is_eisenstein_conjugate ψ e' S S') (hσ : σ ∈ symm_implies g')
include R
theorem matrix_intertwining_commutation {A : sq_matrix m ℝ} (u : A * over_morphism_component_properties a = over_morphism_component_properties a * A) (v : ∀ x, A * linear_map_from_basis ρ x = linear_map_from_basis ρ (k *ᵥ x) * A) (w : structure_morphism_data ρ ψ a h (e i) e')
    (w' : structure_morphism_data ρ ψ a (k * h) (e i) e₂) : over_morphism_component_properties e₂ * A = A * over_morphism_component_properties e' := by
  have p := R.pair.1
  obtain ⟨A₁, a1, bound_iterated⟩ := w
  obtain ⟨A₂, a2, k_leq_R_bound⟩ := w'
  have inv_gamma_mul_eq_one := (lift_inv_x p a2).2.1
  obtain ⟨c, hc⟩ : ∃ c, A₂ * c = A * A₁ := ⟨A₂⁻¹ * (A * A₁), by rw [← mul_assoc, inv_gamma_mul_eq_one, one_mul]⟩
  have U := IsUnit.of_mul_eq_one _ inv_gamma_mul_eq_one
  have := commute_with_adjoin_element ((cast_preserves_multiplication _ _).symm.trans ((congrArg over_morphism_component_properties (p.inv i).2.2.2.2.2.1.symm).trans (cast_preserves_multiplication _ _))) (double_centralizer_in_adjoin_singleton (A := c) R.eventually_bounded_equiv
    (U.mul_left_cancel (by rw [← mul_assoc, hc, mul_assoc, a1.2.1, ← mul_assoc, u, ← mul_assoc, a2.2.1, mul_assoc, mul_assoc, hc]))
    fun x => U.mul_left_cancel (by
      rw [← mul_assoc, hc, mul_assoc, a1.2.2, ← mul_assoc, v, ← mul_assoc, a2.2.2, mul_assoc, mul_assoc, hc, mulVec_mulVec]))
  exact (IsUnit.of_mul_eq_one _ (lift_inv_x p a1).2.1).mul_right_cancel (by
    rw [mul_assoc, ← hc, ← mul_assoc, k_leq_R_bound, mul_assoc, this, ← mul_assoc, hc, mul_assoc, mul_assoc, bound_iterated])
include V F hσ
theorem indicator_nnreal_module_map_teichmuller (V' : OpSubgroupStructure ρ ψ a e₂ z e y q i l') (F' : is_eisenstein_conjugate ψ e₂ T T') (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) (hx' : k *ᵥ x ∈ symplectic_structure D (over_morphism_component_properties l')) (d : data_structure_height_bounds_and_theta_series_approximation Y T)
    (d' : data_structure_height_bounds_and_theta_series_approximation Y S') (b : data_structure_height_bounds_and_theta_series_approximation Y e') {A : sq_matrix m ℤ} (o : A.det ≠ 0) (s : (ψ⁻¹ * (cast_vec_int_to_rat A)ᵀ * ψ * cast_vec_int_to_rat A).trace + (g' + g' : ℕ) ≤ Y)
    (u : cast_vec_int_to_rat A * a = a * cast_vec_int_to_rat A) (v : ∀ x, over_morphism_component_properties (cast_vec_int_to_rat A) * linear_map_from_basis ρ x = linear_map_from_basis ρ (k *ᵥ x) * over_morphism_component_properties (cast_vec_int_to_rat A)) (w : structure_morphism_data ρ ψ a h (e i) e')
    (w' : structure_morphism_data ρ ψ a (k * h) (e i) e₂) (hB : (Y + 2) ^ 3 ≤ B) : ∃ φ, delta_approximation_relation B (low_range_reflection ρ z S S' σ x) (low_range_reflection ρ z T T' σ (k *ᵥ x)) φ := by
  have p := R.pair.1
  have one_point_measure_def : data_structure_height_bounds_and_theta_series_approximation 1 (cast_vec_int_to_rat A) := integral_iff_exists_denom.2 ⟨1, one_pos, le_rfl, by rw [Nat.cast_one, one_smul]; exact twist_unit A⟩
  replace o : IsUnit (cast_vec_int_to_rat A).det := ((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 o)).isUnit
  generalize cast_vec_int_to_rat A = A at *
  replace u := (cast_preserves_multiplication _ _).symm.trans ((congrArg over_morphism_component_properties u).trans (cast_preserves_multiplication _ _))
  have c : e₂ * A = A * e' := matrix_rat_to_real_injective_commuting_element_lifts ((cast_preserves_multiplication _ _).trans ((matrix_intertwining_commutation R u v w w').trans (cast_preserves_multiplication _ _).symm))
  have j : over_morphism_component_properties A * shifted_vector_descent_approximation_framework ρ z x = shifted_vector_descent_approximation_framework ρ z (k *ᵥ x) * over_morphism_component_properties A := by
    simp only [shifted_vector_descent_approximation_framework, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, v, commute_with_adjoin_element u p.cm.2.2.2.2.2.1]
  have transition_matrix_e7_padic_matrix_and_dense_action : adjoint_pair_integral_symplectic_embedding ψ A (ψ⁻¹ * Aᵀ * ψ) := by rw [adjoint_pair_integral_symplectic_embedding, mul_assoc, mul_nonsing_inv_cancel_left _ _ p.cm.2.1.isUnit]
  have e_map_i_idempotent := (V.mv x hx).2.2.1
  have tr := index_var (embed_to_r_vector R hx.1) (embed_to_r_vector R hx'.1) (intertwining_extension j) transition_matrix_e7_padic_matrix_and_dense_action.r ((cast_preserves_multiplication _ _).symm.trans (congrArg over_morphism_component_properties V.id.1)) V.id.2.1.r
    (e_map_i_idempotent.smul_right _).exp_right
  rw [← cast_preserves_multiplication, ← cast_preserves_multiplication, cast_preserves_trace, cast_preserves_trace, Rat.cast_le] at tr
  refine ⟨_, trace_bound_transfer R V F hσ V' F' hσ hx hx' d d' (φ := fromBlocks (A * e') 0 0 1) (φ' := fromBlocks A⁻¹ 0 0 1)
    (integral_matrix_block_diagonal (one_mul Y ▸ derivation_map_mul_product_rule one_point_measure_def b) integer_matrix_one) (by simp [fromBlocks_multiply, nonsing_inv_mul_cancel_left _ _ o])
    (by simp [fromBlocks_multiply, ← c, ← mul_assoc, V'.id.1]) (by simp [fromBlocks_multiply, mul_assoc, V.id.1]) ?_
    ((transition_matrix_e7_padic_matrix_and_dense_action.mul V.id.2.1).reindex_family_via_equiv_structure_transfer_via_reindexing adjoint_pair_integral_symplectic_embedding.one_2) (le_trans ?_ ((add_le_add_left tr _).trans s)) hB⟩
  · rw [show construct_H_from_e (fromBlocks (A * e') 0 0 (1 : matrix_over g' ℚ)) = fromBlocks (over_morphism_component_properties (A * e')) 0 0 1 by simp [fromBlocks_map, over_morphism_component_properties], cast_preserves_multiplication]
    simp [fromBlocks_multiply, mul_assoc, e_map_i_idempotent.eq, ← mul_assoc (over_morphism_component_properties A), j]
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one, trace_from_blocks_symplectic_intertwining, trace_one, Fintype.card_sum, Fintype.card_fin]
    rw [mul_assoc e', trace_mul_comm e', mul_assoc, mul_assoc A, V.id.1, ← mul_assoc]
theorem inst_mem_setOf (d : data_structure_height_bounds_and_theta_series_approximation Y S) (d' : data_structure_height_bounds_and_theta_series_approximation Y S') {A : Set (vec_2 D.n ℝ)} (hA : A ⊆ symplectic_structure D (over_morphism_component_properties l)) {d₀ : ℕ} (d0 : 0 < d₀)
    (sum_x_coords : ∀ (N : ℕ) (G : sq_matrix m ℤ), 0 < N → ∀ x ∈ A, ∀ x' ∈ A, congruent_mod_n (d₀ * N) G 1 → (cast_vec_int_to_rat G)ᵀ * ψ * cast_vec_int_to_rat G = ψ → cast_vec_int_to_rat G * (1 - e') = 1 - e' →
      over_morphism_component_properties (cast_vec_int_to_rat G) * (shifted_vector_descent_approximation_framework ρ z x * over_morphism_component_properties e') = shifted_vector_descent_approximation_framework ρ z x' * over_morphism_component_properties e' * over_morphism_component_properties (cast_vec_int_to_rat G) → ∃ γ ∈ D.tag_of N, map_int_to_rat γ * l = l * map_int_to_rat γ ∧ almost_complex_lattice_automorphic.multiplicative_action_instance γ '' A = A ∧
        almost_complex_lattice_automorphic.multiplicative_action_instance γ x = x' ∧ ∀ y, integrality_conditions_main l y = y → over_morphism_component_properties (cast_vec_int_to_rat G) * (shifted_vector_descent_approximation_framework ρ z y * over_morphism_component_properties e') = shifted_vector_descent_approximation_framework ρ z (almost_complex_lattice_automorphic.multiplicative_action_instance γ y) * over_morphism_component_properties e' * over_morphism_component_properties (cast_vec_int_to_rat G)) :
    ∃ d ≤ d₀ * (Y * Y) * (8 * g' + 1), good_element_structure_valuation_integral_closure_convergence D l (low_range_reflection ρ z S S' σ) D.tag_of A d := by
  obtain ⟨n, n0, n1, shift_two, degree_triple⟩ := exists_bounded_scaling_annihilates d d'
  refine ⟨d₀ * n * (8 * g' + 1), by gcongr, by positivity, fun N triangular_action_conditions _ x hx x' hx' δ cg w => ?_⟩
  have G : is_eisenstein_conjugate (over_morphism_component_properties ψ) (over_morphism_component_properties e') (construct_H_from_e S) (construct_H_from_e S') := F.map (Rat.castHom ℝ)
  have ok := fun {y} => chosen_element_properties (x := y) R V F hσ
  have ac : ∀ τ ∈ symm_implies g, matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 τ ∈ symm_implies g ∧ construct_H_from_e (cast_vec_int_to_rat δ.1) * cast_to_complex τ = cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 τ) * construct_H_from_e (cast_vec_int_to_rat δ.1) := fun τ h =>
    (show torus_fourier_theta_series.over_morphism_component_properties δ.1 = construct_H_from_e (cast_vec_int_to_rat δ.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm) ▸ torus_fourier_theta_series.integral_conj_preserves_set_and_commutation helper_lemma δ h
  have c1 := (ac _ (ok (hA hx)).1).2
  rw [← w] at c1
  choose K hK using cg
  have eK : cast_vec_int_to_rat δ.1 - 1 = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • (n : ℚ) • cast_vec_int_to_rat (of K) := Matrix.ext fun a b => by
    have := congrArg (Int.cast : ℤ → ℚ) (hK a b)
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply, map_apply, of_apply, smul_eq_mul, eq_intCast] at this ⊢
    push_cast at this ⊢
    rw [this]; ring
  have sp : (cast_vec_int_to_rat δ.1)ᵀ * J (Fin g) ℚ * cast_vec_int_to_rat δ.1 = J (Fin g) ℚ := by
    rw [← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 δ.2]
  have inv_apply_2 : cast_vec_int_to_rat δ.1 * cast_vec_int_to_rat δ⁻¹.1 = 1 := Matrix.map_mul.symm.trans (by
    rw [show δ.1 * δ⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel δ), Matrix.map_one _ (map_zero _) (map_one _)])
  generalize cast_vec_int_to_rat δ⁻¹.1 = Δ' at inv_apply_2
  generalize cast_vec_int_to_rat δ.1 = Δ at *
  have transition_matrix_e7_padic_matrix_and_dense_action : adjoint_pair_integral_symplectic_embedding (J (Fin g) ℚ) Δ Δ' := by rw [adjoint_pair_integral_symplectic_embedding, ← congrArg (· * Δ') sp, mul_assoc, inv_apply_2, mul_one]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = coefficient_true_branch S S' (0, 1) := ⟨_, rfl⟩
  have ae : adjoint_pair_integral_symplectic_embedding (J (Fin g) ℚ) ε ε := hε ▸ F.val_adjugate F (adjoint_pair_integral_symplectic_embedding.reindex_family_via_equiv_structure_transfer_via_reindexing (M := 0) (M' := 0) (by simp [adjoint_pair_integral_symplectic_embedding]) adjoint_pair_integral_symplectic_embedding.one_2)
  have cartan_element_bracket_action : (ε * ε).trace = 2 * g' := by rw [hε, block_diagonal_linear_map_multiplication F, block_diagonal_linear_map_trace F]; simp [two_mul]
  have main_bounded_result : Z ((n : ℚ) • ε) := hε ▸ shift_two _ (Z.reindex_family_via_equiv_structure_transfer_via_reindexing (fun _ _ => zero_mem _) integer_matrix_one)
  have ce : ∀ y ∈ A, ∀ y' ∈ A, construct_H_from_e ε * cast_to_complex (low_range_reflection ρ z S S' σ y) = cast_to_complex (low_range_reflection ρ z S S' σ y') * construct_H_from_e ε := fun y u y' v => by
    rw [(ok (hA u)).2, (ok (hA v)).2, hε, construct_H_from_e, block_diagonal_linear_map_commutes_with_map, block_diagonal_linear_map_multiplication G, block_diagonal_linear_map_multiplication G, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), zero_mul, zero_mul, mul_zero, one_mul, mul_one]
  have lt : 4 * (2 * g' : ℚ) < ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) ^ 2 := by
    have : 8 * g' + 1 ≤ d₀ * N * (8 * g' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact_mod_cast (by nlinarith : 4 * (2 * g') < (d₀ * N * (8 * g' + 1)) ^ 2)
  have e1 : Δ * ε = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [construct_H_from_e, Matrix.map_mul, mul_assoc, ce x hx x hx, ← mul_assoc, c1, mul_assoc]) (ce x hx x' hx')
    (by rw [← sub_one_mul, eK, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm]) ((twist_unit _).mul main_bounded_result) (by
      rw [norm_via_symplectic_trace (transition_matrix_e7_padic_matrix_and_dense_action.mul ae), mul_assoc, ← mul_assoc Δ', mul_eq_one_comm.1 inv_apply_2, one_mul, cartan_element_bracket_action]) (by rw [norm_via_symplectic_trace ae, cartan_element_bracket_action]) lt
  have e2 : ε * Δ = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [construct_H_from_e, Matrix.map_mul, mul_assoc, c1, ← mul_assoc, ce x' hx' x' hx', mul_assoc]) (ce x hx x' hx')
    (by rw [← mul_sub_one, eK, mul_smul_comm, mul_smul_comm, ← smul_mul_assoc]) (main_bounded_result.mul (twist_unit _)) (by
      rw [norm_via_symplectic_trace (ae.mul transition_matrix_e7_padic_matrix_and_dense_action), ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, inv_apply_2, one_mul, cartan_element_bracket_action]) (by rw [norm_via_symplectic_trace ae, cartan_element_bracket_action]) lt
  obtain ⟨g₀, b, c, f, hg⟩ : ∃ g₀ b c f, S' * Δ * S = fromBlocks g₀ b c f := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have s1 : ε * S = S * fromBlocks (0 : sq_matrix m ℚ) 0 0 (1 : matrix_over g' ℚ) := by
    rw [hε, eval_monomial_eq_theta, Matrix.mul_assoc, F.e, Matrix.mul_assoc]; simp [fromBlocks_multiply]
  have s2 : S' * ε = fromBlocks (0 : sq_matrix m ℚ) 0 0 (1 : matrix_over g' ℚ) * S' := by
    rw [hε, eval_monomial_eq_theta, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.e]; simp [fromBlocks_multiply]
  have f1 : fromBlocks g₀ b c f * fromBlocks (0 : sq_matrix m ℚ) 0 0 (1 : matrix_over g' ℚ) = fromBlocks e' 0 0 1 * fromBlocks (0 : sq_matrix m ℚ) 0 0 (1 : matrix_over g' ℚ) := by
    rw [← hg, ← F.e, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← s1, ← Matrix.mul_assoc Δ, e1]
  have f2 : fromBlocks (0 : sq_matrix m ℚ) 0 0 (1 : matrix_over g' ℚ) * fromBlocks g₀ b c f = fromBlocks (0 : sq_matrix m ℚ) 0 0 (1 : matrix_over g' ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc S' ε, e2]
  have l_fixes_vector_c : fromBlocks g₀ b c f * fromBlocks e' 0 0 1 = fromBlocks g₀ b c f := by rw [← hg, Matrix.mul_assoc, F.b_matrix_equality_from_gamma]
  have bracket_mul_vec_commute_phi : fromBlocks e' 0 0 1 * fromBlocks g₀ b c f = fromBlocks g₀ b c f := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.r]
  have bracket_c_a_zero : (fromBlocks g₀ b c f)ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks g₀ b c f =
      fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, transpose_mul, transpose_mul, Matrix.mul_assoc Sᵀ, Matrix.mul_assoc Δᵀ, F.a, ← Matrix.mul_assoc _ S',
      ← neg_neg (_ * S'), ← F.b, ← congrArg (fun M => -(Sᵀ * M) * S) sp]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S S', F.i, Matrix.one_mul]
  have G_property_6 : Δ = S * fromBlocks g₀ b c f * S' := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.i, Matrix.one_mul, Matrix.mul_assoc, F.i, Matrix.mul_one]
  obtain ⟨K₁, matrix_right_inverse⟩ := Z.ex (A := ((n : ℚ) • (S' * cast_vec_int_to_rat (of K) * S)).toBlocks₁₁) fun a b => degree_triple _ (twist_unit _) _ _
  have G_property_7 : cast_vec_int_to_rat (1 + (d₀ * N * (8 * g' + 1)) • K₁) = g₀ + (1 - e') := by
    have := congrArg (fun M => (S' * M * S).toBlocks₁₁) eK
    simp only [Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_one, F.e, Matrix.mul_smul, Matrix.smul_mul] at this
    rw [add_sub_left_comm, show g₀ - e' = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • cast_vec_int_to_rat K₁ from matrix_right_inverse ▸ this, Nat.cast_smul_eq_nsmul]
    exact (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_nsmul]; rfl)
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    fromBlocks_inj] at f1 f2 l_fixes_vector_c bracket_mul_vec_commute_phi
  obtain ⟨-, rfl, -, rfl⟩ := f1
  obtain ⟨-, -, rfl, -⟩ := f2
  replace bracket_c_a_zero : g₀ᵀ * ψ * g₀ = ψ * e' := by simpa [fromBlocks_multiply, fromBlocks_transpose] using bracket_c_a_zero
  have exp_decay_factor := V.id.1
  have g1 : over_morphism_component_properties g₀ * over_morphism_component_properties e' = over_morphism_component_properties g₀ := (cast_preserves_multiplication _ _).symm.trans (congrArg over_morphism_component_properties l_fixes_vector_c.1)
  have g2 : over_morphism_component_properties e' * over_morphism_component_properties g₀ = over_morphism_component_properties g₀ := (cast_preserves_multiplication _ _).symm.trans (congrArg over_morphism_component_properties bracket_mul_vec_commute_phi.1)
  have eq : ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ∀ y' ∈ symplectic_structure D (over_morphism_component_properties l), construct_H_from_e Δ * cast_to_complex (low_range_reflection ρ z S S' σ y) = cast_to_complex (low_range_reflection ρ z S S' σ y') * construct_H_from_e Δ ↔
      over_morphism_component_properties (g₀ + (1 - e')) * (shifted_vector_descent_approximation_framework ρ z y * over_morphism_component_properties e') = shifted_vector_descent_approximation_framework ρ z y' * over_morphism_component_properties e' * over_morphism_component_properties (g₀ + (1 - e')) := fun y u y' v => by
    have c := (V.mv y u).2.2.1.eq
    rw [(ok u).2, (ok v).2, G_property_6, ← eval_monomial_eq_theta, construct_H_from_e, block_diagonal_linear_map_commutes_with_map, block_diagonal_linear_map_multiplication G, block_diagonal_linear_map_multiplication G, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one,
      block_diagonal_injectivity_condition G, show g₀.map (Rat.castHom ℝ) = over_morphism_component_properties g₀ from rfl, g1, mul_assoc (shifted_vector_descent_approximation_framework ρ z y'), g2, ← mul_assoc, g2, mul_assoc (over_morphism_component_properties g₀), ← c, ← mul_assoc,
      ← mul_assoc (over_morphism_component_properties (_ + _)), mul_assoc (shifted_vector_descent_approximation_framework ρ z y'), ← cast_preserves_multiplication (_ + _), ← cast_preserves_multiplication _ (_ + _), add_mul, mul_add, sub_mul, mul_sub, exp_decay_factor, l_fixes_vector_c.1,
      bracket_mul_vec_commute_phi.1, one_mul, mul_one, sub_self, add_zero, g1, ← mul_assoc (over_morphism_component_properties e'), (V.mv y' v).2.2.1.eq, mul_assoc, mul_assoc, ← mul_assoc (over_morphism_component_properties e'),
      g2, g1]
  obtain ⟨γ, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure⟩ := sum_x_coords N _ triangular_action_conditions x hx x' hx' (fun a b => ⟨(8 * g' + 1) * K₁ a b, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; push_cast; ring⟩) (by
      rw [G_property_7, transpose_add, add_mul, (adjoint_pair_integral_symplectic_embedding.one_2.sub_2 V.id.2.1 :), add_mul, mul_add, bracket_c_a_zero, ← bracket_mul_vec_commute_phi.1, transpose_mul, mul_assoc g₀ᵀ, V.id.2.1]
      simp [mul_assoc, mul_add, mul_sub, sub_mul, exp_decay_factor, ← mul_assoc e' e'])
    (by rw [G_property_7, add_mul, mul_sub, l_fixes_vector_c.1, mul_one, sub_self, zero_add, (IsIdempotentElem.one_sub exp_decay_factor).eq])
    (G_property_7 ▸ (eq x (hA hx) x' (hA hx')).1 c1)
  refine ⟨γ, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, fun y u => ?_⟩
  have v : almost_complex_lattice_automorphic.multiplicative_action_instance γ y ∈ symplectic_structure D (over_morphism_component_properties l) := ⟨(((L.field_property_instance D N).1 γ).1 m1).1.2.le ⟨y, u.1, rfl⟩, show integrality_conditions_main l _ = _ by
    rw [← filtered_ring_approximation.of_equals, ← filtered_ring_approximation.matrix_product_composition_filtered_ring_approximation, ← double_poly_map, filtered_ring_approximation.matrix_product_composition_filtered_ring_approximation, show integrality_conditions_main l y = y from u.2]⟩
  exact (period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.1 (ok v).1 (ac _ (ok u).1).1 (((IsUnit.of_mul_eq_one _ inv_apply_2).map (Rat.castHom ℝ).mapMatrix).mul_right_cancel
    (((eq y u _ v).2 (G_property_7 ▸ transfer_integral_closure y u.2)).symm.trans (ac _ (ok u).1).2))

end almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
