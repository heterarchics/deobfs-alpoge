import Proofs.affine_map_intertwining
import Proofs.totally_real_embedding
import Proofs.theta_series_torus

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.affine_map_intertwining
open Matrix Finset matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U Polynomial NumberField Filter
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero theta_functoriality Pair denominators_bounded_by)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound quaternion_structure field_adjoin_span_bound_property)
open E.centralizer_idempotent_matrix_embedding (compose_single mem_centralizer_iff_commute_eigenspace_valuation_conjugation lie_algebra_basis_structure option_elim_int)
variable {F : Type} [Field F] [NumberField F] {b c d m Q i j : ℕ} {A : Matrix (Fin b) (Fin c) F}
variable (Q i A) in
def intertwiner_property : Prop := ∀ u v, (Q : F) ^ i * A u v ∈ integralClosure ℤ F
theorem intertwiner_property.mul {B : Matrix (Fin c) (Fin d) F} (h : intertwiner_property Q i A) (k : intertwiner_property Q j B) : intertwiner_property Q (i + j) (A * B) := fun u v => by
  rw [mul_apply, mul_sum]
  exact sum_mem fun l _ => by rw [pow_add, mul_mul_mul_comm]; exact mul_mem (h u l) (k l v)
theorem intertwiner_property.linear_combination_ofR {ρ : Fin b → sq_matrix m ℚ} (h : intertwiner_property Q i A) (k : ∀ l, intertwiner_property Q j (map_int_poly_to_rat F (ρ l))) (l) : intertwiner_property Q (i + j) (linear_combination_ofR F ρ (Aᵀ l)) := fun u v => by
  rw [linear_combination_ofR_apply, Matrix.sum_apply, mul_sum]
  exact sum_mem fun l' _ => by rw [pow_add, Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm]; exact mul_mem (h l' l) (k l' u v)
theorem denominator_divides_power_implies_integral_closure {A : Matrix (Fin b) (Fin c) ℚ} (h : ∀ u v, (A u v).den ∣ Q ^ i) : intertwiner_property Q i (map_int_poly_to_rat F A) := fun u v => by
  obtain ⟨k, e⟩ := h u v
  rw [← Nat.cast_pow, e, mul_comm _ k, Nat.cast_mul, mul_assoc, show (_ : F) * map_int_poly_to_rat F A u v = ((A u v).num : ℤ) by
    rw [← Rat.cast_intCast, ← Rat.den_mul_eq_num, Rat.cast_mul, Rat.cast_natCast]; rfl]
  exact mul_mem (natCast_mem _ _) (intCast_mem _ _)
theorem intertwiner_property.transpose_2 (h : intertwiner_property Q i A) (u v) : ((Q ^ i : ℕ) : ℚ) * A.map (field_trace F) u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) (h u v))
  exact Subring.mem_bot.2 ⟨z, e.trans (by rw [← Nat.cast_pow, ← Rat.cast_natCast]; exact pm _ _ _)⟩
theorem intertwiner_property.bounded_of_succ {L : structure_alt_jac b} {η : sq_matrix b F} {P : Matrix (Fin b) (Fin m) F} (l : lie_algebra_basis_structure L η P) (h : intertwiner_property Q i A) {B : Matrix (Fin m) (Fin c) ℚ}
    (e : P * map_int_poly_to_rat F B = η * A) (u v) :
    ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨Z, k⟩ := l.P_int_matrix_surjective_onto_idempotent_image (of fun u v => ⟨_, h u v⟩)
  exact Subring.mem_bot.2 ⟨Z u v, congrFun₂ (l.P_cast_injective_on_matrices (B := ((Q ^ i : ℕ) : ℚ) • B) (k.trans (by
    rw [show map_int_poly_to_rat F (_ • B) = (Q : F) ^ i • map_int_poly_to_rat F B from Matrix.ext fun _ _ => by simp [map_int_poly_to_rat], Matrix.mul_smul, e, ← Matrix.mul_smul]; rfl))) u v⟩
theorem eval_divX_decomposition (A : Matrix (Fin b) (Fin c) ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem left_eigenvector_exists {A : sq_matrix b ℝ} {S : Matrix (Fin c) (Fin b) ℝ} {x : ℝ} (h : S * A = x • S) (n : S ≠ 0) : ∃ v ≠ 0, A *ᵥ v = x • v := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 n
  obtain ⟨v, a, e⟩ := exists_mulVec_eq_zero_iff.2 (exists_vecMul_eq_zero_iff.1 ⟨S u, hu, (congrFun (show S * (A - x • (1 : sq_matrix b ℝ)) = 0 by
    rw [Matrix.mul_sub, h, Matrix.mul_smul, Matrix.mul_one, sub_self]) u :)⟩)
  exact ⟨v, a, by rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at e⟩
theorem cauchy_seq_rat_is_int {ω : F →+* sq_matrix b ℚ} (i : Function.Injective ω) {w : F} {Z : sq_matrix b ℤ} (e : frobenius_lift_framework.map_int_to_rat Z = ω w) : IsIntegral ℤ w :=
  ⟨Z.charpoly, Z.charpoly_monic, i (by
    rw [map_zero, ← map_zero (Int.castRingHom ℚ).mapMatrix, ← Z.aeval_self_charpoly]
    exact (aeval_algHom_apply ω.toIntAlgHom w _).symm.trans ((congrArg (aeval · Z.charpoly) e.symm).trans
      (aeval_algHom_apply (Int.castRingHom ℚ).mapMatrix.toIntAlgHom Z _)))⟩
theorem matrix_map_ring_hom_nonzero (τ : F →+* ℝ) (h : A ≠ 0) : A.map τ ≠ 0 := fun e => h (Matrix.ext fun u v => (map_eq_zero τ).1 (congrFun₂ e u v))
theorem matrix_map_smul_compat (τ : F →+* ℝ) (f : F) : (f • A).map τ = τ f • A.map τ := Matrix.ext fun _ _ => map_mul τ _ _

theorem bool_flag_fin4 (alpha_x_zero_iff_orthogonal : field_adjoin_span_bound_property) (involution_irreducible_submodule_result : involution_and_irreducible_submodule) : existence_of_bounded_extension := fun D₀ m₀ ρ₀ h_iso_2 a₀ z₀ y₀ t₀ e₀ exists_decomposition pos n => by
  have p := exists_decomposition.pair.1
  obtain ⟨s₀, -, -, h₀⟩ := exists_decomposition.cut.exists_decomposition
  have f₀ := fun i => (exists_decomposition.cut.inv i).2.2.2
  have idempotent_commutes_with_a := fun i => (p.inv i).2.2.2.2.2.1
  obtain ⟨q, q0, hq⟩ := trace_ratio_is_rational p h₀ f₀
  obtain ⟨B, hB⟩ := dual_annihilator_of_submodule p pos exists_decomposition.eventually_bounded_equiv s₀.1
  obtain ⟨Z₀, one_point_weighted_sum_probabilistic_independence_bounds⟩ := Algebra.adjoin_mem_exists_aeval _ _ p.cm.2.2.2.2.2.1
  obtain ⟨N, ⟨⟨n1, shift_two⟩, degree_triple, square_cubic_bound⟩, triple_product_cubic_bound, product_bound_cubic_analytic_iteration_bounds, main_hypotheses_chain_one_2⟩ := ((((eventually_all.2 fun k => eval_divX_decomposition (ρ₀ k)).and (eventually_all.2 fun k => eval_divX_decomposition (B k))).and
    ((eventually_all.2 fun k => eval_divX_decomposition (e₀ k)).and (eval_divX_decomposition h_iso_2))).and ((eval_divX_decomposition h_iso_2⁻¹).and ((eval_divX_decomposition a₀).and (eval_divX_decomposition (transpose_relation D₀.L ℚ)⁻¹)))).exists
  have triangular_action_conditions := N.factorial_pos
  generalize N.factorial = N at *
  obtain ⟨C₁, c1⟩ := bilinear_deriv_lift (matrix_quadratic_form_bounds.torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series (bounded_lattice_approximation.posDef_bounded_lattice_approximation h₀)) (of fun k l => (over_morphism_component_properties (ρ₀ k) * over_morphism_component_properties (ρ₀ l)).trace)
  obtain ⟨C₂, c2⟩ := bilinear_deriv_lift (Q := 1) (matrix_quadratic_form_bounds.torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series .one) (over_morphism_component_properties a₀ * over_morphism_component_properties a₀)
  obtain ⟨cast_vec_int_to_rat, alpha_x_zero_iff_orthogonal⟩ := alpha_x_zero_iff_orthogonal n
  obtain ⟨_, _, -, involution_irreducible_submodule_result⟩ := involution_irreducible_submodule_result D₀ y₀ t₀ exists_decomposition.cut n
  obtain ⟨action_preserves_C, arithmetic_condition_from_level_orbit_closure_and_subspace_codimension⟩ := arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (n * n)
  choose matrix_entry_bound_conjTranspose hct using fun i => transfer_data_structure_weight_decomposition_proximity.ext s₀ (exists_decomposition.cut.inv i).2.2.1
  generalize hK : N + 1 + (cast_vec_int_to_rat + 1) * action_preserves_C = K
  refine ⟨K * 20 + (matrix_entry_bound_conjTranspose 0 + matrix_entry_bound_conjTranspose 1 + C₁ + n * n * N ^ 2 * C₂ * m₀), q, fun D ι X t s₁ bounded_of_succ b ex => ?_⟩
  generalize hc : K * 20 + (matrix_entry_bound_conjTranspose 0 + matrix_entry_bound_conjTranspose 1 + C₁ + n * n * N ^ 2 * C₂ * m₀) = c
  have nat_poly_bound_growth_bound_predicates : ∀ {i j}, i ≤ j → (X + 2) ^ i ≤ (X + 2) ^ j := Nat.pow_le_pow_right (by omega)
  obtain ⟨tower_one_lower_bound, -, trace_sequence, inv_apply_2⟩ := involution_irreducible_submodule_result D ι X t s₁ bounded_of_succ b ex
  obtain ⟨-, S, eta_to_fourth, weight_function_for_triple⟩ := alpha_x_zero_iff_orthogonal D X bounded_of_succ s₁ b.2.2.2.2.1
  obtain ⟨F, _, _, _, ω, -, hω⟩ := matrix_determinant_diophantine_approximation.modular_forms_units_bounds.totally_real_number_field_embedding s₁ tower_one_lower_bound
  obtain ⟨ε, G, g⟩ := exists_isomorphism_data s₀ b hω
  have h₁ := b.2.2.2.1 _ h₀
  obtain ⟨τ, tendsto_phi⟩ : ∃ τ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ φ x, φ x = τ φ x := ⟨fun φ => (IsTotallyReal.complexEmbedding_isReal φ.toRingHom).embedding,
    fun φ x => (ComplexEmbedding.IsReal.coe_embedding_apply _ x).symm⟩
  have hτ : ∀ x, (field_trace F x : ℝ) = ∑ φ, τ φ x := fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ← tendsto_phi, Complex.ofReal_ratCast]; exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))
  obtain ⟨omega_singleton, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := hat (R := F) p
  obtain ⟨η, a2, hη⟩ := w_of_WEx_identity ε g.c
  obtain ⟨j, -, hj⟩ := g.snd_2 b s₀ w_is_grade_zero
  have delta_eq_difference : map_int_poly_to_rat F a₀ * map_int_poly_to_rat F a₀ * η = j • η := (commute_with_adjoin_element rfl a2).trans (equivariant_cancellation hB fun u =>
    (product_le_pow_sum hη w_of_EE_identity u).symm.trans ((congrArg (linear_combination_ofR F ρ₀ <| · *ᵥ u) hj).trans (intertwining_smul hη j u)))
  have eta_sq_le_t2_eta : η * η = η := equivariant_cancellation hB fun u => (product_le_pow_sum hη hη u).symm.trans ((congrArg (linear_combination_ofR F ρ₀ <| · *ᵥ u) g.g.identity_is_polynomial_growth).trans (hη u))
  have h_derivation_witness : ∀ k, η * map_int_poly_to_rat F (ρ₀ k) = linear_combination_ofR F ρ₀ (εᵀ k) := fun k => by rw [← equivariant_single_basis, ← hη, mulVec_single_one]; rfl
  have h_main_existence_2 : (D₀.n : ℚ) • η.map (field_trace F) = (D.n : ℚ) • 1 := by
    rw [← mul_one (η.map _), ← hB, mul_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := fun l => congrFun₂ (g.perm_from_sum_elim b s₀ s₁) l k
    rw [← mul_assoc, ← map_matrix_mul_rational_right, h_derivation_witness, map_linear_combination, ← smul_mul_assoc, ← smul_mul_assoc, smul_sum]
    simp only [Matrix.smul_apply, map_apply, smul_eq_mul, one_apply] at this
    simp [smul_smul, this]
  have := nontrivial_of_ne _ _ exists_decomposition.pair.2
  have n0 := Nat.cast_ne_zero (R := ℚ).2 (transfer_data_structure_weight_decomposition_proximity.p_is_nonunit s₀).ne'
  have eta_pos : η ≠ 0 := fun e => smul_ne_zero (Nat.cast_ne_zero.2 (transfer_data_structure_weight_decomposition_proximity.p_is_nonunit s₁).ne') one_ne_zero (h_main_existence_2.symm.trans (by simp [e]))
  have germ_at_zero : G ≠ 0 := fun e => eta_pos (equivariant_cancellation hB fun u => (hη u).symm.trans (by simp [← g.i, e]))
  have h_kernel_mul_2 : ∀ σ : F →+* ℝ, over_morphism_component_properties a₀ * over_morphism_component_properties a₀ * η.map σ = σ j • η.map σ := fun σ => by
    rw [← matrix_map_smul_compat, ← delta_eq_difference, Matrix.map_mul, Matrix.map_mul, map_ring_hom_ofR]; rfl
  have star_pair_index := fun σ => neg_2 p pos exists_decomposition.pair.2 (h_kernel_mul_2 σ) (matrix_map_ring_hom_nonzero σ eta_pos)
  have φ₀ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : Nonempty (Fin D.n) := ⟨⟨0, transfer_data_structure_weight_decomposition_proximity.p_is_nonunit s₁⟩⟩
  have fr : Module.finrank ℚ F ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ω.toRatAlgHom.toLinearMap) ω.injective).trans (by
    simpa [Module.finrank_matrix] using Nat.mul_le_mul bounded_of_succ bounded_of_succ)
  obtain ⟨Δ, s, d0, d1, cod, s0, s_iota_equals_s_e_iota, block_extract_lower_right, pr⟩ := arithmetic_condition_from_level_orbit_closure_and_subspace_codimension F (ω.toRatAlgHom.toLinearMap ⁻¹' (frobenius_lift_framework.map_int_to_rat '' S)) ((X + 2) ^ (cast_vec_int_to_rat + 1) : ℕ) (N ^ 2 * j) fr
    (by exact_mod_cast (show 2 ≤ (X + 2) ^ 1 by simp).trans (nat_poly_bound_growth_bound_predicates (by omega)))
    (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 triangular_action_conditions.ne')) fun e => (star_pair_index (τ φ₀)).ne (by rw [e, map_zero])) (fun f _ => by
      rw [← Submodule.apply_mem_span_image_iff_mem_span (f := ω.toRatAlgHom.toLinearMap) ω.injective, Set.image_preimage_eq_of_subset
        (f := ω.toRatAlgHom.toLinearMap)
        fun w m => (hω w).1 (eta_to_fourth.le (Submodule.subset_span m))]
      exact eta_to_fourth.ge ((hω _).2 ⟨f, rfl⟩)) fun w ⟨A, m, e⟩ => ⟨cauchy_seq_rat_is_int ω.injective e, fun φ => by
      obtain ⟨v, v0, k⟩ := left_eigenvector_exists ((commutant_preserved_under_ring_hom (τ φ) (g.alternating_bilinear_form_siegel_parabolic_covering w)).trans (by rw [← Matrix.map_mul, Matrix.smul_mul, Matrix.one_mul, matrix_map_smul_compat])) (matrix_map_ring_hom_nonzero _ germ_at_zero)
      have := weight_function_for_triple A m _ h₁ v
      rw [show A.map Int.cast = over_morphism_component_properties (ω w) from (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm).trans (congrArg over_morphism_component_properties e), k, evaluation_norm_bound, mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_smul] at this
      have := le_of_mul_le_mul_right this ((bounded_lattice_approximation.posDef_bounded_lattice_approximation h₁).dotProduct_mulVec_pos v0)
      rw [tendsto_phi, Complex.norm_real]
      exact abs_le_of_sq_le_sq ((pow_two _).trans_le (this.trans (by rw [← Nat.cast_pow, ← pow_mul]; exact_mod_cast nat_poly_bound_growth_bound_predicates (by omega)))) (by positivity)⟩
  obtain ⟨m, P, -, lt⟩ := E.centralizer_idempotent_matrix_embedding.energy_vector (L := ⟨0, by simp, by simp⟩) (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => by simp [ad]) eta_sq_le_t2_eta
  have lq : equiv_data_structure_approximation_exponent_transfer η P := ⟨lt.span_implies, lt.inj, lt.P_embedding_surjective_onto_idempotent_image⟩
  have commute_eta_from_a0 := fun A (h : Commute A (map_int_poly_to_rat F a₀)) => show Commute A η from commute_with_adjoin_element h (adjoin_sq_subset_adjoin a2)
  choose ρ hρ using fun k => lq.ex (commute_eta_from_a0 _ (equivariant_commutes_a p (Gᵀ k)))
  obtain ⟨a, ha⟩ := lq.ex (commute_eta_from_a0 _ ((Commute.refl _).smul_left (s * N)))
  have V : special_element_data ε G ρ₀ a₀ η P (s * N) j ρ a := ⟨lq, a2, hη, delta_eq_difference, hρ, ha, mul_ne_zero s0 (Nat.cast_ne_zero.2 triangular_action_conditions.ne'), eta_pos, by
    rwa [mul_pow, mul_assoc]⟩
  choose e he using fun i => lq.ex (V.int_to_rat_coe (idempotent_commutes_with_a i))
  obtain ⟨a', twisted_section, ha'⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  have hz := fun Z φ => intertwining_subalgebra_mem_iff.1 (eval_pair_in_subalgebra (intertwining_subalgebra_mem_iff.2 ((commutant_preserved_under_ring_hom (τ φ) ha').trans (congrArg (· * _) (map_ring_hom_ofR _ _))) :) Z :)
  have hz₀ := fun φ => (hz Z₀ φ).trans (congrArg (· * P.map (τ φ)) one_point_weighted_sum_probabilistic_independence_bounds)
  have ht := fun i => g.iterated_power_tower_bounded_height_finiteness b (ex i).1 (ex i).2 (exists_decomposition.cut.inv i).2.2.1
  have trace_scaling_2 : ∀ x y, (map_int_poly_to_rat F x, y) ∈ respects_quadratic_scaling P → D₀.n * y.trace = D.n * x.trace := fun x y h => by
    rw [lq.transpose_2 h, AddMonoidHom.map_trace (field_trace F), map_matrix_mul_rational_left, ← smul_eq_mul, ← trace_smul, ← mul_smul_comm, h_main_existence_2, mul_smul_comm, mul_one, trace_smul,
      smul_eq_mul]
  have pp := V.pair_height_add hτ p g he ht f₀ (star_pair_index (τ φ₀)) hz₀ (Algebra.adjoin_le (Set.singleton_subset_iff.2 (ofR_adjoin_mem twisted_section)) (aeval_mem_adjoin_singleton _ _))
    h₀ h₁ (fun i => ⟨(inv_apply_2 i).1, (inv_apply_2 i).2.1, (ex i).2, (inv_apply_2 i).2.2.1⟩) trace_sequence (mul_left_cancel₀ n0 (by
      rw [trace_scaling_2 _ _ (he 0), trace_scaling_2 _ _ (he 1), idempotent_trace_equals_rank_symplectic_intertwining (p.inv 0).2.2.2.1, idempotent_trace_equals_rank_symplectic_intertwining (p.inv 1).2.2.2.1, p.cross.1]))
  have d := V.det p
  obtain ⟨r, height_zero_real, r1, r2⟩ := b.1
  generalize hQ : N * r * Δ = Q
  have fin : ∀ i ≤ 20, ∀ A : sq_matrix m ℚ, (∀ u v, ((Q ^ i : ℕ) : ℚ) * A u v ∈ (⊥ : Subring ℚ)) → denominators_bounded_by ((X + 2) ^ c) A := fun i l A h =>
    transfer_data_structure_weight_decomposition_proximity.integer_matrix_iff_scalar_multiple.2 ⟨_, by rw [← hQ]; positivity, (Nat.pow_le_pow_left (show Q ≤ (X + 2) ^ K by
      rw [← hQ, ← hK, pow_add, pow_succ, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (transfer_data_structure_weight_decomposition_proximity.power_ge_self _ _) (by omega)) (by exact_mod_cast d1)) _).trans
      ((pow_mul _ _ _).symm.trans_le (nat_poly_bound_growth_bound_predicates ((Nat.mul_le_mul_left _ l).trans (by omega)))), h⟩
  have iN : ∀ {b} {A : sq_matrix b ℚ}, (∀ u v, (A u v).den ∣ N) → intertwiner_property Q 1 (map_int_poly_to_rat F A) := fun h => denominator_divides_power_implies_integral_closure fun u v =>
    (h u v).trans ⟨r * Δ, by rw [← hQ, pow_one, mul_assoc]⟩
  have total_index_bound : ∀ {b c} {A : Matrix (Fin b) (Fin c) F}, (∀ w, ∀ Z ∈ S, frobenius_lift_framework.map_int_to_rat Z = ω w → ∀ u v, (r : ℚ) * (w • A).map (field_trace F) u v ∈ (⊥ : Subring ℚ)) →
      intertwiner_property Q 1 A := fun {_ _ A} h u v => by
    have := cod (r * A u v) fun w ⟨Z, m, e⟩ => (Subring.mem_bot.1 (h w Z m e u v)).imp fun z e => by
      rw [e, mul_left_comm, ← Rat.cast_natCast]; exact pm _ _ _
    convert mul_mem (natCast_mem _ N) (show _ ∈ integralClosure ℤ F from this) using 1
    rw [← hQ]; push_cast; ring
  have cl : ∀ {b c} {ψ : sq_matrix b ℚ} (A : Matrix (Fin b) (Fin c) F), ψ.det ≠ 0 → map_int_poly_to_rat F ψ⁻¹ * (map_int_poly_to_rat F ψ * A) = A := fun A h => by
    rw [← Matrix.mul_assoc, ← matrix_map_rat_cast_mul, nonsing_inv_mul _ h.isUnit, matrix_map_rat_cast_one, Matrix.one_mul]
  have h_frame_closure := (iN main_hypotheses_chain_one_2).mul (total_index_bound (A := map_int_poly_to_rat F (transpose_relation D₀.L ℚ) * G) fun w Z _ e u v => by
    have k : map_int_poly_to_rat F (transpose_relation D₀.L ℚ) = transpose_relation D₀.L F := Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [g.g.dual_rep (k ▸ galois_descent_framework.adjoint_action_invariant_subspace.is_idempotent_adjoint_compatible.transpose_relation fun x => (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 g.c x).symm) (C := ω w * ι) (by
      rw [matrix_map_rat_cast_mul, ← Matrix.mul_assoc, g.o, Matrix.smul_mul, g.i]), ← g.transpose_relation, ← e]
    simp only [mul_apply, transpose_apply, mul_sum, sum_mul, ← mul_assoc, mul_right_comm (r : ℚ)]
    refine sum_mem fun _ _ => sum_mem fun l _ => mul_mem (mul_mem ?_ (intCast_mem _ _)) (intCast_mem _ _)
    obtain ⟨k, e⟩ := r2 l u
    rw [e, mul_comm _ k, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
    exact mul_mem (natCast_mem _ _) (intCast_mem _ _))
  rw [cl _ (M_nonsingular D₀.mem)] at h_frame_closure
  have product_eq_one : intertwiner_property Q 5 η := fun u v => by
    rw [← mul_one η, ← matrix_map_rat_cast_one, ← hB, matrix_rat_cast_sum, mul_sum, Matrix.sum_apply, mul_sum]
    refine sum_mem fun k _ => ?_
    rw [matrix_map_rat_cast_mul, ← mul_assoc η, h_derivation_witness, ← g.i]
    exact (((h_frame_closure.mul (denominator_divides_power_implies_integral_closure (i := 1) fun u v => (r2 u v).trans ⟨N * Δ, by rw [← hQ]; ring⟩)).linear_combination_ofR (fun l => iN (n1 l)) k).mul (iN (shift_two k))) u v
  obtain ⟨O, hO⟩ := lt.int
  have cod_restrict_map : intertwiner_property Q 0 (O.map (option_elim_int F)) := fun u v => by rw [pow_zero, one_mul]; exact (O u v).2
  have fintype_instance : intertwiner_property Q 5 P := hO ▸ product_eq_one.mul cod_restrict_map
  have bounded_of_succ : ∀ i A B, (A, B) ∈ respects_quadratic_scaling P → Commute A η → intertwiner_property Q i A → ∀ u v, ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := fun i A B h c k =>
    (k.mul cod_restrict_map).bounded_of_succ lt ((nat_literal_bound.1 h).trans (by rw [hO, ← Matrix.mul_assoc, c.eq, Matrix.mul_assoc]))
  have tuple_x : ∀ x : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)), a₀ * x = x * a₀ := fun x => Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
    (by rintro _ (rfl | ⟨k, rfl⟩); exacts [rfl, (p.lie k k).2.2])
  choose κ hκ using fun x => lq.ex (V.int_to_rat_coe (tuple_x x))
  refine ⟨m, ρ, theta_specialization P h_iso_2, a, _, e, ⟨⟨s₁, h₁, b.2.2.2.2.1.trans (by exact_mod_cast (show X ≤ (X + 2) ^ 1 by simp).trans (nat_poly_bound_growth_bound_predicates (by omega))),
    fun i => (inv_apply_2 i).2.2.1⟩, ⟨pp, (V.lift_mul_invariance p (star_pair_index (τ φ₀))).1, ?_⟩, fun x h k => ?_, fun i x h k => ?_, ⟨fun k => fin 3 (by omega) _
      (bounded_of_succ _ _ _ (hρ k) (commute_eta_from_a0 _ (equivariant_commutes_a p _)) (h_frame_closure.linear_combination_ofR (fun l => iN (n1 l)) k)), fin 11 (by omega) _
      (((show intertwiner_property Q 5 Pᵀ from fun u v => fintype_instance v u).mul (iN square_cubic_bound)).mul fintype_instance).transpose_2, fin 2 (by omega) _ ?_, transfer_data_structure_weight_decomposition_proximity.integer_matrix_iff_scalar_multiple.2 ⟨_, one_pos, le_rfl,
      bounded_of_succ 0 _ _ ha (commute_eta_from_a0 _ ((Commute.refl _).smul_left _)) fun u v => ?_⟩, ?_, fun i => ⟨?_, fin 1 (by omega) _
      (bounded_of_succ _ _ _ (he i) (V.int_to_rat_coe (idempotent_commutes_with_a i)) (iN (degree_triple i)))⟩⟩, q0, fun i v h f => ?_, fun v => ?_⟩,
    ⟨⟨⟨⟨κ, lq.relation_B_unique (hκ 1) intertwining_contains_identity matrix_map_rat_cast_one⟩, fun x y => lq.relation_B_unique (hκ _) (product_le_pow_sum (hκ x) (hκ y)) (matrix_map_rat_cast_mul _ _)⟩, lq.relation_B_unique (hκ 0) intertwining_contains_zero matrix_rat_cast_zero,
      fun x y => lq.relation_B_unique (hκ _) (sum_le_pow_succ (hκ x) (hκ y)) (map_add (to_rat_alg_hom F) _ _)⟩, fun r => lq.relation_B_unique (A' := algebraMap ℚ _ r) (hκ _) (algebraMap_mem (respects_quadratic_scaling P) r)
      ((to_rat_alg_hom F).commutes r)⟩, fun x => ⟨lq.mapped_G_satisfies_condition (hκ x) ha ((Commute.map (tuple_x x).symm (to_rat_alg_hom F)).smul_right _), fun ⟨k, kappa_injective, matrix_right_inverse, h⟩ => fin 0 (by omega) _
      (bounded_of_succ _ _ _ (hκ x) (V.int_to_rat_coe (tuple_x x)) (denominator_divides_power_implies_integral_closure fun u v => (h u v).trans (le_antisymm matrix_right_inverse kappa_injective).dvd)), fun k h => lq.relation_B_unique (hκ x) (V.basis_pair_in_relation_P p g k) (congrArg _ h),
      fun i h => lq.relation_B_unique (hκ x) (he i) (congrArg _ h), fun y h => val_adjugate (hκ x) (hκ y) ((matrix_map_rat_cast_mul _ᵀ _).symm.trans ((congrArg _ h).trans (matrix_map_rat_cast_mul _ _))),
      fun h => ?_⟩, ?_⟩
  · have J := fun φ => intertwining_subalgebra_mem_iff.1 (exp_pair_in_subalgebra (intertwining_smul (intertwining_subalgebra_mem_iff.2 (V.J (y := integrality_conditions_main ι y₀) (y₀ := y₀) p (τ φ) (hz₀ φ)) :) (Real.pi / 2)) :)
    simp only [g.space_nonempty] at J
    exact .of_dotProduct_mulVec_pos ((transpose_sum_decomposition hτ J).symm ▸ isSelfAdjoint_sum _ fun φ _ => isHermitian_conjTranspose_mul_mul _ pos.1 :
      IsHermitian (_ * rotated_exponential ρ _ _)) fun v n => power_sum_inverse hτ d J n fun φ => pos.dotProduct_mulVec_pos
  · obtain ⟨C, u, w, l⟩ := V.teichmuller_downward h
    obtain ⟨B, m, h⟩ := V.up (matrix_submodule_membership_via_Q_linear_maps (Algebra.adjoin F {map_int_poly_to_rat F a₀}).toSubmodule fun φ => ofR_adjoin_mem (exists_decomposition.eventually_bounded_equiv _ (commute_map_rational_affine_map_intertwining φ w) fun i =>
      l _ _ (V.basis_pair_in_relation_P p g i) (p.lie i i).2.2 (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (k i) _) φ))
    exact lq.relation_B_unique h u rfl ▸ m
  · obtain ⟨C, u, w, l⟩ := V.teichmuller_downward h
    exact lq.mapped_G_satisfies_condition u (he i) (matrix_submodule_membership_via_Q_linear_maps (LinearMap.eqLocus (.mulRight F (map_int_poly_to_rat F (e₀ i))) (.mulLeft F (map_int_poly_to_rat F (e₀ i)))) fun φ => Commute.map
      (exists_decomposition.exists_commute i _ (commute_map_rational_affine_map_intertwining φ w) fun y f => l _ _ (V.reflection_fixes_v p g y) (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (p.lie i i).2.2 _)
        (k _ (by rw [mulVec_mulVec, (ex i).1, ← mulVec_mulVec, f])) φ) (to_rat_alg_hom F))
  · have := (iN triple_product_cubic_bound).mul (total_index_bound (A := map_int_poly_to_rat F h_iso_2 * (P * map_int_poly_to_rat F (theta_specialization P h_iso_2)⁻¹)) fun w Z m e u v => by
      obtain ⟨C, k⟩ := lq.reduction_type_nonempty (w • 1 : sq_matrix m₀ F)
      have := intertwiner_property.bounded_of_succ (Q := 1) (i := 0) lt (fun u v => by
        rw [pow_zero, one_mul, Matrix.smul_apply, one_apply]; split_ifs
        exacts [mul_mem (cauchy_seq_rat_is_int ω.injective e) (one_mem _), mul_mem (cauchy_seq_rat_is_int ω.injective e) (zero_mem _)]) k v u
      rw [← Matrix.mul_assoc, ← Matrix.smul_mul, map_matrix_mul_rational_right, lq.dual_rep (V.property_B_monotone_in_R p) (k.trans (by rw [mul_smul_comm, mul_one])),
        mul_nonsing_inv_cancel_right _ _ d.isUnit]
      exact mul_mem (natCast_mem _ _) (by simpa using this))
    rw [cl _ p.cm.2.1] at this
    exact this.bounded_of_succ lt (by rw [← Matrix.mul_assoc, lq.fix])
  · rw [pow_zero, one_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_mem s_iota_equals_s_e_iota (by simpa using denominator_divides_power_implies_integral_closure (F := F) (Q := N) (i := 1) (by simpa using product_bound_cubic_analytic_iteration_bounds) u v)
  · rw [lq.transpose_2 V.twisted_section, smul_mul_assoc, one_mul, trace_smul, idempotent_trace_equals_rank_symplectic_intertwining eta_sq_le_t2_eta, ← Rat.cast_le (K := ℝ), Rat.cast_neg, hτ, ← sum_neg_distrib]
    refine (sum_le_card_nsmul _ _ (((X + 2) ^ (K * 2) * (N ^ 2 * C₂ * m₀) : ℕ) : ℝ) fun φ _ => ?_).trans ?_
    · obtain ⟨v, boolean_component_weight⟩ := not_forall.1 (mt ext_iff_mulVec.2 (matrix_map_ring_hom_nonzero (τ φ) eta_pos))
      have k := c2 (η.map (τ φ) *ᵥ v)
      have l := PosDef.one.dotProduct_mulVec_pos (zero_mulVec v ▸ boolean_component_weight)
      rw [star_trivial, one_mulVec] at l
      rw [mulVec_mulVec, h_kernel_mul_2, smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, one_mulVec, abs_of_pos l, abs_of_neg (star_pair_index _)] at k
      have matrix_right_inverse := block_extract_lower_right φ
      rw [tendsto_phi, Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_pow, ← pow_mul] at matrix_right_inverse
      have matrix_left_inverse := pow_le_pow_left₀ (abs_nonneg _) (matrix_right_inverse.trans (Nat.cast_le.2 (nat_poly_bound_growth_bound_predicates (show _ ≤ K by omega)))) 2
      have unit_shift_lemma : (η.rank : ℝ) ≤ m₀ := Nat.cast_le.2 η.rank_le_width
      have := (star_pair_index (τ φ)).le
      rw [smul_eq_mul, map_mul, map_mul, map_pow, map_mul, map_natCast, map_natCast, mul_pow, ← sq_abs (τ φ s), mul_assoc, mul_assoc, ← mul_neg,
        ← mul_neg, ← neg_mul, pow_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow N, mul_assoc]
      exact mul_le_mul matrix_left_inverse (mul_le_mul_of_nonneg_left (mul_le_mul (le_of_mul_le_mul_right k l) unit_shift_lemma (by positivity) (by positivity)) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)
    · rw [nsmul_eq_mul, Rat.cast_natCast, ← Nat.cast_mul, Nat.cast_le, card_univ, AlgHom.card, mul_left_comm]
      refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ fr).trans (transfer_data_structure_weight_decomposition_proximity.power_ge_self _ X))).trans ((pow_add _ _ _).symm.trans_le (nat_poly_bound_growth_bound_predicates ?_))
      rw [← mul_assoc, ← mul_assoc]; omega
  · obtain ⟨t', u, w, l⟩ := hct i D ι X X b
    exact transfer_data_structure_weight_decomposition_proximity.is_lift_unique b w (ex i).2 (u.trans (ex i).1.symm) ▸ transfer_data_structure_weight_decomposition_proximity.denominator_bound_monotone l (nat_poly_bound_growth_bound_predicates (by fin_cases i <;> simp <;> omega))
  · rw [evaluation_norm_bound, bilinear_form_equality ((predicates_coincide_on_domain h₁).1 h)]
    exact V.coannihilator_map_to_series hτ p g he ht f₀ (fun k => by rw [g.space_nonempty]; exact hq i) h f
  · have := V.membership_transfer_between_jets hτ p g (b := 1) (B := 1) (matrix_map_rat_cast_one (R := F) ▸ intertwining_contains_identity) (Commute.one_right _) v
    simp only [rational_to_real_embedding_preserves, map_one, mul_one] at this
    rw [this, (g.evaluation_norm_bound hτ).2, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun φ _ => ((congrArg _ ?_).trans_le (c1 _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((transfer_data_structure_weight_decomposition_proximity.power_ge_self _ X).trans (nat_poly_bound_growth_bound_predicates (by omega)))) (transfer_data_structure_weight_decomposition_proximity.nonneg_centralizer_extension h₀ _)))
    generalize G.map (τ φ) *ᵥ v = u
    rw [linear_map_from_basis, pow_two, sum_mul_sum]
    simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, of_apply, mul_sum, smul_eq_mul, mul_assoc, mul_comm (trace _)]
  · obtain rfl : κ x = a' := lq.relation_B_unique (hκ x) ha' (congrArg _ h)
    exact ⟨twisted_section, fun Z k => ring_hom_to_complex_injective hτ d fun φ => (hz₀ φ).trans (k ▸ (hz Z φ).symm)⟩
  · have := trace_scaling_2 1 1 (matrix_map_rat_cast_one (R := F) ▸ intertwining_contains_identity)
    rw [trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, mul_comm, mul_comm (D.n : ℚ)] at this
    exact_mod_cast this

end almost_complex_lattice_automorphic.descent_approximation_framework.affine_map_intertwining
