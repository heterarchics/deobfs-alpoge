import Proofs.morphism_intertwining_properties
import Proofs.symplectic_embedding_props
import Proofs.symplectic_mobius_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
open Matrix matrix_quadratic_form_bounds matroid_structure_entropy_decomposition_determinant_4
open W (integrality_conditions_main over_morphism_component_properties height_growth_structure symplectic_structure Pair denominators_bounded_by)
open matrix_determinant_diophantine_approximation (transformed_trace_formula data_structure_height_bounds_and_theta_series_approximation evaluation_norm_bound admissible_automorphism transfer_structure_embedding_tower_proportionality threshold_count delta_approximation_relation good_element_structure_valuation_integral_closure_convergence map_int_to_rat)
variable {m g g' X Y B₁ : ℕ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {ψ e e₂ A A' : sq_matrix m R} {B B' : matrix_over g' R} {S T : Matrix (fin_g_coproduct g) (Fin m ⊕ fin_g_coproduct g') R}
  {S' T' : Matrix (Fin m ⊕ fin_g_coproduct g') (fin_g_coproduct g) R}
variable (S S') in
def coefficient_true_branch : sq_matrix m R × matrix_over g' R →ₗ[R] matrix_over g R where
  toFun x := S * fromBlocks x.1 0 0 x.2 * S'
  map_add' x y := by rw [← Matrix.add_mul, ← Matrix.mul_add, fromBlocks_add]; simp
  map_smul' c x := by rw [← Matrix.smul_mul, ← Matrix.mul_smul, fromBlocks_smul]; simp
theorem eval_monomial_eq_theta : coefficient_true_branch S S' (A, B) = S * fromBlocks A 0 0 B * S' := rfl
theorem block_diagonal_linear_map_commutes_with_map (f : R →+* R') : (coefficient_true_branch S S' (A, B)).map f = coefficient_true_branch (S.map f) (S'.map f) (A.map f, B.map f) := by
  simp [eval_monomial_eq_theta, Matrix.map_mul, fromBlocks_map]
variable (ψ e S S') in
abbrev is_eisenstein_conjugate : Prop := symplectic_change_of_basis (fromBlocks ψ 0 0 (-J (Fin g') R)) (fromBlocks e 0 0 1) S S'
variable (F : is_eisenstein_conjugate ψ e S S') (F' : is_eisenstein_conjugate ψ e₂ T T')
include F
theorem is_eisenstein_conjugate.map (f : R →+* R') : is_eisenstein_conjugate (ψ.map f) (e.map f) (S.map f) (S'.map f) := by
  simpa [fromBlocks_map, Matrix.map_neg _ (map_neg f)] using symplectic_change_of_basis.map F f
theorem block_diagonal_linear_map_multiplication : coefficient_true_branch T S' (A, B) * coefficient_true_branch S T' (A', B') = coefficient_true_branch T T' (A * e * A', B * B') := by
  simp [eval_monomial_eq_theta, F.mul, fromBlocks_multiply]
theorem block_diagonal_linear_map_trace : (coefficient_true_branch S S' (A, B)).trace = (A * e).trace + B.trace := by simp [eval_monomial_eq_theta, F.transpose_2, fromBlocks_multiply, trace_from_blocks_symplectic_intertwining]
theorem block_diagonal_preserves_property_symplectic_intertwining (a : adjoint_pair_integral_symplectic_embedding ψ A (-A)) (b : anti_commutes_with_J B) : anti_commutes_with_J (coefficient_true_branch S S' (A, B)) :=
  isometry_neg_iff.1 ((F.val_adjugate F (a.reindex_family_via_equiv_structure_transfer_via_reindexing (isometry_neg_iff.2 b))).trans (congrArg _ (map_neg (coefficient_true_branch S S') (A, B))))
theorem block_diagonal_injectivity_condition : coefficient_true_branch S S' (A, B) = coefficient_true_branch S S' (A', B) ↔ e * A * e = e * A' * e := (F.ext F).trans (by simp [fromBlocks_multiply])
end
theorem block_diag_posdef_symplectic_intertwining {κ ι : Type} [Fintype κ] [Fintype ι] {P : Matrix κ κ ℝ} {Q : Matrix ι ι ℝ} (a : P.PosDef) (b : Q.PosDef) :
    (fromBlocks P 0 0 Q).PosDef := .of_dotProduct_mulVec_pos (a.1.fromBlocks conjTranspose_zero b.1) fun x n => by
  rw [← Sum.elim_comp_inl_inr x] at n ⊢
  simp only [fromBlocks_mulVec, star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  by_cases c : x ∘ Sum.inl = 0
  · exact add_pos_of_nonneg_of_pos (a.posSemidef.dotProduct_mulVec_nonneg _) (b.dotProduct_mulVec_pos fun d => n (by rw [c, show x ∘ Sum.inr = 0 from d]; simp))
  · exact add_pos_of_pos_of_nonneg (a.dotProduct_mulVec_pos c) (b.posSemidef.dotProduct_mulVec_nonneg _)
variable {D : data_bundle_almost_complex_lattice_automorphic} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a e' e₂ : sq_matrix m ℚ} {z : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
  {x x' y : vec_2 D.n ℝ} {q : ℚ} {i i' : Fin 2} {l l' : sq_matrix D.n ℚ} {S T : Matrix (fin_g_coproduct g) (Fin m ⊕ fin_g_coproduct g') ℚ}
  {S' T' : Matrix (Fin m ⊕ fin_g_coproduct g') (fin_g_coproduct g) ℚ} {σ σ' : triplet_structure g'}
variable (ρ z S S' σ) in
def low_range_reflection (x : vec_2 D.n ℝ) : triplet_structure g := Classical.epsilon fun τ => τ ∈ symm_implies g ∧ cast_to_complex τ = coefficient_true_branch (construct_H_from_e S) (construct_H_from_e S') (shifted_vector_descent_approximation_framework ρ z x, cast_to_complex σ)
theorem exists_bounded_scaling_annihilates (d : data_structure_height_bounds_and_theta_series_approximation Y S) (d' : data_structure_height_bounds_and_theta_series_approximation Y S') : ∃ N : ℕ, 0 < N ∧ N ≤ Y * Y ∧ (∀ M : Matrix (Fin m ⊕ fin_g_coproduct g') (Fin m ⊕ fin_g_coproduct g') ℚ, Z M → Z ((N : ℚ) • (S * M * S'))) ∧
    ∀ M : matrix_over g ℚ, Z M → Z ((N : ℚ) • (S' * M * S)) := by
  obtain ⟨k, a, b, h⟩ := integral_iff_exists_denom.1 d
  obtain ⟨k', a', b', h'⟩ := integral_iff_exists_denom.1 d'
  refine ⟨k * k', Nat.mul_pos a a', Nat.mul_le_mul b b', fun M u => ?_, fun M u => ?_⟩
  · simpa [smul_smul, mul_comm] using (h.mul u).mul h'
  · simpa [smul_smul] using (h'.mul u).mul h
variable (R : lie_algebra_data ρ ψ a z y t e X q) (V : OpSubgroupStructure ρ ψ a e' z e y q i l) (F : is_eisenstein_conjugate ψ e' S S') (hσ : σ ∈ symm_implies g')
include R V F hσ
theorem chosen_element_properties (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) : low_range_reflection ρ z S S' σ x ∈ symm_implies g ∧ cast_to_complex (low_range_reflection ρ z S S' σ x) = coefficient_true_branch (construct_H_from_e S) (construct_H_from_e S') (shifted_vector_descent_approximation_framework ρ z x, cast_to_complex σ) := by
  have G : is_eisenstein_conjugate (over_morphism_component_properties ψ) (over_morphism_component_properties e') (construct_H_from_e S) (construct_H_from_e S') := F.map (Rat.castHom ℝ)
  obtain ⟨-, a1, a2, a3, -⟩ := V.mv x hx
  obtain ⟨bound_iterated, -, k_leq_R_bound, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g').1 σ hσ
  refine Classical.epsilon_spec (automorphic_forms_lie_algebra.commutator_triple_identities.exponential_of_single_element ?_ ?_)
  · rw [block_diagonal_linear_map_multiplication G, mul_assoc, a2.eq, ← mul_assoc, ← sq, a1, bound_iterated]
    exact (map_neg (coefficient_true_branch _ _) (over_morphism_component_properties e', 1)).trans (by rw [eval_monomial_eq_theta, G.b_matrix_equality_from_gamma, G.i])
  have := (block_diag_posdef_symplectic_intertwining (embed_to_r_vector R hx.1) k_leq_R_bound).conjTranspose_mul_mul_same (B := construct_H_from_e S') fun u v c => by
    simpa [G.i] using congrArg (construct_H_from_e S *ᵥ ·) c
  rwa [eval_monomial_eq_theta, ← G.q, show fromBlocks (over_morphism_component_properties ψ) 0 0 (-J (Fin g') ℝ) * fromBlocks (shifted_vector_descent_approximation_framework ρ z x) 0 0 (cast_to_complex σ) * fromBlocks (over_morphism_component_properties e') 0 0 1 =
    fromBlocks (over_morphism_component_properties ψ * rotated_exponential ρ z x) 0 0 (neg_j_times_tau σ) * fromBlocks (over_morphism_component_properties e') 0 0 1 by simp [fromBlocks_multiply, a3, neg_j_times_tau], Matrix.mul_assoc,
    Matrix.mul_assoc, G.r, ← Matrix.mul_assoc]
theorem matrix_map_subtype (o : D.matroid_isomorphism D l ∧ l * l = 1 ∧ denominators_bounded_by Y l) (d : data_structure_height_bounds_and_theta_series_approximation Y S) (d' : data_structure_height_bounds_and_theta_series_approximation Y S') (h_le_self_pow_4 : X ≤ Y) {Z₁ : Set (matrix_over g' ℤ)}
    (s : cast_to_complex σ ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' Z₁)) (s' : ∀ A ∈ Z₁, transformed_trace_formula A ≤ Y ∧ anti_commutes_with_J A ∧ ∀ A' ∈ Z₁, A * A' = A' * A)
    (hB : (Y + 2) ^ (2 * (m * (1 + m) + m) + 6) ≤ B₁) : transfer_structure_embedding_tower_proportionality D l (fun k => coefficient_true_branch S S' (ρ k, 0)) (low_range_reflection ρ z S S' σ) B₁ q := by
  have p := R.pair.1
  have G : is_eisenstein_conjugate (over_morphism_component_properties ψ) (over_morphism_component_properties e') (construct_H_from_e S) (construct_H_from_e S') := F.map (Rat.castHom ℝ)
  have r : ∀ v, threshold_count D (fun k => coefficient_true_branch S S' (ρ k, 0)) v = coefficient_true_branch (construct_H_from_e S) (construct_H_from_e S') (linear_map_from_basis ρ v, 0) := fun v => by
    rw [linear_map_from_basis, ← LinearMap.inl_apply (R := ℝ), map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, map_smul]; exact congrArg _ ((block_diagonal_linear_map_commutes_with_map (Rat.castHom ℝ)).trans (by rw [Matrix.map_zero _ (map_zero _)]; rfl))
  have exp_decay_factor : over_morphism_component_properties e' * over_morphism_component_properties e' = over_morphism_component_properties e' := (cast_preserves_multiplication _ _).symm.trans (congrArg over_morphism_component_properties V.id.1)
  have r2 : ∀ v, integrality_conditions_main l v = v → (threshold_count D (fun k => coefficient_true_branch S S' (ρ k, 0)) v ^ 2).trace = (linear_map_from_basis ρ v ^ 2 * over_morphism_component_properties e').trace := fun v f => by
    rw [r, sq, block_diagonal_linear_map_multiplication G, block_diagonal_linear_map_trace G, mul_zero, trace_zero, add_zero, mul_assoc, mul_assoc, (V.mapped_G_satisfies_condition v f).eq, ← mul_assoc (over_morphism_component_properties e'), exp_decay_factor,
      ← (V.mapped_G_satisfies_condition v f).eq, sq, mul_assoc]
  generalize hk : 2 * (m * (1 + m) + m) = k at hB
  have bound_iterated : Y * Y * Y ≤ (Y + 2) ^ (k + 6) ∧ Y ≤ (Y + 2) ^ (k + 6) ∧ (Y * Y) ^ 2 * ((Y + 2) ^ k + Y) ≤ (Y + 2) ^ (k + 6) := by
    have u : 0 < (Y + 2) ^ k := by positivity
    have w : (Y * Y) ^ 2 ≤ (Y + 2) ^ 4 := by rw [← sq, ← pow_mul]; exact Nat.pow_le_pow_left (by omega) _
    refine ⟨le_trans (by nlinarith) (Nat.pow_le_pow_right (i := 3) (by omega) (by omega)),
      le_trans (by omega) (Nat.le_self_pow (by omega) _), (Nat.mul_le_mul w (show _ ≤ (Y + 2) ^ k * (Y + 2) ^ 2 by nlinarith)).trans_eq (by ring)⟩
  replace bound_iterated := And.intro (bound_iterated.1.trans hB) (And.intro (bound_iterated.2.1.trans hB) (bound_iterated.2.2.trans hB))
  obtain ⟨N, n0, n1, shift_two, -⟩ := exists_bounded_scaling_annihilates d d'
  have complex_norm_bound : ∀ j, Z (a ^ j) := fun j => by
    obtain ⟨c, u, v, w⟩ := integral_iff_exists_denom.1 R.den.2.2.2.1
    rw [le_antisymm v u, Nat.cast_one, one_smul] at w
    induction j with
    | zero => exact integer_matrix_one
    | succ j ih => exact pow_succ a j ▸ ih.mul w
  let U : Set (matrix_over g ℤ) := {A | ∃ b ∈ Algebra.adjoin ℚ {a}, ∃ c ∈ insert 0 Z₁, adjoint_pair_integral_symplectic_embedding ψ b (-b) ∧ (-b * b * e').trace ≤ (X + 2) ^ k ∧
    cast_vec_int_to_rat A = (N : ℚ) • coefficient_true_branch S S' (b, cast_vec_int_to_rat c)}
  have re : ∀ {A b c}, cast_vec_int_to_rat A = (N : ℚ) • coefficient_true_branch S S' (b, cast_vec_int_to_rat c) → int_matrix_to_real_matrix_quadratic_form_bounds A = (N : ℝ) • coefficient_true_branch (construct_H_from_e S) (construct_H_from_e S') (over_morphism_component_properties b, int_matrix_to_real_matrix_quadratic_form_bounds c) := fun {A b c} w => by
    have u : ∀ {g} (A : matrix_over g ℤ), int_matrix_to_real_matrix_quadratic_form_bounds A = construct_H_from_e (cast_vec_int_to_rat A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [u, u, w]
    exact (Matrix.ext fun _ _ => Rat.cast_mul _ _ : _ = ((N : ℚ) : ℝ) • construct_H_from_e _).trans (congrArg₂ _ (Rat.cast_natCast N) (block_diagonal_linear_map_commutes_with_map _))
  have gen : ∀ b ∈ Algebra.adjoin ℚ {a}, ∀ c ∈ insert 0 Z₁, Z b → adjoint_pair_integral_symplectic_embedding ψ b (-b) → (-b * b * e').trace ≤ (X + 2) ^ k →
      coefficient_true_branch (construct_H_from_e S) (construct_H_from_e S') (over_morphism_component_properties b, int_matrix_to_real_matrix_quadratic_form_bounds c) ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' U) := fun b u c v w j o =>
    let ⟨A, h⟩ := (shift_two _ (w.reindex_family_via_equiv_structure_transfer_via_reindexing (twist_unit c))).ex
    (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 n0.ne')).1 (Submodule.subset_span ⟨A, ⟨b, u, c, v, j, o, h⟩, re h⟩)
  have s0 : ∀ c ∈ insert 0 Z₁, transformed_trace_formula c ≤ Y ∧ anti_commutes_with_J (cast_vec_int_to_rat c) ∧ ∀ c' ∈ insert 0 Z₁, c * c' = c' * c := by
    rintro c (rfl | u)
    · simp [transformed_trace_formula, anti_commutes_with_J]
    refine ⟨(s' c u).1, ?_, Set.forall_mem_insert.2 ⟨by simp, (s' c u).2.2⟩⟩
    rw [anti_commutes_with_J, ← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _),
      (s' c u).2.1, Matrix.map_zero _ (map_zero _)]
  refine ⟨⟨o.1, o.2.1, degree_monotone_in_subset o.2.2 bound_iterated.2.1, fun j => degree_monotone_in_subset (derivation_map_mul_product_rule (derivation_map_mul_product_rule d (integral_matrix_block_diagonal (degree_monotone_in_subset (R.den.1 j) h_le_self_pow_4) fun _ _ => zero_mem _)) d')
    bound_iterated.1, R.main_result_step_one.1⟩, fun v v' f f' => ⟨r v ▸ block_diagonal_preserves_property_symplectic_intertwining G (negation_relation_preserved p v) (by simp [anti_commutes_with_J]), ?_⟩, ⟨coefficient_true_branch (construct_H_from_e S) (construct_H_from_e S') (z, cast_to_complex σ), U, ?_, ?_,
      fun x hx => ⟨(chosen_element_properties R V F hσ hx).1, by rw [(chosen_element_properties R V F hσ hx).2, r, ← map_smul, ← map_add]; simp [shifted_vector_descent_approximation_framework]⟩⟩, fun x hx v f =>
    ⟨fun u => (r2 v f).trans ((V.mv x hx).2.2.2.2 v u f), fun u => ?_⟩⟩
  · rw [r, r, r, block_diagonal_linear_map_multiplication G, block_diagonal_linear_map_multiplication G, ← map_sub, Prod.mk_sub_mk, sub_self, block_diagonal_injectivity_condition G, representation_preserves_commutator_commuting_element_lifts p, (V.mapped_G_satisfies_condition v f).eq, (V.mapped_G_satisfies_condition v' f').eq,
      mul_assoc _ (linear_map_from_basis ρ v), mul_assoc _ (linear_map_from_basis ρ v'), ← mul_sub, ← mul_assoc, exp_decay_factor]
  · rw [← Prod.fst_add_snd (z, cast_to_complex σ), map_add]
    refine add_mem ((Submodule.span_le (p := .comap (coefficient_true_branch (construct_H_from_e S) (construct_H_from_e S') ∘ₗ .inl ℝ _ _) (.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' U)))).2 ?_ (z_in_odd_power_span R))
      ((Submodule.span_le (p := .comap (coefficient_true_branch (construct_H_from_e S) (construct_H_from_e S') ∘ₗ .inr ℝ _ _) (.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' U)))).2 ?_ s)
    · rintro _ ⟨j, u, v, rfl⟩
      have := gen (a ^ j) (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) j) 0 (.inl rfl) (complex_norm_bound j)
        (v.neg_pow a ▸ (isometry_neg_iff.2 p.cm.2.2.1).pow j) (v.neg_pow a ▸ hk ▸ trace_bound_odd_powers R V u)
      rwa [rational_to_real_embedding_preserves, map_pow, show int_matrix_to_real_matrix_quadratic_form_bounds (0 : matrix_over g' ℤ) = 0 from Matrix.map_zero _ Int.cast_zero] at this
    · rintro _ ⟨c, u, rfl⟩
      have := gen 0 (zero_mem _) c (.inr u) (fun _ _ => zero_mem _) (by simp [adjoint_pair_integral_symplectic_embedding]) (by simp; positivity)
      rwa [rational_to_real_embedding_preserves, map_zero] at this
  · rintro A ⟨b, u, c, v, j, o, h⟩
    have be := commute_with_adjoin_element V.id.2.2.1.symm u
    have sp := block_diagonal_preserves_property_symplectic_intertwining F j (s0 c v).2.1
    refine ⟨Int.cast_le (R := ℚ).1 ?_, embedding_injective_transfer_structure_congruence ?_, ?_, fun v f => ?_⟩
    · have w : (-cast_vec_int_to_rat c * cast_vec_int_to_rat c).trace ≤ Y := by
        rw [← norm_via_symplectic_trace (isometry_neg_iff.2 (s0 c v).2.1), quadratic_form_map_ring_hom_symplectic_intertwining, eq_intCast]; exact_mod_cast (s0 c v).1
      rw [← eq_intCast (Int.castRingHom ℚ), ← quadratic_form_map_ring_hom_symplectic_intertwining, show A.map _ = _ from h, quadratic_form_smul_symplectic_intertwining, norm_via_symplectic_trace (isometry_neg_iff.2 sp), ← map_neg, Prod.neg_mk,
        block_diagonal_linear_map_multiplication F, block_diagonal_linear_map_trace F, mul_assoc (-b), be, ← mul_assoc, mul_assoc _ e', V.id.1]
      refine (mul_le_mul_of_nonneg_left (add_le_add o w) (sq_nonneg _)).trans ?_
      exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_left n1 2) (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) k) Y)).trans bound_iterated.2.2
    · rw [cast_vec_int_to_rat, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, show A.map _ = _ from h, transpose_smul,
        smul_mul_assoc, mul_smul_comm, ← smul_add, sp, smul_zero, cast_vec_int_to_rat, Matrix.map_zero _ (map_zero _)]
    · rintro A' ⟨b', u', c', v', -, -, h'⟩
      refine embedding_injective_transfer_structure_congruence (Matrix.map_mul.trans (.trans ?_ Matrix.map_mul.symm))
      rw [show A.map _ = _ from h, show A'.map _ = _ from h', smul_mul_smul_comm, smul_mul_smul_comm, block_diagonal_linear_map_multiplication F, block_diagonal_linear_map_multiplication F, ← Matrix.map_mul,
        ← Matrix.map_mul, (s0 c v).2.2 c' v', ← be, ← commute_with_adjoin_element V.id.2.2.1.symm u', mul_assoc, mul_assoc,
        commute_with_adjoin_element (commute_with_adjoin_element rfl u).symm u']
    have : Commute (over_morphism_component_properties b) (linear_map_from_basis ρ v) := Commute.sum_right _ _ _ fun k _ => Commute.smul_right
      (Commute.map (commute_with_adjoin_element (p.lie k k).2.2.symm u).symm rat_matrix_to_real_matrix) _
    rw [re h, r, smul_mul_assoc, mul_smul_comm, block_diagonal_linear_map_multiplication G, block_diagonal_linear_map_multiplication G, mul_zero, zero_mul, (V.mapped_G_satisfies_condition v f).eq, ← cast_preserves_multiplication, ← be, cast_preserves_multiplication,
      mul_assoc, mul_assoc, this.eq]
  have c : Commute (linear_map_from_basis ρ v) (linear_map_from_basis ρ x) := (sub_eq_zero.1 ((representation_preserves_commutator_commuting_element_lifts p x v).symm.trans (by rw [u, rho_linear_map_apply, map_zero]))).symm
  have := index_var (embed_to_r_vector R hx.1) (embed_to_r_vector R hx.1) (commute_with_rotated_exponential p (commute_representation_with_a p v) c).eq (negation_relation_preserved p v) exp_decay_factor V.id.2.1.r ((V.mv x hx).2.2.1.smul_right _).exp_right
  have w := trace_scaling_relation R hx.1 v
  rw [L.left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, u, mulVec_zero, smul_zero, add_zero] at w
  rw [neg_mul, neg_mul, trace_neg, trace_neg] at this
  rw [r2 v f, sq]
  exact (this.trans w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h_le_self_pow_4.trans bound_iterated.2.1)) (transfer_data_structure_weight_decomposition_proximity.nonneg_centralizer_extension hx.1 v))
theorem trace_bound_transfer (V' : OpSubgroupStructure ρ ψ a e₂ z e y q i' l') (F' : is_eisenstein_conjugate ψ e₂ T T') (hσ' : σ' ∈ symm_implies g') (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) (hx' : x' ∈ symplectic_structure D (over_morphism_component_properties l'))
    (d : data_structure_height_bounds_and_theta_series_approximation Y T) (d' : data_structure_height_bounds_and_theta_series_approximation Y S') {φ φ' φ''} (b : data_structure_height_bounds_and_theta_series_approximation Y φ) (o : φ' * φ = fromBlocks e' 0 0 1) (u : fromBlocks e₂ 0 0 1 * φ = φ)
    (v : φ * fromBlocks e' 0 0 1 = φ) (c : construct_H_from_e φ * fromBlocks (shifted_vector_descent_approximation_framework ρ z x) 0 0 (cast_to_complex σ) = fromBlocks (shifted_vector_descent_approximation_framework ρ z x') 0 0 (cast_to_complex σ') * construct_H_from_e φ)
    (j : adjoint_pair_integral_symplectic_embedding (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) φ φ'') (w : (φ'' * φ).trace ≤ Y) (hB : (Y + 2) ^ 3 ≤ B₁) :
    delta_approximation_relation B₁ (low_range_reflection ρ z S S' σ x) (low_range_reflection ρ z T T' σ' x') (T * φ * S') := by
  refine ⟨(isUnit_det_of_left_inverse (B := S * φ' * T') (by rw [F'.mul, mul_assoc φ', u, o, F.b_matrix_equality_from_gamma, F.i])).ne_zero,
    degree_monotone_in_subset (derivation_map_mul_product_rule (derivation_map_mul_product_rule d b) d') (le_trans (by nlinarith) hB), ?_, ?_⟩
  · rw [F.transformed_trace_formula F' j, mul_assoc φ'', u, mul_assoc, v]
    exact w.trans (Nat.cast_le.2 ((le_trans (by omega) (Nat.le_self_pow (by omega) _)).trans hB))
  rw [(chosen_element_properties R V F hσ hx).2, (chosen_element_properties R V' F' hσ' hx').2, eval_monomial_eq_theta, eval_monomial_eq_theta, show toR (T * φ * S') = construct_H_from_e T * construct_H_from_e φ * construct_H_from_e S' by
    rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl, (symplectic_change_of_basis.map F _).mul, (symplectic_change_of_basis.map F' _).mul, ← Matrix.map_mul (L := φ), v, c,
    mul_assoc _ _ (construct_H_from_e φ), ← Matrix.map_mul, u]

end almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
