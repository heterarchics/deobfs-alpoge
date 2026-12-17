import Proofs.scaled_factorization_equivariance
import Proofs.iterated_tower_bounds
import Proofs.automorphic_form_orbit
import Proofs.bounded_poly_algebraic_roots
import Proofs.lifting_denominator_clearing
import Proofs.ackermann_function_growth
import Proofs.ackermann_valuation_transfer
import Proofs.symplectic_growth_bounds
import Proofs.scalar_mul_congruence

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.pair_factorization_definitions.triple_lift
section
open almost_complex_lattice_automorphic MvPolynomial analytic_homogeneous_polynomial_framework U.main_hypotheses_bundle_automorphic_transfer_framework_2
variable {n r M R R' : ℕ} {L : structure_alt_jac n} {J J' : Fin n → ℝ} {θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem pair_iff_expanded_form : zeta_separation_structure L J θ Λ R ζ ↔ good_condition_for_theta L (affine_set L J) (good_dim L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (automorphic_equiv_definition L).1 (c i), fun j f hf => e j f ((automorphic_equiv_definition L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (automorphic_equiv_definition L).2 (e i), fun j f hf => g j f ((automorphic_equiv_definition L).1 hf)⟩, p, q, s, t⟩⟩
theorem pair_iff_alternative_form : zeta_separation_structure L J θ (tag_of L J M) R ζ ↔ presentation_data_descent_data_frobenius_lifting L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem pair_monotone_in_R (h : zeta_separation_structure L J θ Λ R ζ) (l : R ≤ R') : zeta_separation_structure L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, spectral_gap_data R P → spectral_gap_data R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem pair_membership_transfer_pair_predicate_transfer_and_bounds (m : J ∈ affine_set L J') (h : zeta_separation_structure L J θ Λ R ζ) : ∃ θ', zeta_separation_structure L J' θ' Λ R ζ ∧ span_membership_set L J' θ' = span_membership_set L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', good_condition_for_theta L (affine_set L J') (good_dim L J') (fun _ => Λ) θ' 0 R ζ ∧
      orbit_set_of_theta L (affine_set L J') (good_dim L J') θ' = orbit_set_of_theta L (affine_set L J) (good_dim L J) θ := by
    rw [← orbit_set_invariance L m, ← dimension_invariance_orbit L m]
    exact ⟨θ, pair_iff_expanded_form.1 h, rfl⟩
  exact ⟨θ', pair_iff_expanded_form.2 p, q⟩
theorem pair_index_transfer (m : J ∈ affine_set L J') (h : Pair L J Λ M R) : Pair L J' Λ M R := by
  obtain ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h
  obtain ⟨tiling_type, bound_iterated, k_leq_R_bound⟩ := pair_membership_transfer_pair_predicate_transfer_and_bounds m b
  obtain ⟨θ', c1, c2⟩ := pair_membership_transfer_pair_predicate_transfer_and_bounds m (pair_iff_alternative_form.2 c)
  rw [indep_J_ackermann_dominated_approximation_5 (orbit_set_invariance L m)] at c1
  exact ⟨r, r', tiling_type, θ', g, ζ, Z, a, bound_iterated, pair_iff_alternative_form.1 c1, fun y u => by rw [k_leq_R_bound, c2]; exact d y ((orbit_set_invariance L m).ge u)⟩
theorem property_R_monotone_with_params {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩

end
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.U.minimal_idempotent_structure analytic_homogeneous_polynomial_framework U.main_hypotheses_bundle_automorphic_transfer_framework_2 MvPolynomial

theorem strict_inequality_A_1 (R : ℕ) : R < A 1 R := lt_ack_right 6 R
theorem lambda_slope (R : ℕ) : R ≤ A 1 R := (lt_ack_right 6 R).le
attribute [local irreducible] A
theorem pair_monotone_in_R_variant {n M R R' : ℕ} {L : structure_alt_jac n} {J Λ} (h : Pair L J Λ M R) (l : R ≤ R') : Pair L J Λ M R' :=
  let ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h; ⟨r, r', Θ, θ, g, ζ, Z, a, pair_monotone_in_R b l, pair_iff_alternative_form.1 (pair_monotone_in_R (pair_iff_alternative_form.2 c) l), d⟩
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k r j N m c : ℕ} {θ : vec_2 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (gl_int D.n)}
theorem triv (z : growth_param_conditions c) : transfer_structure_embedding_tower_proportionality D M (k * j) (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) (D.tag_of M) 0 ∧
    analytic_path_structure c (X (.inr none) : MvPolynomial (Fin r ⊕ Option (Fin 0)) ℂ) ∧ morphism_compatibility_structure (X (.inr none)) D (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) θ j :=
  ⟨⟨⟨fun _ a => a.elim0, fun _ _ => ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩⟩, fun _ _ => Function.injective_of_subsingleton _, le_rfl,
    fun _ h => iff_of_true h fun _ _ => Subsingleton.elim _ _, fun _ => ⟨1, one_mem _, fun _ _ => Subsingleton.elim _ _⟩⟩,
    ⟨(totalDegree_X _).trans_le (le_trans (by decide) z), fun μ => idempotent_is_integral z (by rw [coeff_X']; split_ifs <;> simp)⟩,
    fun _ _ _ _ _ _ => by simp [pair_factorization_definitions.ev], 0, fun _ _ => (norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le (zero_mul _).ge⟩
theorem existence_of_bounded_fin_type (z : growth_param_conditions c) (l : r + j + m ≤ c) (l' : k ≤ c) :
    ∃ n, k * (j + 1) + n ≤ A 1 c ∧ Nonempty (Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)) := by
  have : sc_reaches_class (iterated_ack_right_bound z) r 0 := ⟨show r ≤ c by omega⟩
  have : sc_reaches_class (iterated_ack_right_bound z) j 0 := ⟨show j ≤ c by omega⟩
  have : sc_reaches_class (iterated_ack_right_bound z) m 0 := ⟨show m ≤ c by omega⟩
  have : sc_reaches_class (iterated_ack_right_bound z) k 0 := ⟨l'⟩
  exact ⟨Fintype.card ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)), ackermann_bound_index_leq_A1 z _, ⟨(Fintype.equivFin _).symm⟩⟩
variable (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k)
include M0 block_matrix_type B wt
theorem iterate_R_ge_two (t_is_divisible_by_p : separation_structure_from_polynomial_data) (re : ring_closure_property) (product_height : main_pair_conclusion_pair_factorization_definitions) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.tag_of M ≤ D.tag_of 1) (ring_int_embedding : 0 < j) (z : growth_param_conditions c)
    (l : r + j + m ≤ c) (l' : k ≤ c) (vanishing_on_invertible_R_matrices : complex_invariance c (· ∈ differential_matrix_data D.X θ)) {u : _ → Fin N → Fin m → ℂ} {q Φ} (p : analytic_path_structure c Φ)
    (c1 : transfer_structure_embedding_tower_proportionality D M (k * j) u Γ q) (matrix_compatibility_under_map : morphism_compatibility_structure Φ D u θ j) : Pair D.L D.y₀ Γ M (A 20 (A 1 c)) := by
  obtain ⟨c2, p2, one_le_two_pow_nat⟩ := triv (D := D) (M := M) (k := k) (j := j) (θ := θ) z
  have quarter_min : 65536 ≤ A 1 c := Nat.le_trans z (lambda_slope c)
  obtain ⟨ζ, product_height⟩ := product_height (A 1 c) quarter_min
  have w_is_grade_zero : 0 < k * (j + 1) := Nat.mul_pos wt.1 j.succ_pos
  obtain ⟨n₁, l₁, ⟨e₁⟩⟩ := existence_of_bounded_fin_type (𝒯 := 𝒯) z l l'
  obtain ⟨n₂, l₂, ⟨e₂⟩⟩ := existence_of_bounded_fin_type (𝒯 := 𝒯) (j := j) (m := 0) z (by omega) l'
  obtain ⟨Θ, abs_le_one_cases, main_result_step_three⟩ := @product_height D Γ (c1.2.2.1.trans le) (k * (j + 1)) _ (_) (fun y => evaluate_over_D 𝒯 j (θ y) (u y q)) n₁ e₁ w_is_grade_zero l₁
    (t_is_divisible_by_p D M k r θ 𝒯 M0 block_matrix_type B wt one j N m u Γ q Φ c ring_int_embedding z l vanishing_on_invertible_R_matrices p c1 matrix_compatibility_under_map)
    (re D M k r θ 𝒯 M0 block_matrix_type B wt one j N m u Γ q ring_int_embedding c1)
  obtain ⟨θ', linear_bound_coefficient, main_result_final⟩ := @product_height D (D.tag_of M) le (k * (j + 1)) _ (_) (fun y => evaluate_over_D 𝒯 j (θ y) Fin.elim0) n₂ e₂ w_is_grade_zero l₂
    (t_is_divisible_by_p D M k r θ 𝒯 M0 block_matrix_type B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 _ c ring_int_embedding z (by omega) vanishing_on_invertible_R_matrices p2 c2 one_le_two_pow_nat)
    (re D M k r θ 𝒯 M0 block_matrix_type B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 ring_int_embedding c2)
  refine ⟨n₂, n₁, Θ, θ', e₁.symm ∘ Prod.map id (Sum.map id Fin.elim0) ∘ e₂, ζ, _, e₁.symm.injective.comp ((Function.injective_id.prodMap
    (Function.injective_id.sumMap (Function.injective_of_subsingleton _))).comp e₂.injective), abs_le_one_cases, pair_iff_alternative_form.1 linear_bound_coefficient,
    fun y u => ⟨main_result_step_three y u, (main_result_final y u).trans (congrArg _ (funext fun x => funext fun i => ?_))⟩⟩
  simp only [Function.comp, Equiv.apply_symm_apply]
  obtain ⟨p, a | a⟩ := e₂ i
  exacts [rfl, a.elim0]
theorem block_to_move_alt (cons_vector_def : support_separation_property) (sh : bounded_dimension_reduction_pair_factorization_definitions) {F : ℕ → ℕ} {R R' : ℕ} (Q : irreducible_triple_structure.good_bound_structure_approximation_hypotheses_valuation_definitions F D R) (h : R ≤ R') (v : matrix_determinant_diophantine_approximation.filtration_pair D Γ R') (le : Γ ≤ D.tag_of M)
    (i0 : Γ.relIndex (D.tag_of M) ≠ 0) (z : growth_param_conditions c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.derivation_as_end D, ∃ (u : _ → Fin (Γ.relIndex (D.tag_of M)) → Fin m → ℂ), ∃ o, transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o :=
  sh D M (k * j) _ Γ le block_matrix_type i0 (fun n f => Q.dim R' h Γ _ n f v)
    (cons_vector_def D M k r θ 𝒯 M0 block_matrix_type B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (cons_vector_def : support_separation_property) (sh : bounded_dimension_reduction_pair_factorization_definitions) (submatrix_2 : polynomial_root_factorization_step_pair_factorization_definitions) (t_is_divisible_by_p : separation_structure_from_polynomial_data) (re : ring_closure_property) (product_height : main_pair_conclusion_pair_factorization_definitions) {F : ℕ → ℕ} (g : fast_growing_structure F) {R : ℕ} (b : growth_param_conditions R)
    (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.tag_of M ≤ D.tag_of a) (Q : irreducible_triple_structure.good_bound_structure_approximation_hypotheses_valuation_definitions F D ((sc_from_growth g b).tower_10_pow_100 1)) (fintype_index : witt_eval2_map_commute D.L D.y₀ Γ R)
    (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (sc_from_growth g b).tower_10_pow_100 2) (shift_two : k ≤ (sc_from_growth g b).tower_10_pow_100 2) (vanishing_on_invertible_R_matrices : complex_invariance ((sc_from_growth g b).tower_10_pow_100 9) (· ∈ differential_matrix_data D.X θ)) :
    Pair D.L D.y₀ (Γ ⊓ D.tag_of M) M ((sc_from_growth g b).tower_10_pow_100 99) := by
  obtain ⟨T, t1, t2⟩ := fintype_index.2
  obtain ⟨i0, i_two_ge_one⟩ := property_R_monotone_with_params (Λ := D.tag_of M) fun γ u => t2 γ (((almost_complex_lattice_automorphic.L.field_property_instance D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 i_two_ge_one
  have v := matrix_determinant_diophantine_approximation.J.compatible_structure_canonical_family (D := D) almost_complex_lattice_automorphic.L.field_property_instance M0
  rw [inf_eq_left.2 (le 3 block_matrix_type)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.tag_of M) (D.tag_of M) (D.tag_of 3) inf_le_right (le 3 block_matrix_type)
  obtain ⟨j, successor_index_selector⟩ : ∃ j, j = A 1 ((sc_from_growth g b).tower_10_pow_100 2) := ⟨_, rfl⟩
  have ring_int_embedding : 0 < j := (Nat.zero_le _).trans_lt ((strict_inequality_A_1 _).trans_eq successor_index_selector.symm)
  have : sc_reaches_class (sc_from_growth g b) M 0 := ⟨l⟩
  have : sc_reaches_class (sc_from_growth g b) D.n 0 := ⟨l'⟩
  have : sc_reaches_class (sc_from_growth g b) r 2 := ⟨n1⟩
  have : sc_reaches_class (sc_from_growth g b) k 2 := ⟨shift_two⟩
  have : sc_reaches_class (sc_from_growth g b) j 3 := ⟨successor_index_selector.le.trans (construct_submodule_family g b 2 1 le_rfl)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (sc_from_growth g b).tower_10_pow_100 3 := count_in_set _ _ _
  obtain ⟨m, m1, u, q, matrix_map_subtype⟩ := block_to_move_alt M0 block_matrix_type B wt cons_vector_def sh Q (R' := (sc_from_growth g b).tower_10_pow_100 3) (sc_from_growth g b).up ⟨inf_le_right.trans (le 3 block_matrix_type),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (i_two_ge_one.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((sc_from_growth g b).f_preserves_bound 2) (count_in_set _ _ _) n1 shift_two successor_index_selector.ge
  generalize (Γ ⊓ D.tag_of M).relIndex (D.tag_of M) = N at u q matrix_map_subtype i_two_ge_one
  have : sc_reaches_class (sc_from_growth g b) N 0 := ⟨i_two_ge_one.trans t1⟩
  have a2 : (sc_from_growth g b).tower_10_pow_100 4 * (k * j + 1) ^ D.n ≤ (sc_from_growth g b).tower_10_pow_100 9 := count_in_set _ _ _
  have : sc_reaches_class (sc_from_growth g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((sc_from_growth g b).bounded_succ_instance 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (sc_from_growth g b).tower_10_pow_100 12 := count_in_set _ _ _
  have a_le_t_minus_invR_times_J_with_Q : r + j + m ≤ (sc_from_growth g b).tower_10_pow_100 15 := count_in_set _ _ _
  have ackermann_bound_by_A : F ((sc_from_growth g b).tower_10_pow_100 1) ≤ (sc_from_growth g b).tower_10_pow_100 12 := ((sc_from_growth g b).bounded_succ_instance 1).ge.trans (sc_from_growth g b).up
  obtain ⟨Φ, u', q', p1, c1, matrix_compatibility_under_map⟩ := submatrix_2 D M k r θ 𝒯 M0 block_matrix_type B wt j N m u _ q _ ((sc_from_growth g b).f_preserves_bound 12) a3
    (irreducible_triple_structure.bounded_group_generation_monotone_in_radius (Q.gen _ le_rfl M ⟨M0, block_matrix_type, count_in_set _ _ _⟩) ackermann_bound_by_A) (P.approx_relation_monotone_approximation_and_algebraic_transfer vanishing_on_invertible_R_matrices (sc_from_growth g b).up) matrix_map_subtype
  have e : A 20 ((sc_from_growth g b).tower_10_pow_100 12) ≤ (sc_from_growth g b).tower_10_pow_100 15 := (construct_submodule_family g b 12 3 le_rfl).trans (sc_from_growth g b).up
  have e' : A 1 ((sc_from_growth g b).tower_10_pow_100 15) ≤ (sc_from_growth g b).tower_10_pow_100 16 := (construct_submodule_family g b 15 1 le_rfl).trans (sc_from_growth g b).up
  exact pair_monotone_in_R_variant (iterate_R_ge_two M0 block_matrix_type B wt t_is_divisible_by_p re product_height one (le 1 (one_dvd M)) ring_int_embedding ((sc_from_growth g b).f_preserves_bound 15) a_le_t_minus_invR_times_J_with_Q (count_in_set _ _ _) (P.approx_relation_monotone_approximation_and_algebraic_transfer vanishing_on_invertible_R_matrices (sc_from_growth g b).up)
    ⟨p1.1.trans e, fun μ => integral_element_ring_monotone (p1.2 μ) e⟩ c1 matrix_compatibility_under_map) ((construct_submodule_family g b 16 3 e').trans (sc_from_growth g b).up)
end
theorem pair_height_add : subgroup_lift_implication := fun cons_vector_def sh submatrix_2 t_is_divisible_by_p re product_height F ok al n L J M s m sl M0 block_matrix_type l Γ fintype_index => by
  have g := ok.to_onnf_abbrev.1.tofast_growing_structure
  have b : growth_param_conditions (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (sc_from_growth g b).tower_10_pow_100 i := fun i => le_self_add.trans ((sc_from_growth g b).up (Nat.zero_le i))
  have subspace_rank_closure : ∀ i, choice_admissibility L ((sc_from_growth g b).tower_10_pow_100 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', delta_x_expansion_sum, delta_eq_difference⟩ := ok.y0_in_domain_X n L _ b (subspace_rank_closure 0) J m
  rw [← indep_J_ackermann_dominated_approximation_5 (orbit_set_invariance L delta_x_expansion_sum)]
  refine pair_index_transfer delta_x_expansion_sum ?_
  replace fintype_index : witt_eval2_map_commute L J' Γ s := by
    unfold witt_eval2_map_commute at fintype_index ⊢
    rwa [admissible_transform_invariance (orbit_set_invariance L delta_x_expansion_sum)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : data_bundle_almost_complex_lattice_automorphic, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ delta_x_expansion_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : bounded_integral_element_bounded_integrality D ((sc_from_growth g b).tower_10_pow_100 1) := ⟨(sc_from_growth g b).f_preserves_bound 1, subspace_rank_closure 1, delta_eq_difference⟩
  have lv : OpSubgroupStructure M ((sc_from_growth g b).tower_10_pow_100 1) := ⟨M0, block_matrix_type, l.trans (o 1)⟩
  obtain ⟨S, N, implies_E⟩ := universal_constructible_structure_exists ok.product_height
  have e2 := (sc_from_growth g b).bounded_succ_instance 1
  have u0 : ackermann_13 ((sc_from_growth g b).tower_10_pow_100 1) ≤ (sc_from_growth g b).tower_10_pow_100 2 := (ok.to_onnf_abbrev.1.f_i_nonzero _).trans e2.ge
  obtain ⟨n1, ⟨k, shift_two, -, kappa_injective, theta_specialization, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : sc_reaches_class (sc_from_growth g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.algebra_map_preserves_structure (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.to_onnf_abbrev D D α 0 M M _ sd sd lv lv a1 (fun _ => idempotent_is_integral sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have vanishing_on_invertible_R_matrices : complex_invariance ((sc_from_growth g b).tower_10_pow_100 9) (· ∈ differential_matrix_data D.X ((S.C D).θ M)) := P.approx_relation_monotone_approximation_and_algebraic_transfer ((((class_bounded_equivalence.of_exists_and_bound (s := sc_from_growth g b) (P.approx_relation_monotone_approximation_and_algebraic_transfer gp u0)).comp _
    (fun x => (x, x)) _).congr_pred fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((sc_from_growth g b).up (by decide))
  have B := ((S.C D).base M M0 block_matrix_type).1
  have property_N := fun γ => ((almost_complex_lattice_automorphic.L.field_property_instance D M).1 γ).1
  have le : ∀ a, a ∣ M → D.tag_of M ≤ D.tag_of a := fun a d γ u =>
    ((almost_complex_lattice_automorphic.L.field_property_instance D a).1 γ).2 ⟨(property_N γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((property_N γ u).2 i j)⟩
  have wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M ((S.C D).θ M) k := ⟨kappa_injective, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X (shadowing_orbit_matrix_bounds.homogeneous_mv_poly_bound theta_specialization p).1 e, fun γ u y v => by
    rw [e y v, e _ ((property_N γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (shadowing_orbit_matrix_bounds.homogeneous_mv_poly_bound theta_specialization p).2 γ u y v⟩⟩⟩
  exact pair_monotone_in_R_variant (mid M0 block_matrix_type B wt cons_vector_def sh submatrix_2 t_is_divisible_by_p re product_height g b one le (al D _ sd).1 ⟨fintype_index.1, fintype_index.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩ (l.trans (o 0))
    (subspace_rank_closure 0).1 (n1.trans u0) (shift_two.trans u0) vanishing_on_invertible_R_matrices) (G.ackermann_bounded_rank g ok.to_onnf_abbrev.2 s b)

end fast_growing_bounds_algebraic.pair_factorization_definitions.triple_lift
