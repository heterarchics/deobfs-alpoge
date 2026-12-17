import Proofs.lie_adjoin_membership
import Proofs.subspace_eigenvalue_closure
import Proofs.complex_embedding_compat

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.valuation_integrality_spectral.B Filter
open Algebra (adjoin)
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling)
open E (vector_field_and_frame_conditions theta_linear_map arc_relation_property)
open lie_adjugation_intertwining (matrix_spectrum_cardinality abs_val_le_pow unitary_condition spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining Ext)
open weight_decomposition_proximity (lifting_condition_integrality_embedding_bounded p_adic_val)
open valuation_integrality_spectral (galois_representation_structure_valuation_integrality_spectral bounded_chart_structure bounded_conjugate_existence galois_discriminant_condition bounded_index_subgroup_existence gaussian_lipschitz_bound existence_of_l_adic_element bounded_denominator_for_algebraic_element centralizer_and_idempotent_decomposition galois_representation_existence)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

theorem p_adic_idempotent_existence (is_evaluation_lift_propagation : bounded_conjugate_existence) (galois_discriminant_cond : galois_discriminant_condition) : ∃ c : ℕ, ∀ (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] (A : Subgroup (bounded_chart_structure k)) (τ : bounded_chart_structure k) (r p₀ : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → growth_bound_structure A → valuation_integrality_spectral.ramification_controlled_set r (bounded_chart_structure k) → compatible_lift_data r A → ∃ (p : ℕ) (v : rule_entry p), ∃ g ∈ A, diophantine_valuation_approximation.has_relatively_compact_range v ∧ ¬ p ∣ r ∧ p ≠ p₀ ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 1 + 2) ^ c := is_evaluation_lift_propagation.imp fun c h k _ A τ r p₀ n height_zero_real ⟨k', _, o⟩ u u' => by
  have := product_sum_eval k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (bounded_chart_structure k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, decomposition_group_antitone le_sup_left m⟩, o _ (decomposition_group_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) height_zero_real
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (galois_discriminant_cond k).1] using f⟩
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {k : vector_field_and_frame_conditions} {y : vec_2 D.n ℝ} {R : galois_representation_structure_valuation_integrality_spectral C k y} {σ : bounded_chart_structure k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ)
variable (R) in
def ev (σ : bounded_chart_structure k) : ℕ := matrix_spectrum_cardinality ((R.ϱ l σ).map i)
theorem nat_plus_one_le_pow_of_two_le (twisted_coeval_term : gaussian_lipschitz_bound) (h : σ ∈ K R (l ^ 2)) {m : ℕ} (o : 0 < m) : ev R i (σ ^ m) = ev R i σ := by
  rw [ev, map_pow, Matrix.map_pow]
  have := power_invariance_congruence_subgroup_bounds (g := (R.ϱ l σ).map i) (mul_one 1) (.one_left _) ((preserves_mem R l σ).1.1.map i.mapMatrix) ((twisted_coeval_term _).1 l i _ (K_R_prime_power_approximation h)) o
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem semiconjugacy_from_eigenvalue {W : sq_matrix D.n ℚ_[l]} {δ : sq_matrix D.n ℚ} {c e : ℕ} (p : W * theta_linear_map δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    SemiconjBy (W.map i) (map_ofReal_formula δ ^ (e * j)) ((R.ϱ l (σ ^ (c * j))).map i) := by
  rw [← rational_matrix_embedding_compatibility i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact (SemiconjBy.pow_right p j).map i.mapMatrix
theorem ev_equals_valuation_of_delta {W : sq_matrix D.n ℚ_[l]} {δ : sq_matrix D.n ℚ} {c e : ℕ} (u : unitary_condition D.L W) (p : W * theta_linear_map δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    ev R i (σ ^ (c * j)) = matrix_spectrum_cardinality (map_ofReal_formula δ ^ (e * j)) := by
  have := conjugation_invariance_congruence_subgroup_bounds (W := W.map i) (u.1.1.map i.mapMatrix) (.one_left _) (semiconjugacy_from_eigenvalue i p j).eq
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem coordinate_cell (j : ℕ) : ‖(l : ℚ_[l])‖ ^ j = ((l : ℝ) ^ j)⁻¹ := by rw [Padic.norm_p, inv_pow]
theorem padic_matrix_limit_exists {u} (h : C.is_Galois_equivariant_pair σ.1 y y u) : structure_good_function u (R.ϱ l σ) := fun j a b => by
  simpa [theta_linear_map, map_int_to_rat] using (R.lim σ u h l).2 (l ^ j) (pow_pos (Fact.out : l.Prime).pos j) a b
variable (theta_log_map : p_adic_log_spectrum_bound) (P : transcendental_witness l)
include theta_log_map
theorem ad_bound_from_ev_bound {m} (h : ∀ τ ∈ K R (l ^ 2), ev R P.j τ ≤ m) : ∀ b ∈ h_nonzero C k y P, matrix_spectrum_cardinality (ad D.L ℂ b) ≤ m := fun b p => by
  refine (theta_log_map l _ P.j).2.2 ((K R (l ^ 2)).toSubmonoid.map (R.ϱ l)) m (by rintro _ ⟨τ, q, rfl⟩; exact h τ q) (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ b)
    (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ p))
  rintro _ ⟨u, g, x, ⟨τ, t, mk⟩, a, b, rfl⟩
  obtain rfl : g = R.ϱ l ⟨τ, fixing_subgroup_membership.2 t⟩ := Matrix.ext fun r s => eq_of_norm_sub_le_zero (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))) fun j => by
      rw [← sub_add_sub_cancel _ (u (l ^ j) r s : ℚ_[l]), coordinate_cell]
      exact (Padic.nonarchimedean _ _).trans (max_le (a j r s) ((norm_sub_rev _ _).trans_le (padic_matrix_limit_exists (σ := ⟨τ, _⟩) mk j r s))))
  refine Submodule.subset_span ⟨_, ⟨_, fun q _ => ?_, rfl⟩, _, b, (weight_decomposition_proximity.padic_centralizer_bound.map_ad_map P.j x).symm⟩
  rw [map_one]
  obtain rfl | o := eq_or_ne q l
  · rw [Nat.cast_pow, norm_pow, coordinate_cell]; exact b.1
  · rw [Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out Fact.out).2 o).pow_right 2), sub_eq_add_neg]
    exact lifting_condition_integrality_embedding_bounded.add (v := p_adic_val q) (preserves_mem R q _).2.1 (weight_decomposition_proximity.padic_centralizer_bound.valuation_rank_negation weight_decomposition_proximity.identity_matrix_degree_zero)
theorem adjoin_coincidence (log : lie_adjugation_intertwining.p_adic_log_spectrum_bound) (h : σ ∈ K R (l ^ 2)) : ∃ m, 0 < m ∧ ∃ a ∈ h_nonzero C k y P, ad D.L ℂ a ∈ adjoin ℂ {(R.ϱ l (σ ^ m)).map P.j} ∧
    (R.ϱ l (σ ^ m)).map P.j ∈ adjoin ℂ {ad D.L ℂ a} := by
  obtain ⟨a, m, o, t⟩ := (log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l σ)).1
  obtain ⟨g1, g2, -⟩ := theta_log_map l (Fin D.n) P.j
  obtain ⟨A, q⟩ := g1 _ (coordinate_cell (l := l) 2 ▸ K_R_prime_power_approximation h)
  replace q := (g2 _ _ q).2.1 m
  simp only [pow_mul] at t
  rw [tendsto_nhds_unique (g2 _ _ q).2.2 t, ← map_pow] at q
  obtain ⟨u, mk⟩ := R.ex (σ ^ m)
  refine ⟨m, o, _, Submodule.subset_span ⟨u, _, a, ⟨_, fixing_subgroup_membership.1 (σ ^ m).2, mk⟩, padic_matrix_limit_exists mk, q, rfl⟩, ?_⟩
  rw [← weight_decomposition_proximity.padic_centralizer_bound.map_ad_map]
  exact ⟨adjoin_map_mem_subalgebra _ ((g2 _ _ q).1.ge (Algebra.self_mem_adjoin_singleton _ _)), adjoin_map_mem_subalgebra _ ((g2 _ _ q).1.le (Algebra.self_mem_adjoin_singleton _ _))⟩
end
theorem small (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {n p N N' j : ℕ} {θ : sq_matrix n ℚ} {Q : sq_matrix n ℝ} (hp : p.Prime) (q : Q.PosDef) (i : (map_to_real_x θ)ᵀ * Q * map_to_real_x θ = Q)
    (sep : (minpoly ℚ θ).Separable) (d : is_clearable_by_scaling (N * p ^ j) θ) (o : 0 < N') (z : IsIntegral ℤ ((N' : ℚ) • θ)) : ∃ (b : ℕ) (s : Set ℂ), 0 < b ∧
      (b : ℝ) ≤ (2 * (N * N')) ^ n ^ 2 ∧ (∀ a ∈ s, IsAlgebraic ℚ a ∧ ramification_controlled_set b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : transcendental_witness l) (W : sq_matrix n ℚ_[l]), l ≠ p →
        IsUnit W → abs_val_le_pow 1 W → abs_val_le_pow 1 W⁻¹ → ∃ (T : sq_matrix n ℂ) (e : Fin n → sq_matrix n ℂ), cyclic_vector_property_cartan_subalgebra_spectral T ∧ CompleteOrthogonalIdempotents e ∧ (∀ χ, entries_in_ring P.O ((b : ℂ) • e χ)) ∧
          (∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)) ∧ (∀ M ∈ adjoin ℂ {T}, M ∈ Submodule.span ℂ (Set.range e)) ∧
          ∀ A ∈ adjoin ℂ {map_ofReal_formula θ}, ∀ B, SemiconjBy (W.map P.j) A B → B ∈ adjoin ℂ {T} := by
  have triangular_action_conditions : 0 < N * N' := mul_pos (Nat.pos_of_mul_pos_right d.1) o
  have c0 : ((N * N' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  obtain ⟨s, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := spec (A := ((N * N' : ℕ) : ℚ) • θ) (by rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]; exact z.nsmul N)
  have t0 : (((N * N' : ℕ) : ℚ) • θ).map (Rat.castHom ℂ) = ((N * N' : ℕ) : ℂ) • map_ofReal_formula θ := Matrix.ext fun _ _ => by simp [map_ofReal_formula]
  rw [t0] at s2
  have dg : cyclic_vector_property_cartan_subalgebra_spectral (((N * N' : ℕ) : ℂ) • map_ofReal_formula θ) := (separable_minpoly_implies_diagonalizable ((sep.map (f := Rat.castHom ℂ)).of_dvd (minpoly.dvd ℂ (map_ofReal_formula θ)
    ((aeval_map_ring_homomorphism (Rat.castHom ℂ) θ _).symm.trans (by rw [minpoly.aeval]; simp))))).of_exists_and_bound (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _)
  obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ := p_adic_norm_bound (Q := N * N') (fun _ => LT.A.galois_fixed_by_valuation_approximation a2) cancellation_mod_three (by exact_mod_cast triangular_action_conditions) (fun a m => ⟨existence_bound_nat_param a m, by
    obtain ⟨v, o, e⟩ := spectrum_iff_eigenvalue_cartan_subalgebra_spectral.1 ((s2 a).1 m)
    have := lift_map_ring_equiv_compat q i (μ := ((N * N' : ℕ) : ℂ)⁻¹ * a) o (by
      rw [mul_smul, ← e, smul_mulVec, inv_smul_smul₀ c0]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    rw [norm_mul, norm_inv, inv_mul_eq_one₀ (norm_ne_zero_iff.2 c0)] at this
    simp [← this]⟩) s1
  refine ⟨b, s, index_three, bound_iterated, fun a m => ⟨(existence_bound_nat_param a m).tower_top.isAlgebraic, fun r O σ r1 r2 minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table => (k_leq_R_bound a m).elim fun c h =>
    div_p_in_V existence_bound_nat_param m (cancellation_mod_three σ a m) h.1 h.2 O r1 r2 minimum_exponential_sum_implies_zero_derivative (fin24_to_fin4_integer_table a (integral_in_valuation_subring O (existence_bound_nat_param a m)) (existence_bound_nat_param a m).tower_top.isAlgebraic)⟩, fun l _ P W lp u w w' => ?_⟩
  have sc : SemiconjBy (W.map P.j) (((N * N' : ℕ) : ℂ) • map_ofReal_formula θ) ((W * theta_linear_map (((N * N' : ℕ) : ℚ) • θ) * W⁻¹).map P.j) := by
    rw [← t0, SemiconjBy, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 u), Matrix.map_mul, rational_matrix_embedding_compatibility]
    rfl
  have ball_norm_equivalence : abs_val_le_pow 1 (W * theta_linear_map (((N * N' : ℕ) : ℚ) • θ) * W⁻¹) := by
    obtain ⟨A, -, e, -⟩ := d.2.2
    have p0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    have : ((N * N' : ℕ) : ℚ) • θ = ((N' : ℚ) / p ^ j) • map_int_to_rat A := by
      rw [e, smul_smul]; congr 1; push_cast; field_simp
    rw [this]
    exact weight_decomposition_proximity.padic_centralizer_bound.valuation_rank_monotone ((lifting_condition_integrality_embedding_bounded.mul (v := p_adic_val l) w (weight_decomposition_proximity.padic_centralizer_bound.valuation_rank_monotone (weight_decomposition_proximity.padic_centralizer_bound.norm_bound_matrix_cast (l := l) ((N' : ℚ) / p ^ j) A) (s := 1) (by
      push_cast
      rw [norm_div, norm_pow, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 lp), one_pow, div_one]
      exact IsUltrametricDist.norm_natCast_le_one _ _)) one_pos.le one_pos.le).mul w' (by positivity) one_pos.le) (by simp)
  generalize W * theta_linear_map (((N * N' : ℕ) : ℚ) • θ) * W⁻¹ = T at sc ball_norm_equivalence
  replace u : IsUnit (W.map P.j) := u.map P.j.mapMatrix
  have cr : ∀ f : Polynomial ℂ, (∀ a ∈ s, f.eval a = 0) → Polynomial.aeval (T.map P.j) f = 0 := fun f h => u.mul_left_eq_zero.1 (by
    rw [← (semiconj_poly_eval sc f).eq, dg.ext (M := Polynomial.aeval _ f) (N := 0) fun μ v e => ?_, mul_zero]
    obtain rfl | o := eq_or_ne v 0
    · rw [mulVec_zero, mulVec_zero]
    · exact (aeval_eigenvalue_map _ f μ v e).trans (by simp [h μ ((s2 μ).2 (spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨v, o, e⟩))]))
  obtain ⟨e, e1, e2, g_inverse_lipschitz⟩ := proj _ cr s1
  refine ⟨_, e, separable_minpoly_implies_diagonalizable (separable_minpoly_injective_roots (t := s) Function.injective_id (cr _ fun a m => by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero m (by simp))), e1, g_inverse_lipschitz P.O.toSubring b (fun a m => ⟨integral_in_valuation_subring _ (existence_bound_nat_param a m),
      (k_leq_R_bound a m).imp fun _ h => ⟨integral_in_valuation_subring _ h.1, h.2⟩⟩) fun r t => (P.int _).2 (ball_norm_equivalence r t), fun χ => one_smul ℂ (e χ) ▸ g_inverse_lipschitz (Subfield.closure _).toSubring 1
      (fun a m => ⟨Subfield.subset_closure (.inr m), _, Subfield.inv_mem _ (prod_mem fun x k => sub_mem (Subfield.subset_closure (.inr m))
        (Subfield.subset_closure (.inr (Finset.mem_of_mem_erase k)))), (inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun x k =>
          sub_ne_zero.2 (Finset.ne_of_mem_erase k).symm)).symm⟩) (fun r t => Subfield.subset_closure (.inl ⟨_, rfl⟩)) χ, e2, fun A m B h => ?_⟩
  replace m := adjoin_transitive (inv_smul_smul₀ c0 (map_ofReal_formula θ) ▸ Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ (((N * N' : ℕ) : ℂ) • map_ofReal_formula θ)) _) m
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m ⊢
  obtain ⟨f, rfl⟩ := m
  exact ⟨f, u.mul_right_cancel ((semiconj_poly_eval sc f).eq.symm.trans h.eq)⟩
variable {S : zeta_measure_structure} (dvd_map : bounded_index_subgroup_existence) (ne : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (twisted_coeval_term : gaussian_lipschitz_bound)
include dvd_map ne twisted_coeval_term
theorem mixed_sub (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ, ∀ {C : D.galois_descent_data_approximation_admissibility} {k y} (R : galois_representation_structure_valuation_integrality_spectral C k y) (i : ℚ_[l] →+* ℂ) (G : Subgroup (bounded_chart_structure k)),
    G ≤ K R (l ^ 2) → G.index ≠ 0 → ∃ g₁ ∈ G, ∃ N ≤ G, ∃ j, (∀ x ∈ N, g₁ * x * g₁⁻¹ ∈ N) ∧ N.index ≤ c * G.index ∧ G ⊓ K R (l ^ j) ≤ N ∧
      ∀ g ∈ N, ∀ τ ∈ K R (l ^ 2), ev R i τ ≤ ev R i (g₁ * g) := by
  obtain ⟨d, q⟩ := maximization_exists (n := D.n) ne 1
  simp only [one_mul, sub_self, add_zero] at q
  refine (dvd_map (Fin D.n) l d 1).imp fun c h C k y R i G p fintype_index => ?_
  obtain ⟨τ, u, v⟩ := exists_max_on_nonempty_set (S := K R (l ^ 2)) (ev R i) (fun _ => matrix_spectrum_cardinality_bound _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fintype_index τ
  obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, ackermann_bound_by_A, e0, iterate_ack_four_le_ack_six, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => K_R_prime_power_approximation (p g.2)) inferInstance
    (by simp) fun _ => ⟨q_bracket_bound, ⟨_, w⟩, pm_identity⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, iterate_ack_four_le_ack_six _ trivial fun u v => (K_R_prime_power_approximation b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ ackermann_bound_by_A)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (nat_plus_one_le_pow_of_two_le i twisted_coeval_term u o).ge).trans (ev_negation_identity ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
variable (is_evaluation_lift_propagation : arc_relation_property → bounded_conjugate_existence) (galois_discriminant_cond : galois_discriminant_condition) (existence_of_l_adic_element_result : existence_of_l_adic_element) (x : Ext S)
include is_evaluation_lift_propagation galois_discriminant_cond existence_of_l_adic_element_result x
theorem ev_bound_transfer_across_primes {D U₀ y k η m} (s : Top.good_subspace_with_prime_rank D U₀) (hy : y ∈ real_span_lie U₀) (R : galois_representation_structure_valuation_integrality_spectral (S.C D) k y) (i : ℚ_[3] →+* ℂ) (hi : (S.C D).monotone_predicate_le k y)
    (hh : (S.C D).bounded_growth_embeddings k y η) (top : ∀ τ ∈ K R (3 ^ 2), ev R i τ ≤ m) (l : ℕ) [Fact l.Prime] (κ : ℚ_[l] →+* ℂ) :
    ∀ τ ∈ K R (l ^ 2), ev R κ τ ≤ m := fun τ hτ => by
  obtain ⟨r₀, _, r2, tower_one_lower_bound⟩ := x.span_of_algebra_map_image.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, span_of_algebra_map_image⟩ := x.span_of_algebra_map_image.2.1 D (square_root_field_closure_result s) r₀ r2
  obtain ⟨_, h_mu_property⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, height_zero_real, -, h_mu_property⟩ := h_mu_property y k η hi hh
  obtain ⟨_, st⟩ := mixed_sub dvd_map ne twisted_coeval_term D l
  obtain ⟨_, pl⟩ := valuation_subring_from_prime_ideal_valuation_galois_descent (is_evaluation_lift_propagation x.ar.2.1) galois_discriminant_cond
  have := hi.2.1
  have p_adic_prime_nonzero := (Fact.out : l.Prime).pos
  have o : growth_bound_structure (K R (l ^ 2 * (3 ^ 2 * r₀)) ⊓ (bounded_chart_structure (IntermediateField.adjoin ℚ {ζ})).subgroupOf (bounded_chart_structure k)) := (K_R_satisfies_property R (by positivity)).good_map_inter
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := st R κ _ (inf_le_left.trans (lower_monotone_in_level (dvd_mul_right _ _))) (o.property_R_monotone_with_params galois_discriminant_cond)
  obtain ⟨k', _, o'⟩ := (o.good_map_inter (K_R_satisfies_property R (pow_pos p_adic_prime_nonzero j))).mono a_le_t_minus_invR_times_J_with_Q
  obtain ⟨r', r1, u⟩ := exists_positive_level_congruence galois_discriminant_cond (k ⊔ k')
  replace u := congruence_subgroup_div_mono u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, -⟩ := pl k N g₁ _ a3 (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => decomposition_group_antitone le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (decomposition_group_antitone le_sup_right (u q O σ a b c d))
  have two_pow_le_ack_three := factorial_divisibility_implies_bound w card_le_two_pow_T ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, double_poly_map⟩ := mul_mem a1 (a2 bound_iterated)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, span_of_algebra_map_image, -⟩ := span_of_algebra_map_image p w y γ k_leq_R_bound (tower_one_lower_bound y hi.1 hy) ((K_R_membership_criterion (by omega) mk).1 (lower_monotone_in_level ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (block_matrix_assembly ▸ fixing_subgroup_membership.1 double_poly_map _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (h_mu_property p w (mt (fun d => (d.mul_right _).mul_left _) card_le_two_pow_T) (block_matrix_assembly ▸ fixing_subgroup_membership.1 (g₁ * g).2)) (block_matrix_assembly ▸ mk)
  have t := existence_of_l_adic_element_result D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk span_of_algebra_map_image
  obtain ⟨W, -, w_of_EE_identity, -, W_cubed_zero, -⟩ := t l (by omega)
  obtain ⟨W', -, W_Ex_zero_if_EE_eigen, -, extended_weight_root_height_bounds_3, -⟩ := t 3 (by omega)
  refine (ackermann_bound_by_A g bound_iterated τ hτ).trans ?_
  rw [← nat_plus_one_le_pow_of_two_le κ twisted_coeval_term (lower_monotone_in_level (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 span_of_algebra_map_image.frob.1) one_pos), ev_equals_valuation_of_delta _ w_of_EE_identity W_cubed_zero, ← ev_equals_valuation_of_delta i W_Ex_zero_if_EE_eigen extended_weight_root_height_bounds_3]
  exact top _ (pow_mem (lower_monotone_in_level (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
omit dvd_map ne twisted_coeval_term is_evaluation_lift_propagation galois_discriminant_cond existence_of_l_adic_element_result x in
theorem sum_bound_by_fourth_power (I K a b b' c c' n : ℕ) : ∃ e : ℕ, ∀ X J d s t t' u p N N' B : ℝ, 2 ≤ X → 0 ≤ J → 0 ≤ d → 0 ≤ s + (t + (t' + u)) → 0 ≤ p →
    0 ≤ N → 0 ≤ N' → 0 ≤ B → J ≤ I → d ≤ X ^ 1 → s ≤ X ^ a → t ≤ X ^ b → t' ≤ X ^ b' → u ≤ K → p ≤ (J * d + (s + (t + (t' + u))) + 1 + 2) ^ c →
    N ≤ p ^ c' → N' ≤ p ^ c' → B ≤ (2 * (N * N')) ^ n → p * B ≤ X ^ e :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (big_O_pow (big_O_add x (big_O_add x (big_O_add x (big_O_mul x (J.trans (nat_cast_le_X_pow x I)) d) (big_O_add x s (big_O_add x t (big_O_add x t' (u.trans (nat_cast_le_X_pow x K))))))
      (one_le_two.trans x')) x') c)
    big_O_mul x p (B.trans (big_O_pow (big_O_mul x x' (big_O_mul x (N.trans (big_O_pow p c')) (N'.trans (big_O_pow p c')))) n))⟩
theorem tor (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (log : lie_adjugation_intertwining.p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) (auxiliary_implication_spectral_bounds_and_nilpotency : bounded_denominator_for_algebraic_element) (mk : galois_representation_existence) (theta_log_map : p_adic_log_spectrum_bound) (index_to_variable : arith_frob_at_existence) (trace_zero_sl2_subalgebra : domain_structural_conditions) (property_S_holds_variant : stable_subalgebra_property S)
    (gen : adjoin_closure_property S) : existence_x S := fun D U₀ s => by
  obtain ⟨r₀, _, r2, tower_one_lower_bound⟩ := x.span_of_algebra_map_image.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, span_of_algebra_map_image⟩ := x.span_of_algebra_map_image.2.1 D (square_root_field_closure_result s) r₀ r2
  obtain ⟨c₀, inverse_right_mul_eq_one⟩ := x.ar.2.2.1 D
  obtain ⟨c₁, h_mu_property⟩ := x.ar.2.2.2.1 D
  obtain ⟨_, id⟩ := auxiliary_implication_spectral_bounds_and_nilpotency D
  obtain ⟨_, trace_zero_sl2_subalgebra⟩ := trace_zero_sl2_subalgebra D
  obtain ⟨a, st⟩ := mixed_sub dvd_map ne twisted_coeval_term D 3
  obtain ⟨b, multiplicative_theta_operator_algebra⟩ := sc_implies x.span_of_algebra_map_image.2.2.2.2.2 (square_root_field_closure_result s)
  obtain ⟨cp, pl⟩ := p_adic_idempotent_existence (is_evaluation_lift_propagation x.ar.2.1) galois_discriminant_cond
  obtain ⟨i⟩ := (index_to_variable 3).1
  have matrix_int_cast := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := product_sum_eval F
  obtain ⟨r', r1, u'⟩ := exists_positive_level_congruence galois_discriminant_cond F
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  refine (sum_bound_by_fourth_power (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀ (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c'
    (D.n ^ 2)).imp fun e h y hy k η hi' hh' p₀ => ?_
  obtain ⟨k₀, _, ceil_t_pow, hi, hh, seminorm_vanishes_on_j⟩ := inverse_right_mul_eq_one y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have eta_pos := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) ceil_t_pow
  generalize hX : finrank ℚ k + η + 2 = X at seminorm_vanishes_on_j ⊢
  have c0_prime_bound : 2 ≤ X := by linarith
  have n0_times_c0_cubed_bound : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 eta_pos]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := multiplicative_theta_operator_algebra R _ _ hi hh M0 n0_times_c0_cubed_bound ((nat_cast_le_X_pow c0_prime_bound _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, height_zero_real, minimum_exponential_sum_implies_zero_derivative, h_mu_property⟩ := h_mu_property y k₀ _ hi hh
  have o : growth_bound_structure (K R (3 ^ 2 * r₀) ⊓ (bounded_chart_structure F).subgroupOf (bounded_chart_structure k₀)) := (K_R_satisfies_property R M0).good_map_inter ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := st R i.j _ (inf_le_left.trans (lower_monotone_in_level (dvd_mul_right _ _))) (o.property_R_monotone_with_params galois_discriminant_cond)
  have kappa_injective := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, bound_iterated, k_leq_R_bound, card_le_two_pow_T, le_two_pow_T, block_matrix_assembly, poly_struct_invariance⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.good_map_inter (K_R_satisfies_property R (pow_pos three_pos j))).mono ackermann_bound_by_A) (congruence_subgroup_div_mono (galois_discriminant_cond k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      ackermann_bound_by_A ⟨⟨lower_monotone_in_level (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        lower_monotone_in_level (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have two_pow_le_ack_three := factorial_divisibility_implies_bound w card_le_two_pow_T ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, double_poly_map⟩ := mul_mem a1 (a2' bound_iterated)
  replace iterate_ack_four_le_ack_six := iterate_ack_four_le_ack_six g bound_iterated
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, span_of_algebra_map_image, -, ce, -⟩ := span_of_algebra_map_image p w y γ k_leq_R_bound (tower_one_lower_bound y hi.1 hy) ((K_R_membership_criterion (by omega) mk).1 (lower_monotone_in_level (dvd_mul_left _ _) m1))
    (by omega) (block_matrix_assembly ▸ fixing_subgroup_membership.1 double_poly_map _ matrix_int_cast) (h_mu_property p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) card_le_two_pow_T) (block_matrix_assembly ▸ fixing_subgroup_membership.1 σ.2)) (block_matrix_assembly ▸ mk)
  obtain ⟨θ, e1, e2, g_inverse_lipschitz, ⟨n, n1, j', shift_two⟩, n', degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := ce x.ar.1
  obtain ⟨f_i_nonzero, -, g1, g2, ⟨_, -, eta2_over_eta3_cubed⟩, -⟩ := span_of_algebra_map_image.frob
  have frobenius_lift_degree_bound_result : map_to_real_x δ *ᵥ z = z := real_span_le_iff (W := (map_to_real_x δ).mulVecLin.eqLocus .id).2 (fun a h => (coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (g2 a h))) span_of_algebra_map_image.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (map_to_real_x θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (adjoin_map_mem_subalgebra (Rat.castHom ℝ) e1) ((weight_decomposition_proximity.padic_centralizer_bound.ad_intertwining_map (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) frobenius_lift_degree_bound_result)).symm
  obtain ⟨sep, -⟩ := id z span_of_algebra_map_image.tor.1.1 θ n n' (p ^ j') g_inverse_lipschitz.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((centralizer_idempotent_decomp D).1 𝔱 δ (Submodule.ext fun b =>
      mem_iff_ad_zero.trans (span_of_algebra_map_image.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 eta2_over_eta3_cubed.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) shift_two square_cubic_bound triple_product_cubic_bound
  obtain ⟨β, 𝒮, h_beta_3, h_beta_le_iterate, beta_plus_one_le_iter, eval_rename_sum_exists⟩ := small a2 w.hp.1 (X_mem_domain_of_L span_of_algebra_map_image.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (map_to_real_x θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((weight_decomposition_proximity.padic_centralizer_bound.ad_intertwining_map (Rat.castHom ℝ) g_inverse_lipschitz.1).transpose_relation (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ shift_two.2.1.isUnit.map _)))) sep shift_two square_cubic_bound triple_product_cubic_bound
  refine ⟨p, β, 𝒮, w.hp.1, le_two_pow_T, h_beta_3, ?_, beta_plus_one_le_iter, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at poly_struct_invariance
    refine h X _ _ _ _ _ _ _ _ _ _ c0_prime_bound (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (minimum_exponential_sum_implies_zero_derivative.trans (big_O_pow n0_times_c0_cubed_bound c₁))
      (Real.log_le_self (by positivity)) poly_struct_invariance (by exact_mod_cast n1) (by exact_mod_cast degree_triple) h_beta_le_iterate
    exact_mod_cast a_le_t_minus_invR_times_J_with_Q.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (K_R_index_bound R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (galois_discriminant_cond F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := existence_of_l_adic_element_result D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk span_of_algebra_map_image
  obtain ⟨W, -, w_of_EE_identity, -, W_cubed_zero, -⟩ := t l lp
  obtain ⟨W', -, W_Ex_zero_if_EE_eigen, -, extended_weight_root_height_bounds_3, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, bound_g_by_beta_J, height_one_spectrum_at_five, v6⟩ := eval_rename_sum_exists l P W lp w_of_EE_identity.1.1 w_of_EE_identity.2.1 w_of_EE_identity.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (K_R_index_bound R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, q_bracket_bound, pm_identity, ev_negation_identity⟩ := adjoin_coincidence theta_log_map P log h
  rw [← pow_mul, ← pow_mul] at pm_identity ev_negation_identity
  replace pm_identity := adjoin_transitive (v6 _ (pow_mem (adjoin_map_mem_subalgebra (Rat.castHom ℂ) e2) _) _ (semiconjugacy_from_eigenvalue P.j W_cubed_zero (m * m'))) pm_identity
  have max_bound_bounded_arithmetic_instances_3_2 := ad_bound_from_ev_bound theta_log_map P (ev_bound_transfer_across_primes dvd_map ne twisted_coeval_term is_evaluation_lift_propagation galois_discriminant_cond existence_of_l_adic_element_result x s hy R i.j hi hh iterate_ack_four_le_ack_six l P.j)
  rw [← nat_plus_one_le_pow_of_two_le i.j twisted_coeval_term (lower_monotone_in_level (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 f_i_nonzero) (mul_pos o o')), ev_equals_valuation_of_delta _ W_Ex_zero_if_EE_eigen extended_weight_root_height_bounds_3, ← ev_equals_valuation_of_delta P.j w_of_EE_identity W_cubed_zero] at max_bound_bounded_arithmetic_instances_3_2
  rw [← (property_S_holds_variant D y k₀ l P hi).2.2 k ceil_t_pow inferInstance] at q_bracket_bound max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := trace_zero_sl2_subalgebra y hi.1
  obtain ⟨hu, block_extract_lower_right, -⟩ := property_S_holds_variant D y k l P hi'
  obtain ⟨matrix_right_inverse, matrix_left_inverse, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨hecke_witness, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := exists_subalgebra_with_adjoin_membership hu block_extract_lower_right rfl matrix_right_inverse matrix_left_inverse s1 s2 q_bracket_bound (v1.of_exists_and_bound pm_identity) fun b q => (max_bound_bounded_arithmetic_instances_3_2 b q).trans (spectrum_cardinality_adjoin ev_negation_identity)
  exact ⟨ε, ⟨v2, v3, hecke_witness, integer_matrix_one, total_scale, fun s q => height_one_spectrum_at_five _ (adjoin_transitive pm_identity (power_p_minus_one_in_closure s q))⟩, bound_g_by_beta_J⟩
theorem growth_bound_under_opaque_algebraic_topological_hypotheses (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (log : lie_adjugation_intertwining.p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) (auxiliary_implication_spectral_bounds_and_nilpotency : bounded_denominator_for_algebraic_element) (mk : galois_representation_existence) (w : killing_implies_complemented_lattice) (r : lie_algebra_killing_property) (fx : uniform_conjugation_bound) (theta_log_map : p_adic_log_spectrum_bound) (pr : transfer_carlson_bound)
    (lc : bounded_degree_bound_property_equivariant_pair_congruence) (pl : arith_frob_at_existence) (trace_zero_sl2_subalgebra : domain_structural_conditions) (re : unitary_finite_order_is_real) (sp : hypothesis_pairwise) (t_is_divisible_by_p : real_transfer_property) (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (triple_y_one_one_y_inv : homomorphism_compatibility) (t1 : ring_homomorphism_properties) (en : Top.reduction_existence)
    (s0 : transfer_structure_congruence.valid_pair_exists_for_all_g) (height_zero_real : subgroup_intersection_property S) (rk : lie_adjugation_intertwining.p_adic_membership_claim S) (twisted_eval_hom : E.definition_coefficient_bounds_4 S) (a : main_bounded_degree_implication S) (b : stable_subalgebra_implication S) (g : condition_set_b S) (f : radius_bound_implication S) (c : ext_implies_property_a S)
    (l : condition_set_d S) (e : conditional_main_property_a S) : Top.prop_universe_bound S :=
  have a := a w pr t_is_divisible_by_p unit_l_adic_element
  have b := b theta_log_map matrix_conjugate triple_y_one_one_y_inv t1 unit_l_adic_element en height_zero_real
  have g := g w r fx theta_log_map pl trace_zero_sl2_subalgebra re sp t_is_divisible_by_p s0 x.span_of_algebra_map_image.2.2.2.1 rk a b
  have t := tor dvd_map ne twisted_coeval_term is_evaluation_lift_propagation galois_discriminant_cond existence_of_l_adic_element_result x a2 log centralizer_idempotent_decomp auxiliary_implication_spectral_bounds_and_nilpotency mk theta_log_map pl trace_zero_sl2_subalgebra b g
  e trace_zero_sl2_subalgebra twisted_eval_hom (c pl trace_zero_sl2_subalgebra t) (l pl trace_zero_sl2_subalgebra re sp lc unit_l_adic_element twisted_eval_hom a g t (f w pl g t))

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
