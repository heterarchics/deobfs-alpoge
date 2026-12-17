import Proofs.fibonacci_growth_bounds
import Proofs.filtration_conjugation_approx

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.combined_bound_conditions
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate map_int_to_rat le_pow_base_bound transpose_2 tower_10_pow_100)
open transfer_structure_congruence (congruent_mod_N_iff_map_zmod congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class zero_ring_subsingleton)
open filtration_structure_module_map_teichmuller_2.K (set_antitone_in_M)
variable {D : data_bundle_almost_complex_lattice_automorphic} {n M N Q R p j : ℕ} {γ β : gl_int D.n} {v : transcendental_witness p} {V : ValuationSubring ℂ} {U U' : sq_matrix D.n ℤ}
theorem commutator_entry_filter {b k : ℕ} {z : sq_matrix D.n ℂ} {a : Fin k → ℂ} {Y : Fin k → sq_matrix D.n ℤ} (ha : ∀ i, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry b (a i))
    (hY : ∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) (he : z = ∑ i, a i • le_pow_base_bound (map_int_to_rat (Y i))) :
    fast_growing_bounds_algebraic.Ab b fun _ V => ∀ N (U : sq_matrix D.n ℤ), main_hypothesis_structure_hypothesis_chains_and_bounded_existence N U → ∀ i j, (to_rat_alg_hom (int_to_rat_matrix_ring_hom U) * z - z * to_rat_alg_hom (int_to_rat_matrix_ring_hom U) : sq_matrix D.n ℂ) i j ∈ p_adic_valuation_bound_spectral_decomposition_core V N := by
  replace he : z = ∑ t, a t • to_rat_alg_hom (int_to_rat_matrix_ring_hom (Y t)) := he
  refine fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.finite_intersection_preserves_property fun t => fast_growing_bounds_algebraic.M.ab_membership_in_valuations (ha t)) fun p V _ _ h N U c i j => ?_
  rw [he, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact frechet_deriv_mul (h t) (congruent_iff_valuation_diff (c _ (hY t)) i j)
theorem bounded_constant_existence {ℱ : ℕ → ℕ} (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (en : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation ℱ) {R : ℕ} (s₀ : fast_growing_bounds_algebraic.bounded_integral_element_bounded_integrality D R) :
    fast_growing_bounds_algebraic.Ab (ℱ R) fun _ V => ∀ N (U : sq_matrix D.n ℤ), main_hypothesis_structure_hypothesis_chains_and_bounded_existence N U → main_structure_valuation_subgroup_factorization V N U := by
  obtain ⟨e, i_e_anticommutation, -, -⟩ := term_soudpy D
  have ce := (galois_descent_framework.adjoint_action_invariant_subspace.e_is i_e_anticommutation).map Complex.ofRealHom
  obtain ⟨al, k₀, a₀, Y₀, ha₀, h_trace_mem, he₀⟩ := en D R e s₀ i_e_anticommutation
  replace he₀ : e.map Complex.ofRealHom = ∑ i, a₀ i • le_pow_base_bound (map_int_to_rat (Y₀ i)) := he₀
  refine fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (commutator_entry_filter ha₀ h_trace_mem he₀) (fast_growing_bounds_algebraic.M.finite_intersection_preserves_property fun q : _ × _ => fast_growing_bounds_algebraic.M.ab_membership_in_valuations (c := e.map Complex.ofRealHom q.1 q.2) (al q.1 q.2)))
    fun p V _ _ ⟨a, b⟩ N U c x witt_index_inl derivation_vanishes_on_k0 => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.ad_trivial_kernel D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ unit_conjugate (e.col k)) (g := 0) ?_ i
    rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, ← mulVec_single_one]
    have := (i_e_anticommutation.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact derivation_vanishes_on_k0 y h
    | zero => rw [show unit_conjugate (0 : vec_2 D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
    | add s t _ _ h h' => rw [show unit_conjugate (s + t) = unit_conjugate s + unit_conjugate t from funext fun _ => Complex.ofReal_add _ _, L.ad_additive_adjoint_structure_constants, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show unit_conjugate (s • t) = (s : ℂ) • unit_conjugate t from funext fun _ => Complex.ofReal_mul _ _, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, h, smul_zero])
  have coordinate_condition_implies_unit_variable := matrix_vec_mul_preserves_V (int_matrix_cast_to_complex_in_V U) witt_index_inl
  refine ⟨to_rat_alg_hom (int_to_rat_matrix_ring_hom U) *ᵥ x - e.map Complex.ofRealHom *ᵥ to_rat_alg_hom (int_to_rat_matrix_ring_hom U) *ᵥ x, fun i => sub_mem (coordinate_condition_implies_unit_variable i) (matrix_vec_mul_preserves_V (fun i k => b (i, k)) coordinate_condition_implies_unit_variable i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), data_bundle_almost_complex_lattice_automorphic.embed_right_real, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ unit_conjugate y = unit_conjugate y from
      (L.mat_vec_mul_commutes_real_embedding e y).symm.trans (congrArg unit_conjugate (i_e_anticommutation.1 y h)), sub_self]
  · have := neg_mem (matrix_vec_mul_V_entries_scaled_module (a N U c) witt_index_inl i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (to_rat_alg_hom (int_to_rat_matrix_ring_hom U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem main_filtration_result_filtration_conjugation_approximation {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (h_mu_property : axiom_set_for_main_theorem) (en : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation ℱ) (theta_log_map : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) : fast_growing_bounds_algebraic.M.m_def_9 (fast_growing_bounds_algebraic.iterate_99 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, block_matrix_type, is, _, _⟩ := z₀.exists_witness_bounded_search_witness
  have := isomorphism_property_F.prod_pow_units z₀.sd.1
  refine fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (bounded_constant_existence term_soudpy en z₀.sd) (theta_log_map D C M T o m R z₀).2.1) fun p V hp _ ⟨cm, theta_log_map⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', lambda_slope, -⟩ := theta_log_map lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ y y' u k).1
  have triangular_action_conditions := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have Q_nonneg_diagonal : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 triangular_action_conditions
  have pair_relation_def := Nat.mul_pos M0 Q_nonneg_diagonal
  have wronskian_growth_bound : ∀ {σ y y' u} R, C.is_Galois_equivariant_pair σ y y' u → 0 < R → p ^ j ∣ R → main_structure_valuation_subgroup_factorization V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => approx_cong_of_dvd d (poly_size_bound D C _ _ _ _ k z c R r)
  have period_domain_implies_product_expansion := fun {γ β g g' f} => mem_open_map_mul (γ := γ) (β := β) (g := g) (g' := g') (f := f) h_mu_property is M0 block_matrix_type k a Q_nonneg_diagonal
    (fun g γ h e => (l g).2 ⟨γ, congruence_subset h, e⟩) lambda_slope.2.1
  have fx : ∀ f, Ψ f ∈ T.span_implies A ↔ f ∈ T.span_implies A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (indicator_nnreal_module_map_teichmuller is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (indicator_nnreal_module_map_teichmuller is).1 hg'
    obtain ⟨β, hβ, c⟩ := existence_conjugate_mod_R k pair_relation_def block_matrix_type (Dvd.intro _ rfl) hγ
    obtain ⟨b, prime_bound⟩ := surjectivity_onto_congruence o hβ
    have f_preserves_bound := mul_mem (inv_mem hg') ((indicator_nnreal_module_map_teichmuller is).2 ⟨β, hβ, prime_bound⟩)
    obtain ⟨s, sc_from_ack_two, w⟩ := inst_mem_setOf (g := g'⁻¹ * b) lambda_slope.1 lambda_slope.2.1 (fun f r => by
      obtain ⟨f, rfl⟩ := Ψ.surjective f
      replace r := (fx f).1 r
      rw [rho_mul_graded_algebra_evaluation_complex, ← period_domain_implies_product_expansion hγ hβ e prime_bound c r fun s a => by
        rw [← rho_mul_graded_algebra_evaluation_complex, show s * g = g * (g⁻¹ * s * g) by group, rho_mul_graded_algebra_evaluation_complex, r (g⁻¹ * s * g) (lambda_slope.2.2.conj_mem' ⟨s, lambda_slope.2.1 a⟩ a ⟨g, hg⟩)],
        h f r, ← rho_mul_graded_algebra_evaluation_complex, inv_mul_cancel, map_one]; rfl) (o.sec y)
    obtain rfl := inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem (lambda_slope.2.1 sc_from_ack_two)) f_preserves_bound) (o.sec y) 1 (by rw [mul_smul, w, inv_smul_smul, one_smul]))
    obtain ⟨t, rfl⟩ : ∃ t, β = γ' * t := ⟨γ'⁻¹ * β, by group⟩
    replace sc_from_ack_two := (membership_equiv_congruence_level (γ := t) l (by rw [map_mul, prime_bound, hom_of_inverse_matrix, e', ← hom_of_inverse_matrix, ← map_mul, inv_mul_cancel_left])).1 sc_from_ack_two
    have d : N * p ^ j ∣ M * (M * N * p ^ j) := ⟨M * M, by ring⟩
    have co := (wf.galois_equivariant_pair_implies_approx_sequence _ _ pair_relation_def d).1
    replace c := relation_M_transitive (approx_cong_mul co congruent_mod_N_refl) (relation_M_transitive (approx_cong_of_dvd d c) (approx_cong_mul congruent_mod_N_refl (relation_M_symmetric co)))
    rw [e, e', show map_int_to_rat _ * parameterized_level_map γ = int_to_rat_matrix_ring_hom _ from (map_mul int_to_rat_matrix_ring_hom _ _).symm, show parameterized_level_map γ' * map_int_to_rat _ = int_to_rat_matrix_ring_hom _ from (map_mul int_to_rat_matrix_ring_hom _ _).symm]
    refine ⟨?_, approximation_relation_transitive (congruent_int_matrices_satisfy_relation (approx_cong_of_dvd (Dvd.intro_left _ rfl) c)) (approximation_preserved_under_scaling (wronskian_growth_bound _ k triangular_action_conditions (Dvd.intro_left _ rfl)) γ'.1 sc_from_ack_two.2)⟩
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using relation_M_transitive (approx_cong_of_dvd (Dvd.intro _ rfl) c) (approx_cong_mul (approx_cong_mul (congruent_mod_N_refl (A := γ'.1))
      (approx_cong_of_dvd (Dvd.intro_left _ rfl) (unit_in_set_implies_coprime sc_from_ack_two.1))) congruent_mod_N_refl)
    exact ⟨0, of Z, Matrix.ext fun s t => by simpa using congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds s t)⟩
  · obtain ⟨γ, hγ, e⟩ := (l g).1 h
    obtain ⟨A₁, o₁, f₁⟩ := T.cocycle_ray_open f
    obtain ⟨A₂, o₂, f₂⟩ := T.cocycle_ray_open (T.ρ g f)
    obtain ⟨Q, q, hQ⟩ := (o.op _).1 ((T.up _ m.op.1).2.1 _ ((T.up _ o₁).2.1 _ o₂))
    have q' := Nat.mul_pos q Q_nonneg_diagonal
    have d : M * N * p ^ j ∣ M * (Q * (M * N * p ^ j)) := ⟨M * Q, by ring⟩
    have hM := set_antitone_in_M (Dvd.intro _ rfl) hγ.1
    obtain ⟨β, hβ, c⟩ := existence_conjugate_mod_R k (Nat.mul_pos M0 q') block_matrix_type (Dvd.intro _ rfl) hM
    obtain ⟨b, prime_bound⟩ := surjectivity_onto_congruence o hβ
    exact Ψ.injective ((mem_open_map_mul h_mu_property is M0 block_matrix_type k a q' (fun g γ h => hQ g γ (set_antitone_in_M (Dvd.intro _ rfl) h)) inf_le_left hM hβ e prime_bound c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, membership_transfer_mod_N d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (wronskian_growth_bound _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, prime_bound⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := set_antitone_in_M (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := existence_conjugate_mod_R k' pair_relation_def block_matrix_type (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := surjectivity_onto_congruence o hγ
    have := r g ((l g).2 ⟨γ, membership_transfer_mod_N (Dvd.intro_left _ rfl) (wf.inv _ pair_relation_def).1 c (wronskian_growth_bound _ k pair_relation_def ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← period_domain_implies_product_expansion hγ hM eg e (conjugation_mod_N_symmetric (wf.inv _ pair_relation_def).1 (wf.inv _ pair_relation_def).2 c) r (this.symm ▸ r), this]
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.combined_bound_conditions
