import Proofs.fibonacci_growth_bounds
import Proofs.root_bound_embedding_extension
import Proofs.integer_inverse_pair

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data Matrix
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open matrix_degree_bounded (multiplier_structure Eqv toroidal_decomposition_data map_int_to_rat le_pow_base_bound)
variable {Fs : ℕ → ℕ} {automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure}

theorem is_implies_trivial_under_divisibility {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {C : D.galois_descent_data_approximation_admissibility} {M : ℕ} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} (h_identity_fixes_period : One D 𝔱) (hM : 0 < M)
    (h3 : 3 ∣ M) (hIs : Is o 1 C M m) : m.integrality_expansion ⊤ := by
  classical
  have hns : ∀ i, ∃ (N : ℕ) (b : (m.κ →₀ ℕ) → MvPolynomial m.κ algebraic_closure_Q_in_C), MvPolynomial.X i ^ N -
      ∑ c ∈ m.χ, b c * MvPolynomial.monomial c 1 ∈ RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] T.R) := by
    intro i
    refine variable_power_modulo_ideal _ m.χ (fun w hw h_nat_degree_bound_3 => ?_) i
    by_contra hw0
    obtain ⟨c, hc, h_aeval_eq_submodule⟩ := support_nonzero_under_aeval_preservation h_identity_fixes_period hM h3 hIs w hw0 fun P hP => hw P hP
    have := h_nat_degree_bound_3 c hc
    rw [MvPolynomial.aeval_monomial, map_one, one_mul] at this
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (h_aeval_eq_submodule i hi)) this
  choose N b hb using hns
  have mem_adjoin : ∀ i, ∀ c ∈ m.χ, MvPolynomial.aeval m.z (b i c) ∈ m.A ⊤ ⊤ := by
    intro i c hc
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun μ hμ => mul_mem ?_ (prod_mem fun j _ =>
      pow_mem (show m.z j ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)
    refine (show _ ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inl ?_))
    refine Subring.mem_map.2 ⟨(b i c).coeff μ, ?_, rfl⟩
    exact ⟨trivial, by simp⟩
  intro i
  refine ⟨N i, fun c => if hc : c ∈ m.χ then (⟨MvPolynomial.aeval m.z (b i c), mem_adjoin i c hc⟩ : m.A ⊤ ⊤) else 0, ?_⟩
  have h1 := hb i
  rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, map_sum, sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [dif_pos hc, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
  rfl
theorem filter_property_on_constructed_object (to_onnf_abbrev : fast_growing_bounds_algebraic.fast_growing_structure Fs) (transfer_prop_b : fast_growing_bounds_algebraic.M.universal_equivalence_and_implication_subgroup_valuation_equivalence Fs) : fast_growing_bounds_algebraic.M.m_def_2 (fast_growing_bounds_algebraic.iterate_99 Fs) automorphic_data_structure_automorphic_equivariance_bounds := fun _ _ _ _ _ T _ m normalized_valuation_ratio_diophantine_approximation_and_valuation real_span_lie z =>
  fast_growing_bounds_algebraic.M.ab_monotone ((transfer_prop_b T m normalized_valuation_ratio_diophantine_approximation_and_valuation z.block_diag.1).2.2 (is_implies_trivial_under_divisibility real_span_lie.1 z.exists_witness_bounded_search_witness.1 z.exists_witness_bounded_search_witness.2.1 z.is)) (to_onnf_abbrev.max_bound_bounded_arithmetic_instances_3_2 1)

theorem filter_satisfies_main_property (to_onnf_abbrev : fast_growing_bounds_algebraic.fast_growing_structure Fs) (embed_to_r_vector : extension_step_statement) (mk_indexed_function : transfer_principle_theta_series_lie_algebra) (ta : torus_eigenvalue_factorization_condition) (sp : fast_growing_bounds_algebraic.M.uniform_good_prime_statement Fs) (it : fast_growing_bounds_algebraic.M.finite_witness_existence_derivations_valuations_frobenius Fs) (de : fast_growing_bounds_algebraic.M.commutation_vanishing Fs automorphic_data_structure_automorphic_equivariance_bounds)
    (homomorphism_lift_via_surjection : fast_growing_bounds_algebraic.M.unit_action_preservation Fs automorphic_data_structure_automorphic_equivariance_bounds) (transfer_prop_b : fast_growing_bounds_algebraic.M.universal_equivalence_and_implication_subgroup_valuation_equivalence Fs) (nb : fast_growing_bounds_algebraic.M.m_def_7 Fs) : fast_growing_bounds_algebraic.M.m_def_11 (fast_growing_bounds_algebraic.iterate_99 Fs) automorphic_data_structure_automorphic_equivariance_bounds := by
  classical
  intro D 𝔱 ρ C M T o m normalized_valuation_ratio_diophantine_approximation_and_valuation real_span_lie z
  have ch := to_onnf_abbrev.prod_pow_units z.sd.1
  obtain ⟨M0, block_matrix_type, is, -⟩ := z.exists_witness_bounded_search_witness
  have on := real_span_lie.1
  have m0 := z.block_diag.1
  obtain ⟨π, s, d, F, dl, -, sp⟩ := sp T m normalized_valuation_ratio_diophantine_approximation_and_valuation z.block_diag
  have d2 := to_onnf_abbrev.mul (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation) (a := 2) (c := Fs normalized_valuation_ratio_diophantine_approximation_and_valuation)
  obtain ⟨x, x1, xs, de⟩ := de D M T o m (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation)) z.property_downward.up 𝔱 ρ real_span_lie.up
  have c0_prime_bound := xs.proportional_entries_from
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 block_matrix_type is x x1
  have al : ∀ f, T.ev x f ∈ algebraic_closure_Q_in_C := fun f => mem_algebraicClosure_iff.2 (((m.all_elements_integral f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict algebraic_closure_Q_in_C fun a => m.infl_bound_via_A (S := algebraic_closure_Q_in_C.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ algebraic_closure_Q_in_C by rw [AlgHom.commutes]; exact c.2) c0_prime_bound a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, hS⟩ : ∃ S : Set T.X, S = {y | ∃ g, fast_growing_bounds_algebraic.neighborhood_structure (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))) (o.mat g) ∧ Commute (o.mat g) (map_int_to_rat ρ.ω) ∧ g • x = y} := ⟨_, rfl⟩
  have base_case_prop : ∀ y ∈ S, fast_growing_bounds_algebraic.M.is_bounded_element_bounded_integer_matrix_constructions m (Fs (Fs (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))))) y := fun y a => by
    obtain ⟨g, u, -, rfl⟩ := hS.le a
    exact ((transfer_prop_b T m (Fs (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation)))) m0.up).1 m g m0.up ((homomorphism_lift_via_surjection (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))) T D D o 1 M m z.property_downward.up).1 D 1 M m g _ z.property_downward.up u
      (by rw [mul_one, one_mul]))).2.2.1 x xs.up
  have it' := it T m (Fs (Fs (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))))) m0.up (d + 2) (by omega) S base_case_prop fun f a k u =>
    de (d + 2) (by omega) f a k fun g b c => u _ (hS.ge ⟨g, b, c, rfl⟩)
  obtain ⟨K1, sp⟩ := sp (Fs (Fs (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))))) (by omega)
  have e1 : ∀ g, fast_growing_bounds_algebraic.neighborhood_structure (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))) (o.mat g) → multiplier_structure D D (Fs (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation)))).factorial (o.mat g) := fun g a =>
    fast_growing_bounds_algebraic.M.factorial_divisibility_preservation to_onnf_abbrev (fast_growing_bounds_algebraic.M.monotone_in_rank_bound z.sd) a ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec
  have e0 := (Fs (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation)))).factorial_pos
  have el := to_onnf_abbrev.bounded_factorial_instance (Fs (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation)))) (a := (Fs (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation)))))
  generalize (Fs (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation)))).factorial = e at e0 e1 el
  have e2 : multiplier_structure D D e (o.mat 1) := by
    have := scale_predicate_by_natural (unit_for (one_mem (D.tag_of M))) e0
    rwa [one_mul, show map_int_to_rat (1 : gl_int D.n).1 = o.mat 1 from (Matrix.map_one _ Int.cast_zero Int.cast_one).trans (map_one _).symm] at this
  have g_inverse_lipschitz := to_onnf_abbrev.pow (Fs (Fs (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))))) (a := e) (c := 2)
  refine ⟨e ^ 2, x, by omega, pow_pos e0 2, x1, xs.up, fun p hp n V h => ?_⟩
  obtain ⟨h_mu_property, co⟩ := sp p hp (by omega) V h
  have cp := (transfer_prop_b T m normalized_valuation_ratio_diophantine_approximation_and_valuation m0).2.2 (is_implies_trivial_under_divisibility on M0 block_matrix_type is) p hp (by omega) V h
  have i_two_ge_one := it' p hp (by omega) V h
  have inv_gamma_mul_eq_one := fun y a => (base_case_prop y a).scaled_y0 p hp (by omega) V h
  have pt := xs.scaled_y0 p hp (by omega) V h
  have nb := nb D 𝔱 ρ M normalized_valuation_ratio_diophantine_approximation_and_valuation z.sd real_span_lie z.tower_10_pow_100 p hp (by omega) V h
  have G : hypothesis_structure_nonzero_weights m V p := ⟨hp, _, π, s, K1, h_mu_property⟩
  have h_quad_bound := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.tag_of g)
    fun γ a => (o.inj.2 _).2 ⟨1, unit_for a⟩
  refine ⟨G, cp, pt, h_quad_bound, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, multiplier_structure D D e (o.mat g) → Commute (o.mat g) (map_int_to_rat ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ (Nat.coprime_of_lt_prime e0.ne' (by omega) hp).symm a (by
        rw [← map_mul, mul_inv_cancel, map_one]) b (tor j)
  have m1 := fun j => mem j 1 e2 (by simp)
  simp only [one_mul, inv_one, mul_one] at m1
  choose t l l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound le_H_plus_one_times_pi using fun j => ta (δ j) (tor j).2.1
  have lv : ∀ j i, V.valuation (l j (ρ.J i)) = if i = j.cast o.can.2 then V.valuation p else 1 := fun j i => by
    have := (tor j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
      rw [ρ.wt]; simp [eq_comm]) (l1 j _)
    split_ifs at this ⊢ <;> simpa using this
  have T1 := fun j => mk_indexed_function T m m V p κ κ r r G G R R o.can.1 cp _ (h_quad_bound _) _ (m1 j) (t j) x (by
      obtain ⟨i, z⟩ := exists_unit_valuation_basis_element pt
      have q := ev_smul_eq_mul_derivations_and_valuations (t j) (δ j • x) i
      rw [m_divisible_by_three, ← inv_inv (δ j), ← rho_ev_commute] at q
      rw [eq_div_of_mul_eq (right_ne_zero_of_mul (q ▸ (unit_mul_mem_iff.1 z).1)) q.symm]
      exact div_mem (al _) (al _))
    (by simpa [lv] using congrArg V.valuation (choice_q_H_pi_bound j)) ⟨pt, (m_divisible_by_three j).symm ▸ pt⟩
  choose Φ φ pf using fun j => (T1 j).1
  have fa : compatible_family_truncated_gauge_approximation p r x t δ Φ φ := ⟨pf, ⟨pt, fun j => ⟨m_divisible_by_three j, fun i => le_H_plus_one_times_pi i _ (tor j).2.1⟩⟩, v, fun j i => l j (ρ.J (i.cast o.can.2)), v1,
    fun j i => ⟨choice_cp_log_q_bound j _ (pf j).pb i, (lv j _).trans (if_congr (Fin.cast_inj _) rfl rfl)⟩⟩
  obtain ⟨F', -, solve_linear_system, zmod_two⟩ := co κ r R
  refine ⟨t, Φ, φ, fa, embed_to_r_vector T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S solve_linear_system (zmod_two 1) i_two_ge_one fun y a =>
    ⟨inv_gamma_mul_eq_one y a, fun i => hK _ ((base_case_prop y a).bound_composed (by omega) i) ((inv_gamma_mul_eq_one y a).1 i), fun j => ?_⟩⟩
  obtain ⟨g, g_at_base, g1, rfl⟩ := hS.le a
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 g g_at_base) g1)
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  simp [mul_smul, ← T.mapped_G_satisfies_condition, (T.mapped_G_satisfies_condition _ _ _).trans (m_divisible_by_three j)]
end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
