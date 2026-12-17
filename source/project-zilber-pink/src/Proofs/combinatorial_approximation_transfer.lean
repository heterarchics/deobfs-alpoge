import Proofs.power_series_coefficients
set_option autoImplicit false
set_option pp.maxSteps 25
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.general_block_matrix
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : separating_model_data m} {τ : root_system_parameters T}

theorem combinatorial_result_from_approximation_transfer (u0 : upper_sub) (diag_weight_shift : axiom_set_for_main_theorem) (approx_norm : cross_sum_definition) (sub : rank_preserving_integrality) (agreement_and_evaluation_property_holds_valuation_bound_substitution : compatibility_of_orbit_translations) (coefficient_integrality_and_semilinear_holds : coefficient_integrality_and_semilinear) (integral_basis_decomposition_holds_valuation_bound_substitution : integral_basis_decomposition_valuation_frobenius_approximation) (new : global_solution_property) : approximation_with_valuation_bound_valuation_frobenius_approximation := by
  intro T m V p G s g Φ x I τ A π S₀ commutator_x mp x1 dt o le pair_relation_preserves_integrality pi hS
  obtain ⟨⟨c, submonoid_element_is_nonsingular⟩, ⟨pb, fx⟩, fr⟩ := commutator_x
  obtain ⟨γ, g1, g2⟩ := indicator_nnreal_module_map_teichmuller diag_weight_shift T
  obtain ⟨k, hk, n⟩ := evaluation_nonzero_on_character c
  obtain ⟨lt, pi_ne_zero_3, h_valuation_lt_one⟩ := valuation_conditions_from_pi_pow G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have ex : ∀ f, T.ev x (Φ f) = T.ev x f := fun f => by rw [pb, fx]
  have countable_alg_closed := (coefficient_integrality_and_semilinear_holds T m V p G x I τ c).1 submonoid_element_is_nonsingular
  obtain ⟨S, hs⟩ : ∃ S : Subring ℂ, ∀ a, a ∈ S ↔ a ∈ V ∧ a ∈ algebraic_closure_Q_in_C := ⟨V.toSubring ⊓ algebraic_closure_Q_in_C.toSubfield.toSubring, fun _ => Iff.rfl⟩
  obtain ⟨l, -, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := block_extract_lower_right (S := S) (a := (Fin.cons 0 .X : Fin (T.n + 1) → MvPowerSeries (Fin T.n) ℂ))
    (Fin.cases (map_zero _) constantCoeff_X) (Fin.cases (zero_mem _) variable_in_power_series_subring)
  obtain ⟨τ', hτ⟩ : ∃ τ' : T.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries (Fin T.n) ℂ, ∀ f, τ' f = l (τ f) := ⟨l.comp τ, fun _ => rfl⟩
  have t0 : τ' (m.z (I 0)) = 1 := by rw [hτ, c.2.2.2, m_divisible_by_three, x1, map_one]; exact add_zero _
  have tb : ∀ b : Fin T.n, τ' (m.z (I b.succ)) = C (T.ev x (m.z (I b.succ))) + .X b := fun b => by rw [hτ, c.2.2.2, m_divisible_by_three]; rfl
  have complex_analytic_bound : ∀ f, constantCoeff (τ' f) = T.ev x f := fun f => by rw [hτ, l1, c.2.2.1]
  have h_flat_case_cond : ∀ {f}, lifting_data_pade_approximation_main V (τ f) → τ' f ∈ all_germs_degenerate S _ := fun {f} h => hτ f ▸ choice_q_H_pi_bound _ (mem_power_series_subring_iff_coeff_power_series_subring_valuation.2 fun a => (hs _).2 ⟨h a, countable_alg_closed f a⟩)
  have t1 : ∀ (b : Fin T.n) f, coeff (.single b 1) (τ' f) = coeff (.single b.succ 1) (τ f) := fun b f => by
    have : coeff (.single b 1) (τ' f) = ∑ b', coeff (.single b' 1) (τ f) * coeff (.single b 1) (τ' (m.z (I b'))) :=
      prime_span_is_prime u0 G c (.mk' (fun f => coeff (.single b 1) (τ' f)) fun f g => by simp only [map_add]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, map_mul, coordinate_in_W_one, complex_analytic_bound]) (fun a => by simp only [AddMonoidHom.mk'_apply, alg_hom_maps_constant_to_C, coeff_single_one_of_C_is_zero]) f
    rw [this, Fin.sum_univ_succ, t0, ← map_one C, coeff_single_one_of_C_is_zero]
    simp [tb, coeff_single_one_of_C_is_zero, coeff_single_one_of_X]
  obtain ⟨h', h1, h2⟩ := unit_in_power_series_subring (h_flat_case_cond (fr (I 0)).1) (by rw [complex_analytic_bound, ex, x1])
  have h3 : constantCoeff h' = 1 := by simpa only [map_mul, complex_analytic_bound, ex, x1, one_mul, map_one] using congrArg constantCoeff h2
  have hψ : ∀ b : Fin T.n, ∃ ψ ∈ all_germs_degenerate S (Fin T.n), MvPowerSeries.X b ^ p + p • ψ =
      τ' (Φ (m.z (I b.succ))) * h' - C (T.ev x (m.z (I b.succ))) := fun b => by
    obtain ⟨N, n1, shift_two⟩ : ∃ N ∈ all_germs_degenerate S (Fin T.n), p * N = τ' (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) :=
      ⟨l (τ (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) * C (p : ℂ)⁻¹), choice_q_H_pi_bound _ (mem_power_series_subring_iff_coeff_power_series_subring_valuation.2 fun a => (hs _).2 (by
        rw [coeff_mul_C, ← div_eq_mul_inv]; exact ⟨mp _ _ a, div_mem (countable_alg_closed _ a) (natCast_mem _ p)⟩)), by
        rw [hτ, ← map_natCast l, ← map_mul, mul_left_comm, ← map_natCast C, ← map_mul, mul_inv_cancel₀ p0, map_one, mul_one]⟩
    have degree_triple := congrArg (fun F => (C (constantCoeff F) : MvPowerSeries (Fin T.n) ℂ)) shift_two
    simp only [map_mul, map_sub, map_pow, map_natCast, complex_analytic_bound, ex, x1, map_one] at degree_triple
    simp only [map_mul, map_sub, map_pow, t0, tb] at shift_two
    have a1 : C (T.ev x (m.z (I b.succ))) ∈ all_germs_degenerate S (Fin T.n) := constant_in_power_series_subring ((hs _).2 ⟨c.1.1 _, submonoid_element_is_nonsingular _⟩)
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq G.1 (⟨_, a1⟩ : all_germs_degenerate S (Fin T.n)) ⟨_, variable_in_power_series_subring b⟩
    replace hr : (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p = C (T.ev x (m.z (I b.succ))) ^ p + MvPowerSeries.X b ^ p +
      (p : MvPowerSeries (Fin T.n) ℂ) * C (T.ev x (m.z (I b.succ))) * MvPowerSeries.X b * r.1 := congrArg Subtype.val hr
    refine ⟨_, add_mem (sub_mem (mul_mem n1 h1) (constant_in_power_series_subring (a := constantCoeff N) (mem_power_series_subring_iff_coeff_power_series_subring_valuation.1 n1 0))) (mul_mem (mul_mem a1 (variable_in_power_series_subring b)) r.2), ?_⟩
    rw [nsmul_eq_mul]
    linear_combination h' * shift_two - degree_triple - (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p * h2 - hr
  choose ψ q_bracket_bound pm_identity using hψ
  have ev_negation_identity : ∀ b, constantCoeff (MvPowerSeries.X b ^ p + p • ψ b) = 0 := fun b => by
    simp only [pm_identity, map_sub, map_mul, complex_analytic_bound, ex, h3, constantCoeff_C, mul_one, sub_self]
  have four_arg_typed_product : ∀ b d, coeff (.single d 1) (ψ b) = ((p : ℂ)⁻¹ • good_dim x I τ Φ) b d := fun b d => by
    have a := congrArg (coeff (.single d 1)) (pm_identity b)
    have a' := congrArg (coeff (.single d 1)) h2
    rw [map_add, coeff_X_pow, if_neg (fun e => G.1.one_lt.ne (by simpa using congrArg Finsupp.degree e)), map_nsmul, map_sub,
      coeff_single_one_of_C_is_zero, coordinate_in_W_one, complex_analytic_bound, ex, h3, t1, nsmul_eq_mul] at a
    rw [coordinate_in_W_one, complex_analytic_bound, ex, x1, h3, t1, ← map_one C, coeff_single_one_of_C_is_zero] at a'
    refine (eq_inv_mul_iff_mul_eq₀ p0).2 ?_
    rw [good_dim, of_apply]
    linear_combination a + T.ev x (m.z (I b.succ)) * a'
  obtain ⟨ε, e1, e2, g_inverse_lipschitz⟩ := new V p T.n π ψ S₀ (all_germs_degenerate S _) G.1 lt pi (fun F => mem_power_series_subring_iff_coeff_power_series_subring_valuation.trans ((forall_congr' fun a => hs _).trans forall_and))
    (fun b => ⟨q_bracket_bound b, by simpa [G.1.ne_zero] using ev_negation_identity b, (hS b).1, (hS b).2.1, by simp only [four_arg_typed_product]; exact (hS b).2.2⟩)
    (by simp only [four_arg_typed_product]; exact dt)
  have A_j_is_valid_bound : ∀ f ∈ T.span_implies A, ∃ j : ℕ, p ^ j * f ∈ m.B V A := fun f h => ((approx_norm T m V p G).2.1 f).1.imp fun j i =>
    Subring.subset_closure ⟨fun a k => by rw [map_mul, map_pow, map_natCast, h a k], i⟩
  obtain ⟨a, ha⟩ : ∃ a : T.R →ₐ[algebraic_closure_Q_in_C] ℂ, ∀ f h, a f = ε ⟨τ' f, h⟩ := by
    obtain ⟨a, ha⟩ := ring_hom_extension_with_unit_condition ((all_germs_degenerate S _).comap τ'.toRingHom) (ε.comp (τ'.toRingHom.restrict _ _ fun _ h => h)) (p := p)
      (map_natCast (algebraMap algebraic_closure_Q_in_C T.R) p ▸ (Nat.cast_ne_zero.2 G.1.ne_zero : (p : algebraic_closure_Q_in_C) ≠ 0).isUnit.map _) p0 fun f =>
        ((approx_norm T m V p G).2.1 f).1.imp fun j i => i.map_of_comp_eq (Subring.inclusion fun f h => h_flat_case_cond (pair_relation_preserves_integrality f (z_in_gamma_invariant le h)))
          (RingHom.id _) rfl
    refine ⟨⟨a, fun d => ?_⟩, fun f h => ha ⟨f, h⟩⟩
    obtain ⟨j, hj⟩ := A_j_is_valid_bound _ fun a _ => (T.ρ a).commutes d
    have := (ha ⟨_, h_flat_case_cond (pair_relation_preserves_integrality _ hj)⟩).trans (e1 _ (p ^ j * d.1) (show τ' (p ^ j * algebraMap algebraic_closure_Q_in_C T.R d) = _ by
      simp only [map_mul, map_pow, map_natCast, alg_hom_maps_constant_to_C]))
    simp only [map_mul, map_pow, map_natCast] at this
    exact mul_left_cancel₀ (pow_ne_zero j p0) this
  obtain ⟨L, h_zero_smul, L1, L2, pade_approximation_main⟩ := block_extract_lower_right ev_negation_identity fun b => add_mem (pow_mem (variable_in_power_series_subring b) p) (nsmul_mem (q_bracket_bound b) p)
  have sc : ∀ {B : Type} [CommRing B] [Algebra algebraic_closure_Q_in_C B] (b : T.R →ₐ[algebraic_closure_Q_in_C] B) (t : B) j u, T.cyclic_vector_property_cartan_subalgebra_spectral j u →
      (Polynomial.aevalTower b t).comp γ u = b u * t ^ j := fun b t j u d =>
    (congrArg (Polynomial.aevalTower b t) (g2 j u d)).trans (Polynomial.eval₂_monomial _ _)
  have key : ∀ j u, T.cyclic_vector_property_cartan_subalgebra_spectral j u → τ' (Φ u) * h' ^ j = L (τ' u) := fun j u d => by
    refine (sc (τ'.comp Φ.toAlgHom) h' j u d).symm.trans ((sub T m V p G k hk x I τ n c.2.2 _ _ (fun f => ?_) u).trans
      (Eq.trans ?_ (sub T m V p G k hk x I τ n c.2.2 _ (L.comp τ') (fun f => (L1 _).trans (complex_analytic_bound f)) u).symm))
    · exact (Polynomial.hom_eval₂ (γ f) _ constantCoeff h').trans ((congrArg₂ (fun a b => (γ f).eval₂ a b)
        (RingHom.ext fun f => (complex_analytic_bound _).trans (ex f)) h3).trans (g1 f x))
    · refine congrArg (subst · (τ u)) (funext fun b => congrArg (· - _) ((sc _ _ 1 _ (m.integer_matrix_one _)).trans ?_))
      show τ' (Φ _) * h' ^ 1 = L (τ' _)
      refine Fin.cases ?_ (fun b => ?_) b
      · rw [t0, map_one, pow_one, h2]
      · rw [tb, pade_approximation_main, pm_identity, pow_one, add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, t = ε ⟨h', h1⟩ := ⟨_, rfl⟩
  have a1_2 : ∀ j, ∀ u ∈ m.B V A, T.cyclic_vector_property_cartan_subalgebra_spectral j u → a (Φ u) * t ^ j = T.ev x u := fun j u b d => by
    have mem : τ' (Φ u) ∈ all_germs_degenerate S _ := by
      rw [← mul_one (τ' _), ← one_pow j, ← h2, mul_pow, mul_left_comm, key j u d]
      exact mul_mem (pow_mem (h_flat_case_cond (fr _).1) j) (L2 _ (h_flat_case_cond (pair_relation_preserves_integrality u b)))
    rw [ha _ mem, ht, ← map_pow ε, ← map_mul ε, ← complex_analytic_bound]
    exact e2 _ ⟨_, h_flat_case_cond (pair_relation_preserves_integrality u b)⟩ ((key j u d).trans (h_zero_smul _))
  have val_D_L := fun i => a1_2 1 _ (z_in_gamma_invariant le (one_point_measure_def m V i).2) (m.integer_matrix_one i)
  have h_t_nonneg : t ≠ 0 := fun z => by
    have := (val_D_L (I 0)).trans x1
    rw [z, pow_one, mul_zero] at this
    exact zero_ne_one this
  have diagonal_torus_element_root_group_frobenius : t ∈ algebraic_closure_Q_in_C := by
    have := secondary_result approx_norm G ((Polynomial.aevalTower (a.comp Φ.toAlgHom) t).comp γ) (fun i => Set.mem_of_eq_of_mem
      ((sc _ _ 1 _ (m.integer_matrix_one i)).trans (val_D_L i)) (submonoid_element_is_nonsingular i)) (Φ.symm (m.z (I 0)))
    rwa [sc _ _ 1 _ (degree_preservation_under_phi (s := s⁻¹) (g := g⁻¹) (fun y f => by
      rw [← Φ.apply_symm_apply f, pb, T.mapped_G_satisfies_condition, smul_inv_smul, smul_inv_smul, Φ.symm_apply_apply]) (m.integer_matrix_one _)), show a.comp Φ.toAlgHom
        (Φ.symm _) = 1 from (congrArg a (Φ.apply_symm_apply _)).trans ((ha _ (t0 ▸ one_mem _)).trans (e1 _ 1
          (t0.trans (map_one C).symm))), one_mul, pow_one] at this
  have val_in_ring_of_int : ∀ f, a f ∈ algebraic_closure_Q_in_C := fun f => Φ.apply_symm_apply f ▸ secondary_result approx_norm G (a.comp Φ.toAlgHom) (fun i => Set.mem_of_eq_of_mem
    (eq_div_of_mul_eq (pow_ne_zero 1 h_t_nonneg) (val_D_L i)) (div_mem (submonoid_element_is_nonsingular i) (pow_mem diagonal_torus_element_root_group_frobenius 1))) (Φ.symm f)
  have modular_form_norm_estimates : ∀ f, lifting_data_pade_approximation_main V (τ f) → V.valuation ((a f - T.ev x f) / π - ∑ d : Fin T.n, coeff (.single d.succ 1) (τ f) * S₀ d) < 1 :=
    fun f h => by simpa only [← ha, complex_analytic_bound, t1] using g_inverse_lipschitz ⟨_, h_flat_case_cond h⟩ (ha f _ ▸ val_in_ring_of_int f)
  obtain ⟨y, hy⟩ := (agreement_and_evaluation_property_holds_valuation_bound_substitution T m _ ((T.up A o).2.1 _ ((T.up A o).2.2 g⁻¹))).2 a (c.1.2.imp fun d e => ⟨e.1, fun z => by
    have i := pair_relation_preserves_integrality (m.monomial_two_var d) (z_in_gamma_invariant le (prod_mem fun i _ => pow_mem (one_point_measure_def m V i).2 _))
    have := strong_pred_mul_left h_valuation_lt_one (add_mem (mem_V_of_valuation_lt_one (modular_form_norm_estimates _ i)) (sum_mem fun d (_ : d ∈ Finset.univ) => mul_mem (i (.single d.succ 1)) (hS d).1))
    rw [sub_add_cancel, mul_div_cancel₀ _ pi_ne_zero_3, z, zero_sub, Valuation.map_neg] at this
    exact this.ne e.2⟩)
  have one_le_y_x : ∀ f ∈ T.span_implies A, T.ev y f = a f := fun f h => (hy f fun b k => h b k.1).symm
  have alternating_form := fun f => ((integral_basis_decomposition_holds_valuation_bound_substitution T m V p G).2 A f).1.1
  refine ⟨y, (m.sep A o le x ((Units.mk0 t h_t_nonneg * s) • g • y) fun f h => ?_).imp fun b e => ⟨e.1, _, e.2⟩,
    fun i => one_le_y_x _ (alternating_form _ (z_in_gamma_invariant le (one_point_measure_def m V i).2)).1 ▸ val_in_ring_of_int _, fun f h i => one_le_y_x f h ▸ modular_form_norm_estimates f i⟩
  obtain ⟨j, hj⟩ := A_j_is_valid_bound f h
  obtain ⟨N, u, u1, double_submodule_via_product⟩ := ((integral_basis_decomposition_holds_valuation_bound_substitution T m V p G).2 A _).2 hj
  have : T.ev ((Units.mk0 t h_t_nonneg * s) • g • y) (p ^ j * f) = T.ev x (p ^ j * f) := by
    rw [double_submodule_via_product, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, ← a1_2 i _ (u1 i).2 (u1 i).1, mul_comm, hy _ (by
      rintro _ ⟨-, b, k, rfl⟩
      exact fixes_f_under_conj diag_weight_shift pb (by simpa [mul_assoc] using (alternating_form _ (u1 i).2).1 b k)), pb]
    exact (u1 i).1 _ _
  simp only [map_mul, map_pow, map_natCast] at this
  exact mul_left_cancel₀ (pow_ne_zero j p0) this

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.general_block_matrix
