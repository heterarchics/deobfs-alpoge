import Proofs.anticommutator_relations

noncomputable section

open Complex
open scoped ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.dvr_uniformizer_order

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)

theorem G_real_part_formula (w : E n) : G.term_inv w = (1 / 2 : ℂ) • (G.i w + (-I) • G.i (I • w)) := by
  rw [clifford_module_structure.term_inv, neg_smul, ← sub_eq_add_neg]

theorem eq_eval (j : Fin n) (w : E n) : eval_composed_with_w_is_zero j w = w j := rfl
theorem is_complex_conjugate (ξ : E n →L[ℝ] ℂ) (w : E n) : conjugate_clm ξ w = starRingEnd ℂ (ξ w) := rfl
theorem complex_conj_involutive (ξ : E n →L[ℝ] ℂ) : conjugate_clm (conjugate_clm ξ) = ξ := by
  apply ContinuousLinearMap.ext
  intro w
  rw [is_complex_conjugate, is_complex_conjugate, Complex.conj_conj]

theorem pi_single_eq_x (j k : Fin n) : (Pi.single k 1 : E n) j = matrix_det_factorization j k := by
  rw [Pi.single_apply, matrix_det_factorization]

theorem self_adjoint (j k : Fin n) : starRingEnd ℂ (matrix_det_factorization j k) = matrix_det_factorization j k := by
  unfold matrix_det_factorization
  split_ifs <;> simp

theorem eval_shift_hom [FiniteDimensional ℂ V] (hD : clifford_module_axioms) : dual_anticommuting_system G.a G.b G.a' G.b' := by
  have h := (hD n V G).1
  have hI : I * I = -1 := I_mul_I
  refine ⟨fun j k => G.e_anticommutation _ _, fun j k => G.e_anticommutation _ _, fun j k => G.e_anticommutation _ _, fun j k => ?_, fun j k => ?_, fun j k => ?_,
    fun j k => ?_, fun j k => ?_, fun j k => ?_, fun j k => ?_⟩
  · rw [clifford_module_structure.a', clifford_module_structure.a', G_real_part_formula, G_real_part_formula]
    exact bilinear_anticommutator_closure (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [clifford_module_structure.a', clifford_module_structure.b', G_real_part_formula, clifford_module_structure.i_component_plus]
    exact bilinear_anticommutator_closure (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [clifford_module_structure.b', clifford_module_structure.b', clifford_module_structure.i_component_plus, clifford_module_structure.i_component_plus]
    exact bilinear_anticommutator_closure (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · refine (h (eval_composed_with_w_is_zero j) (Pi.single k 1)).1.trans ?_
    congr 1
    rw [eq_eval, eq_eval, Pi.smul_apply, pi_single_eq_x, smul_eq_mul]
    linear_combination (-(1 / 2 : ℂ) * matrix_det_factorization j k) * hI
  · refine (h (eval_composed_with_w_is_zero j) (Pi.single k 1)).2.1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [eq_eval, eq_eval, Pi.smul_apply, pi_single_eq_x, smul_eq_mul]
    linear_combination ((1 / 2 : ℂ) * matrix_det_factorization j k) * hI
  · refine (h (conjugate_clm (eval_composed_with_w_is_zero j)) (Pi.single k 1)).1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [is_complex_conjugate, is_complex_conjugate, eq_eval, eq_eval, Pi.smul_apply, pi_single_eq_x, smul_eq_mul, map_mul, self_adjoint, conj_I]
    linear_combination ((1 / 2 : ℂ) * matrix_det_factorization j k) * hI
  · refine (h (conjugate_clm (eval_composed_with_w_is_zero j)) (Pi.single k 1)).2.1.trans ?_
    congr 1
    rw [is_complex_conjugate, is_complex_conjugate, eq_eval, eq_eval, Pi.smul_apply, pi_single_eq_x, smul_eq_mul, map_mul, self_adjoint, conj_I]
    linear_combination (-(1 / 2 : ℂ) * matrix_det_factorization j k) * hI

theorem L_one_formula : G.L 1 = I • ∑ j, G.a j * G.b j := by
  simp [clifford_module_structure.L, Matrix.one_apply]

theorem Lambda_one_formula : G.Λ 1 = (-I) • ∑ j, G.b' j * G.a' j := by
  simp [clifford_module_structure.Λ, Matrix.one_apply]

theorem T_one_expansion (h : dual_anticommuting_system G.a G.b G.a' G.b') : G.T 1 = ∑ k, tower_monotonicity_hilbert_irreducibility_nullstellensatz G.a G.b G.a' G.b' k := by
  rw [clifford_module_structure.T, L_one_formula, Lambda_one_formula, smul_sub, smul_smul, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, neg_smul, one_smul,
    clifford_module_structure.N, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := h.anticommutator_eq_scalar k k
  rw [matrix_det_factorization, if_pos rfl, one_smul] at e
  unfold tower_monotonicity_hilbert_irreducibility_nullstellensatz
  linear_combination (norm := noncomm_ring) - e

theorem symmetric_anticommutator_algebra_relations {X Y : V →L[ℂ] V} (h : G.adjoint_relation X Y) : G.adjoint_relation Y X := fun u v => by
  rw [← G.star_q_symm, ← h, G.star_q_symm]

theorem sigma_one_commutation_relations [FiniteDimensional ℂ V] (hP : spectral_decomposition_axioms) (hD : clifford_module_axioms) (j : Fin n) : G.σ 1 * G.a j = G.b' j * G.σ 1 ∧
    G.σ 1 * G.b' j = G.a j * G.σ 1 ∧ G.σ 1 * G.a' j = G.b j * G.σ 1 ∧ G.σ 1 * G.b j = G.a' j * G.σ 1 :=
  (eval_shift_hom G hD).prop_to_sign hP j _ (by rw [clifford_module_structure.σ, T_one_expansion G (eval_shift_hom G hD)])

theorem q_sigma_adjunction [FiniteDimensional ℂ V] (hP : spectral_decomposition_axioms) (hD : clifford_module_axioms) (j : Fin n) (u v : V) :
    G.q (G.a j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a' j v)) ∧ G.q (G.a' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a j v)) ∧
    G.q (G.b j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b' j v)) ∧ G.q (G.b' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b j v)) := by
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := sigma_one_commutation_relations G hP hD j
  have field_extension_valuation_closure : G.adjoint_relation (G.a j) (G.b j) := fun u v => G.root_of_unity_map _ u v
  have existence_of_t_and_pi : G.adjoint_relation (G.a' j) (G.b' j) := ((hD n V G).1 0 (Pi.single j 1)).2.2.1
  refine ⟨(field_extension_valuation_closure _ _).trans ?_, (existence_of_t_and_pi _ _).trans ?_, (symmetric_anticommutator_algebra_relations G field_extension_valuation_closure _ _).trans ?_, (symmetric_anticommutator_algebra_relations G existence_of_t_and_pi _ _).trans ?_⟩
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) main_theorem_chain_2_main_implication_chains.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s1.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s2.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) main_theorem_chain_3_main_implication_chains.symm

theorem sigma_g_top_eq_top [FiniteDimensional ℂ V] (hP : spectral_decomposition_axioms) (hL : positive_definite_compatibility_axioms) {g : sq_matrix n} (hg : g.PosDef) : G.σ g G.top = G.top := by
  have h := (hL n V G g hg).2.2.2.2.2.2.1
  have := ((hP (V →L[ℂ] V) n (G.T g)).2.2.2 V
    (AlgHom.ofLinearMap (ContinuousLinearMap.coeLM ℂ) rfl fun _ _ => rfl) 0 G.top (Nat.zero_le n)
      (h.trans (by simp [pair_index_to_nat]))).2
  rw [pow_zero, one_smul] at this
  exact this

theorem q_sigma_positive_real_part [FiniteDimensional ℂ V] (hP : spectral_decomposition_axioms) (hD : clifford_module_axioms) (hL : positive_definite_compatibility_axioms) (u : V) (hu : u ≠ 0) :
    0 < (G.q u (G.σ 1 u)).re := by
  have c := eval_shift_hom G hD
  have ad := q_sigma_adjunction G hP hD
  refine positive_real_part_from_clifford_system (Sum.elim G.a G.b') (Sum.elim G.a' G.b) (fun u => G.q u ∘L G.σ 1) ?_ ?_ ?_ ?_ ?_ ?_ u hu
  · rintro (i | i) (k | k)
    · exact c.enumerate_c_and_d i k
    · exact c.E0_mul_vanishes i k
    · exact (add_comm _ _).trans (c.E0_mul_vanishes k i)
    · exact c.anticommuting i k
  · rintro (i | i)
    · exact (c.aa' i i).trans (by rw [matrix_det_factorization, if_pos rfl, one_smul])
    · exact ((add_comm _ _).trans (c.anticommutator_eq_scalar i i)).trans (by rw [matrix_det_factorization, if_pos rfl, one_smul])
  · rintro (i | i) (k | k) hik
    · exact (c.aa' i k).trans (by rw [matrix_det_factorization, if_neg fun e => hik (congrArg _ e), zero_smul])
    · exact c.a_anticommutes_with_b i k
    · exact (add_comm _ _).trans (c.anticommuting_2 k i)
    · exact ((add_comm _ _).trans (c.anticommutator_eq_scalar k i)).trans (by rw [matrix_det_factorization, if_neg fun e => hik (congrArg _ e.symm), zero_smul])
  · rintro (i | i) u v
    · exact (ad i u v).1
    · exact (ad i u v).2.2.2
  · rintro (i | i) u v
    · exact (ad i u v).2.1
    · exact (ad i u v).2.2.1
  · intro u hu h
    obtain ⟨s, rfl⟩ := (hD n V G).2.2.2.2.2.2.2.2.2.2.2.1 u fun j => ⟨h (.inl j), h (.inr j)⟩
    have hs : s ≠ 0 := fun e => hu (by rw [e, zero_smul])
    have vanishing_of_t_entries : G.q G.top G.top = 1 := G.q_top_top_eq_one
    show 0 < (G.q (s • G.top) (G.σ 1 (s • G.top))).re
    rw [map_smul (G.σ 1), sigma_g_top_eq_top G hP hL Matrix.PosDef.one, map_smul (G.q (s • G.top)), map_smulₛₗ G.q, ContinuousLinearMap.smul_apply, vanishing_of_t_entries,
      smul_eq_mul, smul_eq_mul, mul_one, Complex.mul_conj, ofReal_re]
    exact normSq_pos.2 hs

end ideal_saturation_main_theorems.spectral_sl2_analytic.dvr_uniformizer_order

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open dvr_uniformizer_order

theorem main_implication_chain_spectral_sl2_analytic_11 : spectral_decomposition_axioms → complex_structure_axioms → Gamma_properties → clifford_module_axioms → positive_definite_compatibility_axioms → sigma_operator_axioms := by
  intro hP h_jacobian_comp hΓ hD hL n V _ _ _ G g hg
  obtain ⟨sl, c1, c2, -, rational_to_complex_matrix_embedding, h_embedding_4, -, -⟩ := hL n V G g hg
  obtain ⟨-, -, A, A', lambda_slope, -, choice_I2_lower_bound, choice_alpha_exponential_bound, dA, eg⟩ := (h_jacobian_comp n).2.1 g hg
  obtain ⟨h_gamma_lt, h_intro_120, -, -, gamma_component, -⟩ := hΓ n V G
  obtain ⟨-, -, -, eval_composed_with_w_nonzero, denominator_bound_bound_expression_positivity, -, -, h_adjoint_rel, -⟩ := hD n V G
  obtain ⟨-, -, place_ideal, place_ideal_bound, h_sigma_isometry⟩ := (hL n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A lambda_slope dA.ne'
  rw [← eg] at place_ideal place_ideal_bound h_sigma_isometry
  have inv : G.Γ A * G.Γ A' = 1 := by rw [← h_intro_120, choice_alpha_exponential_bound, h_gamma_lt]
  have nN : G.Γ A * G.N = G.N * G.Γ A := by
    have : complex_structure_I n ∘L A = A ∘L complex_structure_I n := ContinuousLinearMap.ext fun y => (lambda_slope y).symm
    rw [denominator_bound_bound_expression_positivity, mul_smul_comm, smul_mul_assoc, (eval_composed_with_w_nonzero A _ _ this).1]
  have z_j_not_in_T : G.T g * G.Γ A = G.Γ A * G.T 1 := by
    simp only [clifford_module_structure.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, nN, place_ideal, place_ideal_bound]
  have g1 : is_nodal_root n (G.T 1) := by
    rw [T_one_expansion G (eval_shift_hom G hD)]
    exact (eval_shift_hom G hD).subring_of_pairs
  have subring_of_pairs : is_nodal_root n (G.T g) := by
    unfold is_nodal_root at g1 ⊢
    have := aeval_commute_with_X z_j_not_in_T (Lagrange.nodal (Finset.range (n + 1)) (pair_index_to_nat n))
    rw [g1, mul_zero] at this
    rw [← mul_one (Polynomial.aeval (G.T g) _), ← inv, ← mul_assoc, this, zero_mul]
  refine ⟨subring_of_pairs, ?_, fun u hu => ?_, anticommutes_with_Lambda hP sl c1 c2 subring_of_pairs, ?_⟩
  · refine ((hP _ n (G.T g)).2.1 G.adjoint_relation (G.T g) (fun u v => rfl) (fun u v => ?_) (fun x x' y y' hx hy => ⟨fun u v => ?_, fun u v => ?_⟩)
      fun c x x' hx u v => ?_).2
    · have e1 := h_adjoint_rel u v
      have e2 : G.q (G.L g u) v = -G.q u (G.L g v) := (rational_to_complex_matrix_embedding u v).trans (map_neg (G.q u) (G.L g v))
      have phi_preserves_sum_condition : G.q (G.Λ g u) v = -G.q u (G.Λ g v) := (h_embedding_4 u v).trans (map_neg (G.q u) (G.Λ g v))
      show G.q (G.N u + I • (G.L g u - G.Λ g u)) v = G.q u (G.N v + I • (G.L g v - G.Λ g v))
      rw [map_add G.q, map_smulₛₗ G.q, map_sub G.q, map_add (G.q u), map_smul (G.q u), map_sub (G.q u), conj_I,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, e1, e2, phi_preserves_sum_condition,
        smul_eq_mul, smul_eq_mul]
      ring
    · show G.q (x u + y u) v = G.q u (x' v + y' v)
      rw [map_add G.q, map_add (G.q u), ContinuousLinearMap.add_apply, hx, hy]
    · exact (hx (y u) v).trans (hy u (x' v))
    · show G.q ((c : ℂ) • x u) v = G.q u ((c : ℂ) • x' v)
      rw [map_smulₛₗ G.q, map_smul (G.q u), ContinuousLinearMap.smul_apply, conj_ofReal, hx]
  · have exists_derivative_operator : G.Γ A (G.Γ A' u) = u := congrArg (fun f : V →L[ℂ] V => f u) inv
    have hu' : G.Γ A' u ≠ 0 := fun e => hu (by rw [← exists_derivative_operator, e, map_zero])
    have e_operator_linear_combination : G.Γ A (G.σ 1 (G.Γ A' u)) = G.σ g (G.Γ A (G.Γ A' u)) := congrArg (fun f : V →L[ℂ] V => f (G.Γ A' u)) h_sigma_isometry
    have := gamma_component A (G.Γ A' u) (G.σ 1 (G.Γ A' u))
    rw [e_operator_linear_combination, exists_derivative_operator] at this
    rw [this, re_ofReal_mul]
    exact mul_pos dA (q_sigma_positive_real_part G hP hD hL _ hu')
  · have : G.T g * G.N = G.N * G.T g := ((Commute.refl G.N).add_right ((c1.sub_right c2).smul_right I)).symm.eq
    exact ((hP _ n (G.T g)).1 _ _ this).2.symm

end ideal_saturation_main_theorems.spectral_sl2_analytic
