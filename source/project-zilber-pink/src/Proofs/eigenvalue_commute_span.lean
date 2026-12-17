import Proofs.lie_algebra_span_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open NormedSpace (exp)
section
variable {n : ℕ} {L : structure_alt_jac n} {e A X : sq_matrix n ℂ} {W C : Submodule ℂ (vec_2 n ℂ)}
theorem eigenvalue_one_fixed_point (a : ∀ v, A *ᵥ A *ᵥ A *ᵥ v = A *ᵥ v) (c : ∀ v, e *ᵥ A *ᵥ v = A *ᵥ e *ᵥ v) (k : ∀ v ∈ W, A *ᵥ v ∈ W)
    (p : ∀ v ∈ W, v - e *ᵥ v ∈ C) (q : ∀ b, ∃ v ∈ W, e *ᵥ v = e *ᵥ b) (d : finrank ℂ ↥(C ⊓ End.eigenspace A.mulVecLin 1) <
      finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ End.eigenspace A.mulVecLin 1)) : ∃ x ∈ W, e *ᵥ x = x ∧ x ≠ 0 := by
  have w : ∀ v, v ∈ End.eigenspace A.mulVecLin 1 ↔ A *ᵥ v = v := fun v => End.mem_eigenspace_iff.trans (by rw [one_smul, mulVecLin_apply])
  by_contra! z
  refine d.not_ge (((Submodule.finrank_mono (t := (W ⊓ End.eigenspace A.mulVecLin 1).map e.mulVecLin) ?_).trans
    (Submodule.finrank_map_le _ _)).trans (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.id - e.mulVecLin).restrict
      fun v u => ⟨p v u.1, (w _).2 (show A *ᵥ (v - e *ᵥ v) = v - e *ᵥ v by rw [mulVec_sub, ← c, (w v).1 u.2])⟩)
      ((injective_iff_map_eq_zero _).2 fun v u => Subtype.ext (z v.1 v.2.1 (sub_eq_zero.1 (congrArg Subtype.val u)).symm))))
  rintro _ ⟨⟨b, rfl⟩, u⟩
  obtain ⟨v, m, r⟩ := q b
  refine ⟨(2 : ℂ)⁻¹ • (A *ᵥ A *ᵥ v + A *ᵥ v), Submodule.smul_mem _ _ ⟨add_mem (k _ (k v m)) (k v m), (w _).2 (by
    rw [mulVec_add, a, add_comm])⟩, ?_⟩
  have := (w _).1 u
  rw [mulVecLin_apply] at this
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_smul, mulVec_add, c, c, r, this, this, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
theorem commute_exp_map_ofReal {B : sq_matrix n ℝ} (h : X * B.map ofReal = B.map ofReal * X) : X * (exp B).map ofReal = (exp B).map ofReal * X := by
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, (X * (exp B).map ofReal).map φ = ((exp B).map ofReal * X).map φ := fun φ =>
    (right_mul_map_phi_commutes φ X _).trans ((matrix_intertwines_exp ((right_mul_map_phi_commutes φ X B).symm.trans ((congrArg (·.map φ) h).trans (map_mul_coe_commute φ B X)))).trans (map_mul_coe_commute φ _ X).symm)
  exact Matrix.ext fun i j => Complex.ext (congrFun₂ (q reLm) i j) (congrFun₂ (q imLm) i j)
theorem poisson_bracket_preservation {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (a : vec_2 n K) (t : vec_2 n ℚ) :
    φ ∘ (ad L K (p_adic_val K t) *ᵥ a) = ad L ℚ t *ᵥ (φ ∘ a) := by
  rw [ad_commutes_with_cast]
  exact map_mulVec_rational_matrix φ _ a
theorem ring_hom_preserves_span_of_basis {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (f : K →+* K') {U : nat_le_mul_class n} {a : vec_2 n K}
    (h : a ∈ Submodule.span K (p_adic_val K '' (U : Set _))) : f ∘ a ∈ Submodule.span K' (p_adic_val K' '' (U : Set _)) :=
  span_rational_characterization.2 fun ψ => span_rational_characterization.1 h (ψ ∘ₗ f.toRatAlgHom.toLinearMap)
theorem matrix_vec_scalar_comm {K : Type} [Field K] [CharZero K] {M : sq_matrix n ℚ} {w : vec_2 n K} (h : map_int_poly_to_rat K M *ᵥ w = 0) (φ : K →ₗ[ℚ] ℚ) : M *ᵥ (φ ∘ w) = 0 :=
  (map_mulVec_rational_matrix φ M w).symm.trans ((congrArg (φ ∘ ·) h).trans (funext fun _ => φ.map_zero))
theorem vec_map_coe_complex_eq (a : vec_2 n ℚ) : rational_to_complex_matrix_embedding n a = p_adic_val ℂ a := (embedding_equals_composition_map a).trans (funext fun _ => ofReal_ratCast _)
end
variable {l : ℕ} [Fact l.Prime] {S : zeta_measure_structure} {D D₁ : data_bundle_almost_complex_lattice_automorphic} {k : vector_field_and_frame_conditions} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {g : sq_matrix D.n ℚ_[l]} {a : vec_2 D.n ℚ_[l]}
  {e : sq_matrix D.n ℂ}
theorem g_mul_vec_in_span_evals (iterate_f_bound : uniform_diophantine_structural_data.valuation_subring_condition_uniform_diophantine_structural_data S) (h : y ∈ D.X) (m : g ∈ good_p_adic_elements l (S.C D) k y) {t} (v : t ∈ D.minimal_sub_object y) :
    g *ᵥ p_adic_val ℚ_[l] t ∈ Submodule.span ℚ_[l] (p_adic_val ℚ_[l] '' (D.minimal_sub_object y : Set _)) := by
  obtain ⟨A, A1, A2⟩ := height_range_card (D.minimal_sub_object y)
  obtain ⟨d, B, -, d0, q, -⟩ := exists_common_denominator_for_two_matrices (1 - A) (1 - A)
  obtain ⟨u, ⟨σ, -, p⟩, c⟩ := m
  have e0 : ∀ z, cast_vec_int_to_rat z ∈ D.minimal_sub_object y → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ ((B * u (l ^ j)) *ᵥ z - (0 : sq_matrix D.n ℤ) *ᵥ z) i := fun z w j i => by
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := iterate_f_bound D σ y u _ p (projection_satisfies_relation h) _ (one_le_pow_2 (l := l) j) z w
    have r : B *ᵥ b = 0 := embedding_injective_transfer_structure_congruence (by rw [embedding_mul_vec, q, smul_mulVec, sub_mulVec, one_mulVec, A2 _ bound_iterated, sub_self, smul_zero, embedding_zero_transfer_structure_congruence])
    rw [zero_mulVec, ← r, ← mulVec_mulVec, ← mulVec_sub]
    generalize u (l ^ j) *ᵥ z - b = x at k_leq_R_bound
    show _ ∣ ∑ i', B i i' * x i'
    exact Finset.dvd_sum fun i' _ => (k_leq_R_bound i').mul_left _
  have e1 : (zeta_eval_triple l B * g) *ᵥ option_elim_nat t = zeta_eval_triple l (0 : sq_matrix D.n ℤ) *ᵥ option_elim_nat t :=
    padic_matrix_convergence.on ((padic_matrix_convergence.const B).mul (show padic_matrix_convergence (fun j => u (l ^ j)) g from c)) (padic_matrix_convergence.const (l := l) (0 : sq_matrix D.n ℤ)) e0 v
  have e2 : map_int_poly_to_rat ℚ_[l] ((d : ℚ) • (1 - A)) *ᵥ g *ᵥ p_adic_val ℚ_[l] t = 0 := by
    rw [show zeta_eval_triple l (0 : sq_matrix D.n ℤ) = 0 from Matrix.map_zero _ Int.cast_zero, zero_mulVec, ← mulVec_mulVec] at e1
    rw [← q, integral_matrix_cast_to_l_adic]
    exact e1
  generalize g *ᵥ p_adic_val ℚ_[l] t = w at e2
  refine span_rational_characterization.2 fun φ => ?_
  have g_inverse_lipschitz := matrix_vec_scalar_comm e2 φ
  rw [smul_mulVec, sub_mulVec, one_mulVec] at g_inverse_lipschitz
  rw [sub_eq_zero.1 ((smul_eq_zero.1 g_inverse_lipschitz).resolve_left (Nat.cast_ne_zero.2 d0.ne'))]
  exact A1 _
theorem ring_hom_comp_in_intersection (t1 : ring_homomorphism_properties) (iterate_f_bound : uniform_diophantine_structural_data.valuation_subring_condition_uniform_diophantine_structural_data S) (h : y ∈ D.X) (m : g ∈ good_p_adic_elements l (S.C D) k y) (s : auxiliary_structure_hypotheses_transcendence_flatness_framework D.L g a) (κ : ℚ_[l] →+* ℂ) :
    κ ∘ a ∈ cons_bit (commutator_set D (D.minimal_sub_object y) (D.minimal_sub_object y) ⊓ D.exists_commute (D.exists_commute (D.minimal_sub_object y))) := by
  have o : a ∈ top_divides_y0 D.L (Submodule.span ℚ_[l] (p_adic_val ℚ_[l] '' (D.minimal_sub_object y : Set _))) := topological_generator_in_closure s fun v u => by
    rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ u
    rintro _ ⟨t, v, rfl⟩
    exact g_mul_vec_in_span_evals iterate_f_bound h m v
  refine lie_algebra_galois_descent.2 (span_rational_characterization.1 (ring_hom_preserves_span_of_basis κ (span_rational_characterization.2 fun φ => Submodule.mem_inf.2
    ⟨mem_annihilator_iff_mul_vec.2 fun t v => ?_, mem_iff_ad_zero.2 fun t v => ?_⟩)))
  · rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff, ← poisson_bracket_preservation, ad_antisymmetric_simultaneous_diagonalization_lie]
    exact span_rational_characterization.1 (neg_mem (E7.predicate_iff.1 o _ (Submodule.subset_span ⟨t, v, rfl⟩))) φ
  · rw [← poisson_bracket_preservation, ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L _ a *ᵥ p_adic_val _ t = 0 from ad_annihilates_fixed_vector s (g_fixes_on_U t1 m (fun t v =>
      mem_span_iff_ad_zero.1 (coe_mem_real_span v) y (projection_satisfies_relation h).2.2) v), neg_zero]
    exact funext fun _ => φ.map_zero
omit [Fact l.Prime] in
theorem ad_mul_vec_in_module (h : D.compatible_tau_lie U y) : ∀ a ∈ commutator_set D U U ⊓ D.exists_commute (D.exists_commute U), ∀ b ∈ commutator_set D U U ⊓ D.exists_commute (D.exists_commute U), ad D.L ℚ a *ᵥ b ∈ closure_transfer_across_spans D (D.shift_deriv U) :=
  fun a u b v => by
    obtain ⟨m, p, c, q, r⟩ := Submodule.mem_sup.1 (annihilator_pair_le_join h u.1)
    obtain ⟨m', p', c', q', rfl⟩ := Submodule.mem_sup.1 (annihilator_pair_le_join h v.1)
    rw [mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie a c', mem_iff_ad_zero.1 u.2 c' q', neg_zero, add_zero, ← r, ad_additive_adjoint_structure_constants, add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie c, mem_iff_ad_zero.1 q m' p', neg_zero,
      add_zero]
    exact U_subset_extended_module (Submodule.subset_span ⟨m, p, m', p', rfl⟩)
theorem ad_mul_vec_preserves_span (poly_size_bound : central_element_commutation_transfer_structure_congruence) {b : vec_2 D.n (def_null_condition l)} (H : ∀ A : sq_matrix D.n ℚ, (∀ a, A *ᵥ a ∈ U) → ∀ z ≠ 0,
    polynomial_closure {X | ∃ g ∈ good_p_adic_elements l (S.C D) k y, X = g.map (ack_monotone_add l) * map_int_poly_to_rat _ A} (filter_mul_step (ad D.L _ b) z * map_int_poly_to_rat _ A)) {v} (m : v ∈ span_of_algebra_map_image l k y (S.C D))
    (m' : v ∈ Submodule.span (def_null_condition l) (p_adic_val _ '' (closure_transfer_across_spans D U : Set _))) : ad D.L _ b *ᵥ v ∈ span_of_algebra_map_image l k y (S.C D) := by
  obtain ⟨A, A1, A2⟩ := height_range_card U
  obtain ⟨f, q⟩ := (Submodule.span_le (p := gamma_existence_2 D.L (map_int_poly_to_rat (def_null_condition l) A))).2 (Set.image_subset_iff.2 fun t r => span_membership_in_submodule (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← matrix_rat_cast_vec_mul, ← matrix_rat_cast_vec_mul]
    exact central_element_mulvec_in_stabilizer (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w)) _) t r) m'
  refine tendsto_smul_diff_implies_action_in_submodule (taylor_log_derivative_converges_to_H _ drop_prefix_x ring_hom_powers_tendsto_zero) fun j => sub_mem ?_ m
  rw [← q _ fun X c => involutory_matrix_commutes (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c b).symm, ← Submodule.mem_comap]
  refine (H A A1 _ (drop_prefix_x j).2).linear_combination_of_evaluations ?_
  rintro _ ⟨g, u, rfl⟩
  rw [Submodule.mem_comap, q _ (mem_congruent_subgroup_iff_approx.1 (centralizer_map_ring_hom (ack_monotone_add l) (centralizer_iff_padic_condition.1 (implies_e7_padic_matrix_and_dense_action_2 poly_size_bound u))))]
  exact stable_under_module_action (stable_under_g poly_size_bound u) v m
theorem surj_onto_image (s : bounded_sum_inductive D.L (cons_bit (closure_transfer_across_spans D U))) (h : idempotent_projection_properties D.L (cons_bit (closure_transfer_across_spans D U)) e) {φ : compatible_embedding_structure D₁ D} (log_house : Top.U.intertwines_ad D₁.L D.L φ)
    (t_is_divisible_by_p : LinearMap.range φ.mulVecLin = U) (κ : ℚ_[l] →+* ℂ) {P : vec_2 D₁.n ℚ_[l] → Prop} {M : Submodule ℂ (vec_2 D.n ℂ)}
    (H : ∀ V : is_symplectic_form D₁.n ℚ_[l], (∀ ω ∈ compose_single D₁.L ℚ, ∀ a, P a → map_int_poly_to_rat _ ω *ᵥ a ∈ V) → ∀ b, b ∈ V)
    (p : ∀ a, P a → e *ᵥ map_int_poly_to_rat ℂ φ *ᵥ (κ ∘ a) ∈ M) (b) : e *ᵥ b ∈ M := by
  have f1 : ∀ x, map_int_poly_to_rat ℂ φ *ᵥ x ∈ cons_bit (closure_transfer_across_spans D U) := universal_membership_in_submodule (V := (cons_bit (closure_transfer_across_spans D U)).comap (map_int_poly_to_rat ℂ φ).mulVecLin) fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, matrix_rat_cast_vec_mul, ← vec_map_coe_complex_eq]; exact R.set_Q_membership (U_subset_extended_module (t_is_divisible_by_p.le ⟨v, rfl⟩))
  have f2 : ∀ b, ∃ x, e *ᵥ map_int_poly_to_rat ℂ φ *ᵥ x = e *ᵥ b := fun b => by
    obtain ⟨a, u, r⟩ := h.surj_onto_image s b
    obtain ⟨x, rfl⟩ := (span_le_iff (S := LinearMap.range (map_int_poly_to_rat ℂ φ).mulVecLin)).2 (fun a v => (t_is_divisible_by_p.ge v).elim fun x q =>
      ⟨p_adic_val ℂ x, (matrix_rat_cast_vec_mul φ x).trans ((congrArg _ q).trans (vec_map_coe_complex_eq a).symm)⟩) u
    exact ⟨x, r⟩
  have l_fixes_vector_c : ∀ x z, commutator_x D.L (e *ᵥ map_int_poly_to_rat ℂ φ *ᵥ x) (e *ᵥ map_int_poly_to_rat ℂ φ *ᵥ z) = e *ᵥ map_int_poly_to_rat ℂ φ *ᵥ ad D₁.L ℂ x *ᵥ z := fun x z => by
    rw [(log_house.bounded_of_le ℂ).commutator_x, h.hom s (s.sub _ (f1 x))]
  obtain ⟨x, r⟩ := f2 b
  refine r ▸ (submodule_is_top_from_idempotent_invariance D₁.mem (V := M.comap (e.mulVecLin ∘ₗ (map_int_poly_to_rat ℂ φ).mulVecLin)) fun ε c i d x => ?_).ge (Submodule.mem_top (x := x))
  show e *ᵥ map_int_poly_to_rat ℂ φ *ᵥ ε *ᵥ x ∈ M
  by_cases z : e *ᵥ map_int_poly_to_rat ℂ φ *ᵥ ε *ᵥ x = 0
  · exact z ▸ zero_mem _
  have q : ∀ v, e *ᵥ map_int_poly_to_rat ℂ φ *ᵥ ε *ᵥ v = e *ᵥ map_int_poly_to_rat ℂ φ *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine h.bracket_orthogonal_fixed_implies_zero s (h.exp_decay_factor _) fun b u => ?_
    obtain ⟨w, r⟩ := h.min (LinearMap.range (e.mulVecLin ∘ₗ (map_int_poly_to_rat ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun a u b ⟨w, r⟩ v => by
      obtain ⟨x, q⟩ := f2 a
      rw [h.multiplicative_action_instance s (s.sub a u) v, ← q, ← r]
      exact ⟨_, ((l_fixes_vector_c _ _).trans (congrArg (e *ᵥ map_int_poly_to_rat ℂ φ *ᵥ ·) (ad_commutes_with_embed c x w).symm)).symm⟩) _ ⟨x, rfl⟩ (h.exp_decay_factor _) z b
    rw [← u, ← r]
    refine (l_fixes_vector_c _ _).trans ?_
    rw [mulVecLin_apply, central_element_adjoint_shift c, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, mulVec_zero, mulVec_zero]
  letI := κ.toAlgebra
  refine universal_membership_in_submodule (V := M.comap (e.mulVecLin ∘ₗ (map_int_poly_to_rat ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun v => vector_map_field_hom κ v ▸ H (((M.comap (e.mulVecLin ∘ₗ
    (map_int_poly_to_rat ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)).restrictScalars ℚ_[l]).comap ((Algebra.linearMap ℚ_[l] ℂ).compLeft _)) (fun ω w a u =>
      show e *ᵥ map_int_poly_to_rat ℂ φ *ᵥ ε *ᵥ (κ ∘ (map_int_poly_to_rat _ ω *ᵥ a)) ∈ M from ?_) _) x
  obtain ⟨t, r⟩ := idempotent_times_element_is_scalar_multiple D₁.mem c i d (rational_centralizer_maps_to_R w)
  rw [ring_hom_map_matVec_mul, rational_matrix_map_field_hom, mulVec_mulVec _ ε, r, smul_mulVec, mulVec_smul, mulVec_smul, q]
  exact M.smul_mem t (p a u)
end almost_complex_lattice_automorphic.E7
