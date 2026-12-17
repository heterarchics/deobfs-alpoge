import Proofs.operator_action_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.cell_lifting_data.T
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : separating_model_data m} {τ : root_system_parameters T}
open scoped Classical
variable {s : ℂˣ} {g : T.G} {Φ : fixed_weight_structure T} {q : ℕ}

theorem algebraic_hom_extends_from_generators {S : Type} [CommRing S] [Algebra algebraic_closure_Q_in_C S] (a b : T.R →ₐ[algebraic_closure_Q_in_C] S) (h : ∀ i, a (m.z i) = b (m.z i)) : ∀ f ∈ T.span_implies m.Γ, a f = b f :=
  fun f s => Algebra.adjoin_le (S := AlgHom.equalizer a b) (Set.range_subset_iff.2 h) ((m.full f).1 s)
theorem main_result_step_one (x : T.X) (b : rho_structure s g Φ) (l : m.OpSubgroupStructure A) (hy : ∀ γ ∈ m.Γ, (∀ f ∈ T.span_implies A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) {k : ℕ}
    {a a' : Fin k → T.R} {μ : T.R} (hb : ∀ i, a' i ∈ T.span_implies A) (e : ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (a' i) = if γ ∈ A then μ else 0)
    {f : T.R} (hf : f ∈ T.span_implies A) : ∃ t : Fin k → T.R, (∀ i, t i ∈ T.span_implies (good_tuple_structure_polynomial_representation_and_determinant_solvers m (twist_unit m Φ))) ∧ Φ μ * f = ∑ i, t i * Φ (a i) := by
  obtain ⟨ι, _, γ, h1, ⟨i₀, h2⟩, h3⟩ := torus_integral (m := m) (H := good_tuple_structure_polynomial_representation_and_determinant_solvers m (twist_unit m Φ)) (fun _ a => a.1) ((T.up A l.op).2.1 _ (conjugate_of_op_is_op l.op g))
  choose γ' r q using fun i => (agreement_and_evaluation_property_holds_valuation_bound_substitution T m A l.op).1 T.R (T.ρ (g * γ i * g⁻¹) : T.R →+* T.R) (.id _) _ le_rfl
    (algebraic_hom_extends_from_generators (T.ρ (g * γ i * g⁻¹) : T.R →ₐ[algebraic_closure_Q_in_C] T.R) (.id _ _) fun j => Φ.injective ((rho_equivariance b _ _).symm.trans ((h1 i).2 _ ⟨j, rfl⟩)))
  replace q : ∀ i, ∀ f ∈ T.span_implies A, T.ρ (g * γ i * g⁻¹) f = T.ρ (γ' i) f := q
  have key : ∀ i, ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = if γ' i ∈ A then Φ μ * f else 0 := fun i => by
    have : ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = T.ρ (γ i) f * Φ (∑ j, a j * T.ρ (γ' i) (a' j)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, rho_equivariance b, q i _ (hb j), map_mul]; ring
    rw [this, e _ (r i)]
    split_ifs with c
    · rw [hf _ (hy _ (h1 i).1 fun y t => (q i y t).trans (t _ c)), mul_comm]
    · rw [map_zero, mul_zero]
  have n0 : ((Finset.univ.filter fun i => γ' i ∈ A).card : algebraic_closure_Q_in_C) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, fixed_point_membership x l.op l.le (r i₀) fun y t => (q i₀ y t).symm.trans (t _ h2.2)⟩⟩)
  refine ⟨fun j => ((Finset.univ.filter fun i => γ' i ∈ A).card : algebraic_closure_Q_in_C)⁻¹ • ∑ i, T.ρ (γ i) (f * Φ (a' j)), fun j => (symplectic_structure _).smul_mem
    (h3 _ ((symplectic_structure _).mul_mem (fixed_point_in_span inf_le_left hf) (fixed_point_in_span inf_le_right (fixes_f_under_conj b (hb j))))).2.1 _, ?_⟩
  simp only [smul_mul_assoc, Finset.sum_mul]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_filter, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul algebraic_closure_Q_in_C, inv_smul_smul₀ n0]
theorem constant_series_convergent {σ : Type} {c : ℂ} (h : c ∈ V) : lifting_data_pade_approximation_main V (C c : MvPowerSeries σ ℂ) := mem_power_series_subring_iff.1 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem evaluation_invariant_under_phi (B : special_point_condition m V q s g Φ x I τ) (f : T.R) : T.ev x (Φ f) = T.ev x f := by rw [B.pb.1, B.pb.2]
theorem convergence_preserved_under_phi (G : hypothesis_structure_nonzero_weights m V p) (B : special_point_condition m V q s g Φ x I τ) {f : T.R} (h : lifting_data_pade_approximation_main V (τ f)) : lifting_data_pade_approximation_main V (τ (Φ f)) := by
  obtain ⟨d, k, n⟩ := evaluation_nonzero_on_character B.is_rat_of.1
  have t := B.is_rat_of.1.2.2
  have a : ∀ f, constantCoeff (τ (Φ f)) = T.ev x f := fun f => (t.1 _).trans (evaluation_invariant_under_phi B f)
  exact mem_power_series_subring_iff.1 ((sub_2 T m V p G d k x I τ n t _ (τ.comp (Φ : T.R →ₐ[algebraic_closure_Q_in_C] T.R)) a f).symm.subst (motive := (· ∈ power_series_subring_of_valuation V _))
    (subst_preserves_map_range Subtype.val_injective (fun b => by simp [a]) (fun b => sub_mem (mem_power_series_subring_iff.2 (B.fr _).1) (mem_power_series_subring_iff.2 (constant_series_convergent (B.is_rat_of.1.1.1 _))))
      (mem_power_series_subring_iff.2 h)))
theorem submonoid_element_is_nonsingular (pu : normal_subgroup_transfer_statement) (inj : good_point_characterization_derivations_valuations_frobenius) : uniformly_expressible_family := by
  intro T m V p G s g Φ x I τ A B l hy
  obtain ⟨c, r⟩ := B.is_rat_of
  obtain ⟨φ, u, u', h1, h2, h3, h4, -, h5, reduction_coordinate_height_dichotomy, h7⟩ := flat_refinement_exists G c r (evaluation_invariant_under_phi B) fun i => (B.fr i).1
  obtain ⟨d, k, un⟩ := c.1.2
  obtain ⟨N, n, dg, a, b, ad_orthogonality, e⟩ := exists_galois_intermediate_field T m A l d k
  obtain ⟨t1, t2, -⟩ := poly_subst_hom_evaluates c.2.2
  refine main_result_subst pu G c r l fun f hf => ?_
  choose t u1 double_submodule_via_product using fun o : Option (Fin n) => main_result_step_one x B.pb.1 (tower_10_pow_100 l) hy (fun i => (ad_orthogonality i).2.1) e (f := o.elim f a)
    (by cases o; exacts [(m.mem_B_iff_mem_Galois_and_integral.1 hf).1, (ad_orthogonality _).1])
  obtain ⟨μ, v1, v2⟩ := unit_in_restricted_map_range (poly_subst_hom_in_range G c r (convergence_preserved_under_phi G B (tau_preserves inj G c (pow_mem (m.aeval_monomial_in_V V d) N))))
    (by rw [t1, evaluation_invariant_under_phi B, map_pow, map_pow, un, one_pow])
  choose j hj using fun i : Option (Fin n) × Fin n => G.2.elim fun _ ⟨_, _, _, h_mu_property⟩ => h_mu_property.den G.1 (t i.1 i.2)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range j
  have key : ∀ F : MvPowerSeries (Fin T.n) ℂ, p ^ M * F ∈ (map (E_ring_hom_W_to_O V)).range → ∀ J, coeff J F ∈ algebraic_closure_Q_in_C ∧ p ^ M * coeff J F ∈ V := fun F h J => by
    rw [← map_natCast C, ← map_pow] at h
    have w_of_EE_identity := (mem_relation_subalgebra.1 h).1 J
    have w_of_WEx_identity := mul_mem (inv_mem (pow_mem (natCast_mem algebraic_closure_Q_in_C p) M)) ((mem_relation_subalgebra.1 h).2 J)
    rw [coeff_C_mul] at w_of_EE_identity w_of_WEx_identity
    exact ⟨by rwa [inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 G.1.ne_zero))] at w_of_WEx_identity, w_of_EE_identity⟩
  obtain ⟨P, poly_q, lie_adjoint_and_bilinear_forms⟩ := (m.mem_B_iff_mem_Galois_and_integral.1 hf).2
  refine integral_element_valuation_bound_valuation_bound_substitution G.1 (valuation_lt_one_valuation_bound_substitution G) (fun b => (h1 b).1) (fun b => ⟨(h1 b).2, fun J corrected_q_module_map => ?_⟩) (f := fun o : Option (Fin n) => fiber_set_bounded_dependence_structure τ (o.elim f a))
    (A := fun o o' => o'.elim 0 fun i => μ * fiber_set_bounded_dependence_structure τ (t o i) * u' ^ dg i) (fun _ => poly_subst_hom_coeff_in_subring G c r _) (fun o o' => key _ ?_) (fun o => ?_) none
    ((fiber_set_bounded_dependence_structure τ).toRingHom.comp (m.A V ⊤).subtype) (fun y => poly_subst_hom_in_range G c r (tau_preserves inj G c y.2))
    ⟨P, poly_q, (Polynomial.hom_eval₂ P _ (fiber_set_bounded_dependence_structure τ).toRingHom f).symm.trans ((congrArg _ lie_adjoint_and_bilinear_forms).trans (map_zero _))⟩
  · have := strong_pred_mul_left (strong_pred_sub (poly_has_zero_constant_coeff _) (fun b => (mem_relation_subalgebra.1 (poly_in_map_range _ b)).1) ((B.fr (I b.succ)).2 (I 0))) (mem_relation_subalgebra.1 h2).1
    rw [← subst_alg_hom_apply (poly_has_zero_constant_coeff _), map_sub, map_mul, map_mul, map_pow, map_pow, sub_mul, mul_right_comm, h7, mul_right_comm, reduction_coordinate_height_dichotomy, t2,
      ← map_pow C] at this
    replace this := this J
    rw [map_sub, coeff_mul_C, coeff_C_mul, map_add, coeff_C, if_neg (by rintro rfl; simp at corrected_q_module_map), zero_add] at this
    have w := V.valuation.map_add_lt this (show V.valuation (T.ev x (m.z (I 0)) * coeff J (fiber_set_bounded_dependence_structure τ (m.z (I b.succ)) ^ p)) < 1 by
      rw [map_mul, (valuation_of_ev_equals_one G c).2, one_mul]; exact coeff_frobenius_valuation G.1 (valuation_lt_one_valuation_bound_substitution G) (mem_relation_subalgebra.1 (poly_subst_hom_in_range G c r (tau_preserves inj G c (m.z_in_A_V_K V _)))).1 corrected_q_module_map)
    rwa [sub_add_cancel, map_mul, map_pow, (valuation_of_ev_equals_one G c).2, one_pow, mul_one] at w
  · cases o' with
    | none => exact mul_mem (pow_mem (natCast_mem _ p) M) (zero_mem _)
    | some i =>
      obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le (hM ⟨(o, i), rfl⟩)
      have := poly_subst_hom_in_range G c r (tau_integral_element_property inj G c r (Set.finite_range _) (Set.forall_mem_range.2 fun i => (B.fr i).1)
        ((symplectic_structure _).mul_mem (pow_mem (natCast_mem _ p) _) (u1 o i)) (hj (o, i)))
      rw [map_mul, map_pow, map_natCast] at this
      convert mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) D) v1) this) (pow_mem h3 (dg i)) using 1
      simp only [Option.elim]; ring
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul, zero_add]
    rw [← one_mul (fiber_set_bounded_dependence_structure τ _), ← v2, mul_comm _ μ, mul_assoc, ← map_mul, double_submodule_via_product, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h5 _ _ (ad_orthogonality i).2.2, map_mul, ← mul_one (μ * _), ← one_pow (dg i), ← h4]; ring
theorem val_eval_in_subring {S : Type} [CommRing S] [Algebra algebraic_closure_Q_in_C S] (a : T.R →ₐ[algebraic_closure_Q_in_C] S) (u : S) :
    ∃ σ : T.R →ₐ[algebraic_closure_Q_in_C] S, ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → σ f = a f * u ^ j :=
  ⟨(Polynomial.eval₂AlgHom a u fun _ => Commute.all _ _).comp T.indicator_nnreal_module_map_teichmuller, fun _ _ d =>
    (congrArg (Polynomial.eval₂ _ u) (graded_map_of_graded_component d)).trans (Polynomial.eval₂_monomial _ _)⟩
theorem valuation_lt_one_membership_valuation_bound_substitution {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : b ∈ O) : a ∈ O :=
  sub_add_cancel a b ▸ add_mem ((O.valuation_le_one_iff _).1 h.le) k
theorem valuation_eq_one_from_perturbation {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : O.valuation b = 1) :
    O.valuation a = 1 := (Valuation.map_eq_of_sub_lt _ (h.trans_eq k.symm)).trans k
theorem psi_preserves_membership {σ Ψ} (q0 : q ≠ 0) (F : function_definable V q σ) (S : pushforward_x m σ Ψ A x) (f : T.R) : Ψ f ∈ m.B V A ↔ f ∈ m.B V A := by
  have i : ∀ Θ : T.R →+* T.R, m.A V ⊤ ≤ (m.A V ⊤).comap Θ → ∀ f, IsIntegral (m.A V ⊤) f → IsIntegral (m.A V ⊤) (Θ f) :=
    fun Θ h f => m.integral_maps_forward Θ fun a r => isIntegral_algebraMap (x := (⟨_, h r⟩ : m.A V ⊤))
  rw [m.mem_B_iff_mem_Galois_and_integral, m.mem_B_iff_mem_Galois_and_integral, S.2.2.1]
  refine and_congr_right fun _ => ⟨fun h => Ψ.symm_apply_apply f ▸ i Ψ.symm.toRingHom (m.infl_bound_via_A (fun c r => ?_) fun j => ?_) _ h,
    i Ψ.toRingHom (m.infl_bound_via_A (fun c r => ?_) fun j => ?_) f⟩
  · have al := (mem_algebraicClosure_iff.1 c.2).algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
    obtain ⟨b, e, e'⟩ := algebra_map_image_under_ring_equiv S.1.1 ⟨σ.symm c, mem_algebraicClosure_iff.2 al⟩
    obtain rfl : b = c := Subtype.ext (e.trans (σ.apply_symm_apply _))
    refine (Ψ.symm_apply_eq.2 e'.symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.coeq_mem_span (by_contra fun n => ?_))
    have l : V.valuation (σ.symm b)⁻¹ < 1 := (normed_field_ideal_divisibility V).2 (.inr (by rwa [inv_inv]))
    have := V.valuation.map_add_lt (F _ ((V.valuation_le_one_iff _).1 l.le) al.inv) (show V.valuation ((σ.symm b)⁻¹ ^ q) < 1 by
      rw [map_pow]; exact pow_lt_one₀ zero_le l q0)
    rw [sub_add_cancel, map_inv₀ σ, σ.apply_symm_apply, normed_field_ideal_divisibility, inv_inv, inv_eq_zero] at this
    exact this.elim (fun z => n (by simp [z])) fun z => z r
  · exact (Ψ.symm_apply_eq.2 (S.2.1 j).symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.z_in_A_V_K V j)
  · obtain ⟨b, e, e'⟩ := algebra_map_image_under_ring_equiv S.1.1 c
    exact e'.symm.subst (motive := (· ∈ m.A V ⊤)) (m.coeq_mem_span (e ▸ valuation_lt_one_membership_valuation_bound_substitution (F _ r (mem_algebraicClosure_iff.1 c.2)) (pow_mem r q)))
  · exact (S.2.1 j).symm.subst (motive := (· ∈ m.A V ⊤)) (m.z_in_A_V_K V j)
theorem constant_series_small_valuation {σ : Type} {c : ℂ} (h : V.valuation c < 1) : theta_function_properties_trace_identities_and_valuation_bounds V (C c : MvPowerSeries σ ℂ) := fun a => by
  rw [coeff_C]; split_ifs; exacts [h, by simp]
theorem injectivity_implies_property (inj : good_point_characterization_derivations_valuations_frobenius) : valuation_membership_condition_valuation_frobenius_approximation := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l etale_and_subring
  have block_extract_lower_right := psi_preserves_membership (pow_ne_zero e G.1.ne_zero) F S
  obtain ⟨c, r⟩ := B.is_rat_of
  obtain ⟨e1, e2⟩ := secondary_main_result_valuation_bound_substitution inj T m V p G A l.1 l.2.1 etale_and_subring
  have i_two_ge_one : ∀ f ∈ m.B V A, lifting_data_pade_approximation_main V (τ (Φ (Ψ f))) := fun f h => convergence_preserved_under_phi G B (e1 x I τ c _ ((block_extract_lower_right f).2 h))
  have int_seq_to_bounded_denom := fun i => mem_power_series_subring_iff.2 (tau_preserves inj G c (m.z_in_A_V_K V i))
  have integer_matrix_one := (valuation_of_ev_equals_one G c).2
  have z0 : T.ev x (m.z (I 0)) ^ p ^ e ≠ 0 := pow_ne_zero _ fun z => by simp [z] at integer_matrix_one
  have mv : ∀ f ∈ m.B V A, V.valuation (T.ev x (Ψ f) - T.ev x f ^ p ^ e) < 1 := fun f h => by
    rw [S.2.2.2 f (m.mem_B_iff_mem_Galois_and_integral.1 h).1]; exact F _ (ev_maps_into_valuation c.1.1 h) (ev_is_algebraic_dense_approximation_module_transfer r f)
  obtain ⟨u, u0, u1, double_submodule_via_product⟩ : ∃ u ∈ power_series_subring_of_valuation V _, constantCoeff u = 1 ∧ ∀ i, theta_function_properties_trace_identities_and_valuation_bounds V (τ (Φ (m.z i)) * u - τ (m.z i) ^ p ^ e) := by
    obtain ⟨h, a1, a2⟩ := unit_in_restricted_map_range (mem_relation_subalgebra.2 ⟨(B.fr (I 0)).1, coeff_in_valuation_bound_substitution G c r _⟩) (by rw [c.2.2.1, evaluation_invariant_under_phi B, integer_matrix_one])
    have k : V.valuation (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e - 1) < 1 := by
      have := mv _ (m.integral_closure_top_le_B l.2.1 (m.z_in_A_V_K V (I 0)))
      rwa [div_sub_one z0, map_div₀, map_pow, integer_matrix_one, one_pow, div_one, ← congrArg (T.ev x · - _) (S.2.1 _)]
    have k' := constant_series_convergent (σ := Fin (T.n + 1)) (valuation_lt_one_membership_valuation_bound_substitution k (one_mem V))
    refine ⟨_, mul_mem (mul_mem (pow_mem (int_seq_to_bounded_denom (I 0)) (p ^ e)) (mem_power_series_subring_iff.2 k')) (mem_power_series_subring_iff.2 (mem_relation_subalgebra.1 a1).1), by
      rw [map_mul, map_mul, map_pow, c.2.2.1, constantCoeff_C, mul_div_cancel₀ _ z0, ← evaluation_invariant_under_phi B, ← c.2.2.1, ← map_mul, a2, map_one],
      fun i a => ?_⟩
    have := V.valuation.map_add_lt (strong_pred_mul_left (strong_pred_mul_left ((B.fr i).2 (I 0)) (mem_relation_subalgebra.1 a1).1) k' a)
      (strong_pred_mul_left (constant_series_small_valuation k) (mem_power_series_subring_iff.1 (pow_mem (int_seq_to_bounded_denom i) (p ^ e))) a)
    rw [← map_add] at this
    convert this using 3
    simp only [map_sub, map_mul, map_pow, map_one]
    linear_combination τ (m.z i) ^ p ^ e * C (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e) * a2
  obtain ⟨θ, t1⟩ := val_eval_in_subring (τ.comp (Φ : T.R →ₐ[algebraic_closure_Q_in_C] T.R)) u
  replace t1 : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → θ f = τ (Φ f) * u ^ j := t1
  have m1 : ∀ f : m.B V A, θ (Ψ f) ∈ power_series_subring_of_valuation V _ := fun f => by
    rw [eq_sum_co f.1, map_sum, map_sum]
    exact sum_mem fun j _ => t1 j _ (S.1.2.1 j _ (graded_map_coeff_is_graded _ j)) ▸ mul_mem (mem_power_series_subring_iff.2 (i_two_ge_one _ (coeff_in_bounded_ideal f.2 j))) (pow_mem u0 j)
  have double_poly_map : ∀ f : m.B V A, τ f ∈ power_series_subring_of_valuation V _ := fun f => mem_power_series_subring_iff.2 (e1 x I τ c _ f.2)
  have t2 : ∀ f, constantCoeff (θ f) = T.ev x f := fun f => by
    rw [eq_sum_co f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [t1 j _ (graded_map_coeff_is_graded f j), map_mul, map_pow, u1, one_pow, mul_one, c.2.2.1, evaluation_invariant_under_phi B]
  haveI := residue_field_char_p_valuation_bound_substitution G.1 (valuation_lt_one_valuation_bound_substitution G)
  haveI := Fact.mk G.1
  haveI := charP_of_injective_ringHom (C_injective (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V)) p
  haveI := NoZeroDivisors.to_isDomain (analytic_path_structure T (IsLocalRing.ResidueField V))
  let a₁ := (truncated_composition_in_kernel V _).comp (((θ).toRingHom.comp (Ψ.toRingHom.comp (m.B V A).subtype)).codRestrict _ m1)
  let τ' := ((τ).toRingHom.comp (m.B V A).subtype).codRestrict _ double_poly_map
  let a₂ := (iterateFrobenius _ p e).comp ((truncated_composition_in_kernel V _).comp τ')
  have relation_monotone_zero_level : ∀ f, a₁ f - a₂ f = truncated_composition_in_kernel V _ ((⟨_, m1 f⟩ : power_series_subring_of_valuation V _) - (⟨_, double_poly_map f⟩ : power_series_subring_of_valuation V _) ^ p ^ e) := fun f => by rw [map_sub, map_pow]; rfl
  have eqv : ∀ f, a₂ f = a₁ f ↔ theta_function_properties_trace_identities_and_valuation_bounds V (θ (Ψ f) - τ f ^ p ^ e) := fun f => by rw [eq_comm, ← sub_eq_zero, relation_monotone_zero_level, reduction_eq_zero_iff]; rfl
  have := e2 _ (RingHom.ker (constantCoeff (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V))) a₂ a₁ (RingHom.ker_ne_top _) (fun f h => by
      obtain ⟨y, k, q⟩ := m.infl_bound_via_A (S := (a₂.eqLocus a₁).map (m.B V A).subtype) (fun a t => ⟨⟨_, m.integral_closure_top_le_B l.2.1 (m.coeq_mem_span t)⟩, (eqv _).2 (by
        obtain ⟨b, e, e'⟩ := algebra_map_image_under_ring_equiv S.1.1 a
        change theta_function_properties_trace_identities_and_valuation_bounds V (θ (Ψ (algebraMap algebraic_closure_Q_in_C _ a)) - τ (algebraMap algebraic_closure_Q_in_C _ a) ^ _)
        rw [e', AlgHom.commutes, AlgHom.commutes, algebra_map_eq_C, algebra_map_eq_C, ← map_pow, ← map_sub, e]
        exact constant_series_small_valuation (F _ t (mem_algebraicClosure_iff.1 a.2))), rfl⟩) (fun i => ⟨⟨_, m.integral_closure_top_le_B l.2.1 (m.z_in_A_V_K V i)⟩, (eqv _).2 (by
        change theta_function_properties_trace_identities_and_valuation_bounds V (θ (Ψ (m.z i)) - _)
        rw [S.2.1, t1 1 _ (m.integer_matrix_one i), pow_one]; exact double_submodule_via_product i), rfl⟩) h
      exact (Subtype.ext q : y = f) ▸ k)
    (c.1.2.imp fun d k => ⟨k.1, fun f q => by
      obtain ⟨h, a1, a2⟩ := unit_in_restricted_map_range (mem_relation_subalgebra.2 ⟨mem_power_series_subring_iff.1 (double_poly_map f), coeff_in_valuation_bound_substitution G c r _⟩) (by rw [c.2.2.1, q, k.2])
      exact ((IsUnit.of_mul_eq_one (a := τ' f) ⟨h, mem_power_series_subring_iff.2 (mem_relation_subalgebra.1 a1).1⟩ (Subtype.ext a2)).map (truncated_composition_in_kernel V _)).map (iterateFrobenius _ p e)⟩) fun f => by
      rw [← neg_mem_iff, neg_sub, relation_monotone_zero_level, RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply, coeff_of_reduction, residue_zero_iff_valuation_lt_one_etale_ring_hom]
      change V.valuation (constantCoeff (θ (Ψ f) - τ f ^ p ^ e)) < 1
      rw [map_sub, map_pow, t2, c.2.2.1]; exact mv _ f.2
  refine ⟨block_extract_lower_right, fun j f h d => ⟨i_two_ge_one f h, fun i => ?_⟩⟩
  have w := (eqv ⟨f, h⟩).1 (RingHom.congr_fun this _)
  rw [t1 j _ (S.1.2.1 j f d)] at w
  have w_of_EE_identity := (reduction_eq_zero_iff (.mk _ (mem_power_series_subring_iff.2 (i_two_ge_one f h)) * Subtype.mk u u0 ^ j - Subtype.mk _ (double_poly_map ⟨f, h⟩) ^ p ^ e)).2 w
  have w_of_WEx_identity := (reduction_eq_zero_iff (.mk _ (mem_power_series_subring_iff.2 (B.fr i).1) * Subtype.mk u u0 - Subtype.mk _ (int_seq_to_bounded_denom i) ^ p ^ e)).2 (double_submodule_via_product i)
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (reduction_eq_zero_iff (Subtype.mk _ (int_seq_to_bounded_denom i) ^ (p ^ e * j) * Subtype.mk _ (mem_power_series_subring_iff.2 (i_two_ge_one f h)) -
    Subtype.mk _ (mem_power_series_subring_iff.2 (B.fr i).1) ^ j * Subtype.mk _ (double_poly_map ⟨f, h⟩) ^ p ^ e)).1 ?_
  simp only [map_sub, map_mul, map_pow, sub_eq_zero] at w_of_EE_identity w_of_WEx_identity ⊢
  rw [pow_mul, ← w_of_WEx_identity, ← w_of_EE_identity]; ring

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
