import Proofs.dense_predicate_transfer
import Proofs.valuation_preservation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.P hiding tower_10_pow_100
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2 norm_injective)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat map_matrix_adjoint_commutes congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class zero_ring_subsingleton set_antitone_in_M)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data growth_param_conditions le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli has_good_index multiplicative_submultiplicative)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d M N j e : ℕ} {v : transcendental_witness p} {V : ValuationSubring ℂ} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {g g' : T.G}
  {γ γ' : gl_int D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ} {E : sq_matrix D.n ℂ} {c y y' : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n}

theorem self_adjoint_in_E_is_integral (h : o.mat g = map_int_to_rat γ.1) (k : o.mat g' = map_int_to_rat γ'.1) : o.mat (g * g') = map_int_to_rat (γ * γ').1 := by rw [map_mul, h, k, ← mul_integral_extension_automorphism_2]; rfl
theorem mat_inv_preserves_representation (h : o.mat g = map_int_to_rat γ.1) : o.mat g⁻¹ = map_int_to_rat γ⁻¹.1 :=
  left_inv_eq_right_inv (a := map_int_to_rat γ.1) (by rw [← h, ← map_mul, inv_mul_cancel, map_one]) (gl_int_to_matrix_R_inv (R := ℚ) γ).1
theorem mat_pow_preserves_representation (h : o.mat g = map_int_to_rat γ.1) (n : ℕ) : o.mat (g ^ n) = map_int_to_rat (γ ^ n).1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one]; exact norm_one_integral_extension_automorphism.symm
  | succ n i => rw [pow_succ, pow_succ]; exact self_adjoint_in_E_is_integral i h
theorem pr_action_via_representation (h : o.mat g = map_int_to_rat γ.1) (x : T.X) : o.pr (g • x) = multiplicative_action_instance γ (o.pr x) := by rw [o.eqv, h, hom_group_action_equiv]
theorem pr_scalar_invariance (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem pr_maps_into_D_X_representation_galois_scaled_hom (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem mat_image_characterization (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.tag_of M, o.mat g = map_int_to_rat γ.1 := by simpa using is.tag_of g
theorem mat_image_surjectivity (is : Is o 1 C M m) (h : γ ∈ D.tag_of M) : ∃ g ∈ m.Γ, o.mat g = map_int_to_rat γ.1 :=
  let ⟨g, e⟩ := (o.inj.2 _).2 (set_member_has_divisor h); ⟨g, (mat_image_characterization is).2 ⟨γ, h, e⟩, e⟩
theorem positive_d (D : data_bundle_almost_complex_lattice_automorphic) : multiplier_structure D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩
theorem sub_fin_succ (inverse_determinant_scalar : germ_bijection_existence) (C : D.galois_descent_data_approximation_admissibility) : ∃ (T : structure_equiv_lift) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := inverse_determinant_scalar D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨⟨1, positive_d D⟩, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem unit_trivial_if_ev_invariant {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 := by
  obtain ⟨c, k, n⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.degree_eq_e.1.ne (by simpa using m.degree_eq_e.2 _ k))
  exact Units.ext ((mul_eq_right₀ (n i r)).1 (by simpa using (m.integer_matrix_one i t x).symm.trans (h i)))
theorem coprime_from_set_membership {n : ℕ} (hp : p.Prime) (h : N ∈ admissible_moduli n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem coprime_implies_positive_representation_galois_scaled_hom (hp : p.Prime) (h : N.Coprime p) : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hp.one_lt.ne' (by simpa using h))
theorem teichmuller_map_one (inj : good_point_characterization_derivations_valuations_frobenius) (G : hypothesis_structure_nonzero_weights m V p) {I τ} (c : bounded_spectrum_degree m V x I τ) (r : m.rational_point_def algebraic_closure_Q_in_C x) : special_point_condition m V (p ^ 0) 1 1 AlgEquiv.refl x I τ :=
  ⟨⟨c, r⟩, ⟨fun _ _ => by simp, by simp⟩, fun i => ⟨tau_preserves inj G c (m.z_in_A_V_K V i), fun j a => by simp [mul_comm]⟩⟩
def galois_fixed_prop (C : D.galois_descent_data_approximation_admissibility) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) ∧
  ∀ y y' u, C.is_Galois_equivariant_pair σ y y' u → ∃ Ψ, group_action_on_matroid C o m 3 σ u Ψ
theorem existence_of_galois_fixed_field (is : Is o 1 C 3 m) (r : m.rational_point_def algebraic_closure_Q_in_C x) : ∃ K : filtration_structure_filtration_weight_decomposition, FiniteDimensional ℚ K ∧ m.rational_point_def K x ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) →
    ∀ x', m.rational_point_def K x' → galois_fixed_prop C o m x' σ := by
  obtain ⟨ζ, a, h⟩ := is.property_under_scaling
  refine ⟨.adjoin ℚ (Set.range fun i : Option m.κ => i.elim ζ fun i => T.ev x (m.z i)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 (Option.forall.2 ⟨a.isIntegral, fun i => (mem_algebraicClosure_iff.1 (r i)).isIntegral⟩)),
    fun i => IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩, fun σ f x' k => ⟨fun i => f _ (k i), fun y y' u n => ?_⟩⟩
  simpa only [group_action_on_matroid, hom_identity_action, Matrix.one_mul, Matrix.mul_one] using
    h σ y y' u (f _ (IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩)) n (C.wf _ _ _ _ n).2.2.1
def structure_special_element_closure_congruence (C : D.galois_descent_data_approximation_admissibility) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) (v : transcendental_witness p) : Prop := ∀ σ y y' u Ψ (N : ℕ) j A, C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n 3 (u 3) 1 →
  group_action_on_matroid C o m 3 σ u Ψ → N.Coprime p → subgroup_from_gamma_mat v o (3 * N) j A → (∀ f, Ψ f ∈ T.span_implies A ↔ f ∈ T.span_implies A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.span_implies A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → is_vanishing_on_set v N j (map_int_to_rat (u (N * p ^ j)) * o.mat d) (o.mat d' * map_int_to_rat (u (N * p ^ j)))
section
variable (P : good_pair_structure_good_pair_approximation D E) (i : lifting_condition_teichmuller_lift_congruence v E)
include P i
theorem mat_eq_implies_membership (l : subgroup_from_gamma_mat v o N j A) (g : T.G) : ∀ γ ∈ D.tag_of (N * p ^ j), o.mat g = map_int_to_rat γ.1 → g ∈ A := fun γ h e =>
  (l g).2 ⟨γ, ⟨set_antitone_in_M (Dvd.intro _ rfl) h, norm_one_integral_extension_automorphism (n := D.n) ▸ (relation_from_congruence P i (unit_in_set_implies_coprime h)).2⟩, e⟩
theorem equivalence_factorization (hp : p.Prime) (triangular_action_conditions : 0 < N) (k : transfer_structure_congruence.approx_sequence u) {α} :
    is_vanishing_on_set v N j α (map_int_to_rat (u (N * p ^ j))) ↔ Eqv p N α (map_int_to_rat (u N)) ∧ bounded_prime_predicate v D j α (map_int_to_rat (u (p ^ j))) := by
  have z := Nat.mul_pos triangular_action_conditions (pow_pos hp.pos j)
  have a := equiv_implies_eqv (l := p) (k N _ z (Dvd.intro _ rfl))
  have b := (equiv_int_matrix_implies_p_pow_divisibility (v := v) (k (p ^ j) _ z (Dvd.intro_left _ rfl))).r i.1
  rw [is_vanishing_on_set, mask_eq_zero_iff P i, mask_eq_zero_iff P i]
  exact and_congr ⟨fun h => equiv_trans_inner_product_convergence h (equiv_symm_inner_product_convergence a), fun h => equiv_trans_inner_product_convergence h a⟩
    ⟨fun h => (h.add b.neg_2).of_exists_and_bound (by noncomm_ring), fun h => (h.add b).of_exists_and_bound (by noncomm_ring)⟩
theorem equivariance_implies (hp : p.Prime) (mk : structure_special_element_closure_congruence C o m v) (f : galois_fixed_prop C o m x σ) (n : C.is_Galois_equivariant_pair σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : subgroup_from_gamma_mat v o (3 * N) j A) (le : A ≤ m.Γ) {Ψ} (a : group_action_on_matroid C o m 3 σ u Ψ) : pushforward_x m σ Ψ A x := by
  obtain ⟨s, h⟩ := a.2.2 _ A (Nat.mul_pos (Nat.mul_pos three_pos (coprime_implies_positive_representation_galois_scaled_hom hp k)) (pow_pos hp.pos j)) (mat_eq_implies_membership P i l) x x u n congruent_mod_N_refl
  obtain rfl := unit_trivial_if_ev_invariant (t := s) fun i => by rw [← f.1, ← h _ (fixed_point_in_span le (m.z_in_gamma_invariant i)), a.2.1]
  exact ⟨a.1, a.2.1, (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).1, by rwa [one_smul] at h⟩
theorem conjugate_subalgebra_exists (local_chart_and_good_point_imply_subgroup_intersection : subgroup_intersection_property) (is : Is o 1 C 3 m) (G : hypothesis_structure_nonzero_weights m v.V p) (cp : m.integrality_expansion v.V) (mk : structure_special_element_closure_congruence C o m v) {s Φ I τ}
    (B : special_point_condition m v.V (p ^ e) s g Φ x I τ) (F : function_definable v.V (p ^ e) σ) (f : galois_fixed_prop C o m x σ) (n : C.is_Galois_equivariant_pair σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : subgroup_from_gamma_mat v o (3 * N) j A) (L : OpSubgroupStructure m A) (etale_and_subring : m.frame_structure_pade_approximation_main v.V A) : compatible_data v 3 (fintype_index m m g).factorial N j (o.mat g) u := fun γ h => by
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  obtain ⟨g₀, r, q⟩ := mat_image_surjectivity is h
  obtain ⟨d, d1, d2, d3⟩ := local_chart_and_good_point_imply_subgroup_intersection T m v.V p G e s g Φ x I τ σ Ψ A B F (equivariance_implies P i G.1 mk f n k l L.2.1 a) L etale_and_subring cp g₀ r
  obtain ⟨b, -, bound_iterated⟩ := (mat_image_characterization is).1 d1.1
  obtain ⟨b', -, k_leq_R_bound⟩ := (mat_image_characterization is (g := g * d * g⁻¹)).1 d1.2
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := (l _).1 d2
  obtain rfl : b⁻¹ * γ ^ _ = w := Units.ext (norm_injective ((self_adjoint_in_E_is_integral (mat_inv_preserves_representation bound_iterated) (mat_pow_preserves_representation q _)).symm.trans w_of_WEx_identity))
  have := (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).2 d d1.1 _ d1.2 d3
  refine ⟨b, b', ⟨set_antitone_in_M (Dvd.intro_left _ rfl) w_of_EE_identity.1, w_of_EE_identity.2⟩, show map_int_to_rat b'.1 * _ = _ * map_int_to_rat b.1 from ?_, ?_⟩
  · rw [← bound_iterated, ← k_leq_R_bound, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rwa [bound_iterated, show o.mat ((MulAut.conj g).toMonoidHom d) = _ from k_leq_R_bound] at this
end
theorem integral_eigenvalue_implies_lattice {ι : Type} (b : Module.Basis ι ℂ (vec_2 D.n ℂ)) {h} (a : h ∈ cons_bit 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    centralizing_element 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem field_ring_existence (G : hypothesis_structure_nonzero_weights m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), divisibility_structure r := by
  obtain ⟨-, _, _, _, -, h⟩ := G
  haveI := h.p_prime_in_ring
  refine ⟨FractionRing (m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤), inferInstance, (algebraMap (m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤) _).comp (Ideal.Quotient.mk _), fun a =>
    (map_eq_zero_iff _ (IsFractionRing.injective (m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem divisor_inheritance {h δ} (k : M ∣ N) (t : toroidal_decomposition_data v 𝔱 N h δ) : toroidal_decomposition_data v 𝔱 M h δ := ⟨t.1, t.2.1, eqv_of_dvd k t.2.2.1, t.2.2.2⟩
theorem three_ne : contraction_like_map fun p _ => p ≠ 3 := ab_monotone_implication (dense_coprime_condition three_pos) fun p _ _ h => by rintro rfl; simp at h
theorem main_existence_theorem_representation_galois_scaled_hom (inj : good_point_characterization_derivations_valuations_frobenius) (main_result_step_three : m_def_11) (product_ratio_from_injectivity_and_comparison : product_ratio_condition) (submonoid_element_is_nonsingular : uniformly_expressible_family) (tor : existence_x) (t1 : p_adic_multiplicativity_property_valuation_frobenius_approximation) (theta_log_map : m_def_3) (one : One D 𝔱) (ρ : triangular_group_structure D 𝔱)
    (is : Is o 1 C 3 m) : ∃ x, o.pr x = D.y₀ ∧ m.rational_point_def algebraic_closure_Q_in_C x ∧ (contraction_like_map fun p v => hypothesis_structure_nonzero_weights m v.V p ∧ m.integrality_expansion v.V ∧ m.triplet_structure v.V x) ∧ group_action_analytic_solution fun p v =>
      ∃ δ, weight_decomposition_data v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, bounded_spectrum_degree m v.V (t • x) I τ → m.rational_point_def algebraic_closure_Q_in_C (t • x) → ∃ s Φ, special_point_condition m v.V p s δ Φ (t • x) I τ) ∧
        ∀ (N : ℕ) j A, N.Coprime p → subgroup_from_gamma_mat v o (3 * N) j A → OpSubgroupStructure m A → m.frame_structure_pade_approximation_main v.V A := by
  obtain ⟨K, d, x, _, d0, one_point_to_k, r, h⟩ := main_result_step_three D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is
  have r' : m.rational_point_def algebraic_closure_Q_in_C x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, r i⟩ : K)).algHom K.val)
  refine ⟨x, one_point_to_k, r', ab_monotone_implication (ab_iff_val_membership h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, isUnit'_monotone (isUnit'_conj (isUnit'_conj (finite_dim_number_field_valuation K)
    (tor D _ 𝔱 (3 * d) one.1 (by positivity))) (unit_predicate_implies_finite_dim_field_lift (dense_intersection (dense_intersection (ab_iff_val_membership h) three_ne)
      ((theta_log_map D C 3 T o m three_pos dvd_rfl is).2.2 _ 𝔱 one.1)))) ?_⟩
  rintro p v hp ⟨⟨sp, tr⟩, ⟨⟨G, -, pt, -, h⟩, two_pow_le_ack_three⟩, theta_log_map⟩
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (integral_eigenvalue_implies_lattice ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r, R⟩ := field_ring_existence G
  obtain ⟨s, Φ, φ, f1, f2⟩ := h sp v.lt κ r δ R h'
  have b := product_ratio_from_injectivity_and_comparison T m m v.V p κ κ r r G G R R x s δ Φ φ f1 f2
  have k : ∀ L : List (Fin T.n), let a := (L.map fun j => ρ.e (ρ.J (j.cast o.can.2), 1)).sum
      (a ∈ cons_bit 𝔱 ∧ ∀ i, ∃ l : ℤ, ad D.L ℂ a *ᵥ ρ.e i = (l : ℂ) • ρ.e i) ∧ toroidal_decomposition_data v 𝔱 3 a (o.mat (L.map δ).prod) := fun L => by
    induction L with
    | nil => exact ⟨⟨zero_mem _, fun i => ⟨0, by simp [ad_zero_simultaneous_diagonalization_lie]⟩⟩, by
        rw [List.map_nil, List.map_nil, List.prod_nil, map_one, List.sum_nil]
        refine ⟨⟨0, by simpa using positive_d D⟩, fun a _ => one_mulVec a, eqv_is_reflexive, fun y k l y0_in_domain_X a b => ?_⟩
        rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec, eq_comm, smul_eq_zero_iff_left y0_in_domain_X, Int.cast_eq_zero] at a
        rw [one_integral_extension_automorphism, one_mulVec] at b
        rw [a, ← smul_left_injective ℂ y0_in_domain_X ((one_smul ℂ y).trans b), map_one, zpow_zero]⟩
    | cons j L k =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact ⟨⟨add_mem (ρ.tor _) k.1.1, fun i => let ⟨l, a⟩ := w (ρ.J (j.cast o.can.2)) i; let ⟨l', b⟩ := k.1.2 i
        ⟨l + l', by rw [ad_additive_adjoint_structure_constants, add_mulVec, a, b, Int.cast_add, add_smul]⟩⟩, ((t1 D _ 𝔱 one.1).2 p v 3 _ _ _ _ hp two_pow_le_ack_three
          (integral_eigenvalue_implies_lattice ρ.e (ρ.tor _) (w _)) (integral_eigenvalue_implies_lattice ρ.e k.1.1 k.1.2) (divisor_inheritance (Dvd.intro _ rfl) (h' j)) k.2).1⟩
  have ty : weight_decomposition_data v D.y₀ 𝔱 (o.mat (List.ofFn δ).prod) := by
    have := (k (List.finRange _)).2
    rwa [← Fin.sum_univ_def, ← List.ofFn_eq_map, show ∑ i : Fin T.n, ρ.e (ρ.J (i.cast o.can.2), 1) = Complex.I • unit_conjugate D.y₀ from
      ((finCongr o.can.2).sum_comp fun j => ρ.e (ρ.J j, 1)).trans ρ.specialized_chart_implication.symm] at this
  refine ⟨_, ty, b, fun N j A c l L => ?_⟩
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 ((one_smul ℂˣ x).symm ▸ pt : m.triplet_structure v.V ((1 : ℂˣ) • x))
  obtain ⟨s', Φ', B⟩ := b 1 I τ t ((one_smul ℂˣ x).symm ▸ r')
  exact submonoid_element_is_nonsingular T m v.V p G _ _ _ _ _ _ A B L (theta_log_map N j A _ c l ty)
theorem from_hypotheses_representation_galois_scaled_hom_3 (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) : main_theorem_implication_chain_A := by
  intro _ poly_size_bound inverse_determinant_scalar to_witness _ inj roots main_result_step_three product_ratio_from_injectivity_and_comparison submonoid_element_is_nonsingular local_chart_and_good_point_imply_subgroup_intersection tor fixed_point_and_prime_existence_result _ _ t1 theta_log_map main_result_filtration_conjugation_approximation main_result_adic_matrix_approximation D C 𝔱 one
  obtain ⟨ρ⟩ := roots D 𝔱 one
  obtain ⟨T, o, m, is⟩ := sub_fin_succ inverse_determinant_scalar C
  obtain ⟨x, one_point_to_k, r, h1, h2⟩ := main_existence_theorem_representation_galois_scaled_hom inj main_result_step_three product_ratio_from_injectivity_and_comparison submonoid_element_is_nonsingular tor t1 theta_log_map one ρ is
  obtain ⟨K, _, indexed_elem, fx⟩ := existence_of_galois_fixed_field is r
  obtain ⟨E, P, h3⟩ := existence_of_commuting_projection term_soudpy e2 poly_size_bound D
  have h := dense_intersection (dense_intersection (dense_intersection h1 h3) (dense_intersection (fixed_point_and_prime_existence_result.1 K ‹_›) three_ne))
    (dense_intersection (theta_log_map D C 3 T o m three_pos dvd_rfl is).2.1 (main_result_filtration_conjugation_approximation D C 3 T o m three_pos dvd_rfl is))
  choose N₀ triangular_action_conditions cm using fun g : T.G => main_result_adic_matrix_approximation D 3 _ three_pos dvd_rfl (fintype_index m m g).factorial_pos one.2.1
  rw [← one_point_to_k] at h2 ⊢
  refine ⟨ab_monotone_implication (dense_intersection h (ab_iff_val_membership (constant_positive_in_set D.n (triangular_action_conditions 1)))) ?_, isUnit'_monotone (isUnit'_conj (unit_predicate_implies_finite_dim_field_lift h) (isUnit'_conj h2 (finite_dim_number_field_valuation K))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, two_pow_le_ack_three⟩, theta_log_map, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u n).1
    obtain ⟨A, l, L, fintype_index, -⟩ := theta_log_map _ 0 (coprime_from_set_membership hp (set_closed_under_mul_representation_galois_scaled_hom a al))
    have := (cm 1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using positive_d D) (by rw [map_one]; exact eqv_is_reflexive) two_pow_le_ack_three wf (poly_size_bound D C σ _ _ u n)).1 M a.1
      (conjugate_subalgebra_exists P i local_chart_and_good_point_imply_subgroup_intersection is G cp mk (teichmuller_map_one inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x indexed_elem) n (coprime_from_set_membership hp (set_closed_under_mul_representation_galois_scaled_hom a al)) l L
        (to_witness T m v.V p G A L (fintype_index rfl (set_closed_under_mul_representation_galois_scaled_hom a al))))
    exact ⟨by simpa using this, norm_one_integral_extension_automorphism (n := D.n) ▸ relation_at_zero_level P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, two_pow_le_ack_three⟩, theta_log_map, mk⟩, ⟨δ, ty, b, etale_and_subring⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, special_point_condition m v.V (p ^ e) s g Φ x I τ → multiplier_structure D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, function_definable v.V (p ^ e) σ → ∀ a ∈ K, σ a = a) → right_divisibility v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, shift_two⟩ := Nat.exists_eq_pow_mul_and_not_dvd (triangular_action_conditions g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → compatible_data v 3 (fintype_index m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := theta_log_map N j c; conjugate_subalgebra_exists P i local_chart_and_good_point_imply_subgroup_intersection is G cp mk B F (fx σ (f σ F) x indexed_elem) n c l L (etale_and_subring N j A c l L)
    have := cm g p v w N₁ k _ u u' hp shift_two hk ev two_pow_le_ack_three wf (poly_size_bound D C σ _ _ u n)
    exact (equivalence_factorization P i hp (coprime_implies_positive_representation_galois_scaled_hom hp a) (galois_equivariant_pair_implies_approx_sequence n)).2 ⟨this.1 M (coprime_implies_positive_representation_galois_scaled_hom hp a) (c _ 0 (a.mul_left ((hp.coprime_iff_not_dvd.2 n1).symm))),
      this.2 (fun j => c 1 j (Nat.coprime_one_left p)) j⟩
  have kappa_injective := key 0 _ _ _ 0 (teichmuller_map_one inj G t r) (by simpa using positive_d D) (by rw [map_one]; exact eqv_is_reflexive) fun σ F =>
    f σ (.inl (by simpa using F))
  refine ⟨by simpa using kappa_injective, fun δ' ty' => ?_⟩
  have cc := t1 D _ 𝔱 (one_point_to_k ▸ one.1 : growth_param_conditions D (o.pr x) 𝔱)
  obtain rfl := (cc.2 p v 3 _ _ _ _ hp two_pow_le_ack_three cc.1 cc.1 ty ty').2 dvd_rfl rfl
  obtain ⟨s, Φ, B⟩ := b 1 I τ (by rwa [one_smul]) (by rwa [one_smul])
  simpa using key 1 s δ Φ _ (by simpa using B) ty.1.choose_spec ty.2.2.1 fun σ F => f σ (.inr ⟨sp, by simpa using F⟩)

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
