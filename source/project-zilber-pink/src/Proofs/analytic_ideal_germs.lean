import Proofs.polynomial_growth_bounds_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.W (prime_span_is_prime derivation_as_end Int is_good_basis irreducibility_and_nonzero theta_functoriality commutant_of_lie_element cartan_matrix_condition embedding_data_automorphic_transfer_framework p_adic_norm_formula section_data compatible_subring_structure symplectic_structure isomorphism_intertwining number_field_height_bounds_2 integrality_conditions_main over_morphism_component_properties denominators_bounded_by)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def eval_pair_in)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (analytic_at_subalgebra_matrix_regularity_and_sqrt)
open MvPolynomial (eval aeval IsHomogeneous)

theorem eval2_U_j_scaling {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} {k : ℕ} (h : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k))
    (t a : ℂ) (x : κ → ℂ) : P.eval₂ (eval (t • x)) (t ^ k * a) = t ^ (P.natDegree * k) * P.eval₂ (eval x) a := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 q))
  rw [solution_constraints.hom_preserves_smul (h m), e, Nat.add_sub_cancel_left]
  ring

section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
def structure_idempotent_commutation : Ideal (analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : Fin N → ℂ)) where
  carrier := {h | ∃ b : Fin m → (Fin N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, h.1 z = ∑ i, b i z * l i z}
  zero_mem' := ⟨0, fun _ => analyticAt_const, .of_forall fun _ => by simp⟩
  add_mem' := fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', fun i => (p i).add (p' i), (q.and q').mono fun z e =>
    (congrArg₂ (· + ·) e.1 e.2).trans (by simp [add_mul, Finset.sum_add_distrib])⟩
  smul_mem' := fun a _ ⟨b, p, q⟩ => ⟨fun i => a.1 * b i, fun i => AnalyticAt.mul a.2 (p i), q.mono fun z e =>
    (congrArg (a.1 z * ·) e).trans (by simp [Finset.mul_sum, mul_assoc])⟩
theorem twisted_bilinear_form_eval {f g : analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : Fin N → ℂ)} (h : ∀ᶠ z in 𝓝 0, f.1 z = g.1 z) :
    Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l) f = Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l) g :=
  Ideal.Quotient.eq.2 ⟨0, fun _ => analyticAt_const, h.mono fun z e => (sub_eq_zero.2 e).trans (by simp)⟩
theorem unit_of_q_unit {f : analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : Fin N → ℂ)} (h : f.1 0 ≠ 0) : IsUnit (Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l) f) :=
  .of_mul_eq_one (Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l) ⟨f.1⁻¹, AnalyticAt.inv f.2 h⟩) ((map_mul _ _ _).symm.trans ((twisted_bilinear_form_eval l (g := 1)
    (((AnalyticAt.continuousAt f.2).eventually_ne h).mono fun _ => mul_inv_cancel₀)).trans (map_one _)))
def origin_point (z : Fin N → ℂ) : analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : Fin N → ℂ) →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ z).comp (analytic_at_subalgebra_matrix_regularity_and_sqrt 0).val
theorem monic_poly_nilpotent_quotient {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} (p : P.Monic) {u : κ → analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : Fin N → ℂ)} {T : analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : Fin N → ℂ)}
    {s : κ → ℂ} (hu : ∀ i, u i - algebraMap ℂ _ (s i) ∈ structure_idempotent_commutation l) (t : T.1 0 = 0)
    (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun i => (u i).1 z) (T.1 z) = 0) : IsNilpotent (Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l) T) := by
  obtain ⟨r, r1, r2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (p.map (eval s)).ne_zero 0
  rw [Polynomial.C_0, sub_zero] at r1 r2
  have e := twisted_bilinear_form_eval l (f := P.eval₂ (aeval u).toRingHom T) (g := 0) (h.mono fun z q => (Polynomial.hom_eval₂ _ _ (origin_point z).toRingHom _).trans
    ((congrArg (P.eval₂ · _) (RingHom.ext (aeval_map_subtype_eq_aeval (origin_point z) u))).trans q))
  have e' := (Polynomial.hom_eval₂ P _ (Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l)).toRingHom T).symm.trans (e.trans (map_zero _))
  rw [show (Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l)).toRingHom.comp (aeval u).toRingHom = (algebraMap ℂ _).comp (eval s) from
    RingHom.ext fun Q => (aeval_map_subtype_eq_aeval (Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l)) u Q).trans ((congrArg (aeval · Q) (funext fun i =>
      Ideal.Quotient.eq.2 (hu i))).trans (aeval_map_subtype_eq_aeval (Algebra.ofId ℂ _) s Q).symm), ← Polynomial.eval₂_map, ← Polynomial.aeval_def, r1,
    map_mul, Polynomial.aeval_X_pow] at e'
  refine ⟨_, (IsUnit.mul_left_eq_zero ?_).1 e'⟩
  refine (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l)) T r).symm ▸ unit_of_q_unit l fun q => r2 (Polynomial.X_dvd_iff.2 ?_)
  rw [Polynomial.coeff_zero_eq_aeval_zero]
  exact (congrArg (Polynomial.aeval · r) t.symm).trans ((Polynomial.aeval_algHom_apply (origin_point 0) T r).trans q)
theorem power_of_coord_in_ideal {F : Fin N → analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : Fin N → ℂ)} {g : Matrix (Fin N) (Fin N) (analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : Fin N → ℂ))}
    (n : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l) (F j))) (h : ∀ j, ∀ᶠ z in 𝓝 0, (F j).1 z = ∑ i, z i * (g j i).1 z)
    (d : ∀ j i, fderiv ℂ (F j).1 0 (Pi.single i 1) = (1 : sq_matrix N ℂ) j i) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin N → ℂ) → ℂ,
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z := by
  let x : Fin N → analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : Fin N → ℂ) := fun j => ⟨fun z => z j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt 0⟩
  have g_at_base : (origin_point 0).mapMatrix g = 1 := Matrix.ext fun j i => by
    rw [← d, (EventuallyEq.fderiv_eq (h j)).trans (HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i 0).fun_mul
      (AnalyticAt.differentiableAt (g j i).2).hasFDerivAt).fderiv]
    simp [Pi.single_apply, origin_point]
  have u := unit_of_q_unit l (f := g.det) (((origin_point 0).map_det g).trans_ne (by rw [g_at_base, det_one]; exact one_ne_zero))
  have : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l) (x j)) := fun j => by
    refine (u.isNilpotent_unit_mul_of_commute_iff (.all _ _)).1 ?_
    rw [← map_mul, show g.det * x j = ∑ i, g.adjugate j i * (g *ᵥ x) i from
      congrFun ((smul_mulVec _ _ _).trans (congrArg _ (one_mulVec x))).symm j |>.trans
        (congrFun ((congrArg (· *ᵥ x) (adjugate_mul g).symm).trans (mulVec_mulVec _ _ _).symm) j), map_sum]
    refine isNilpotent_sum fun i _ => ?_
    rw [map_mul, ← twisted_bilinear_form_eval l (f := F i) (g := (g *ᵥ x) i) ((h i).mono fun z e => e.trans
      ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (map_sum (origin_point z) (fun p => g i p * x p) _).symm))]
    exact (Commute.all _ _).isNilpotent_mul_left (n i)
  choose μ hμ using this
  obtain ⟨ν, hν⟩ := Finite.exists_le μ
  exact ⟨ν, fun j => Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow (Ideal.Quotient.mkₐ ℂ (structure_idempotent_commutation l)) (x j) ν).trans
    (pow_eq_zero_of_le (hν j) (hμ j)))⟩
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {M w : ℕ} {y : vec_2 D.n ℝ} (c : chart_data_structure D)
theorem section_value_nonzero (mul_e2_eq_self : divisibility_base_property) {κ : Type} {s : vec_2 D.n ℝ → κ → ℂ} (p : 0 < M) (d : 3 ∣ M) (h : ∀ k f, D.symplectic_change_of_basis M (w * k) f → Int D.X Set.univ k f s)
    (hy : y ∈ D.X) : s y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, b⟩ := mul_e2_eq_self D M p d
  obtain ⟨k, wt⟩ : ∃ k, good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k := b.full
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := h k _ (power_preserves_property_diagonalization_polynomial_relations (componentwise_preserves_property wt i) w)
  refine (p1.map (eval 0)).ne_zero (Polynomial.funext fun a => ?_)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (a / θ y i ^ w) wt.1
  have := eval2_U_j_scaling (fun m => (p2 m).1) t (θ y i ^ w) (s y)
  rw [show P.eval₂ (eval (s y)) (θ y i ^ w) = 0 from two_pow_le_ack_three y hy, mul_zero, ht, z, smul_zero,
    div_mul_cancel₀ _ (pow_ne_zero w (show θ y i ≠ 0 from hi))] at this
  rw [Polynomial.eval_zero, Polynomial.eval_map]
  exact this
theorem tower_base_case_bounds (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (monomial_to_poly : group_action_analytic_solution.m_property) (mul_e2_eq_self : divisibility_base_property) (wz : transfer_structure_congruence.nonvanishing_jacobian_condition) (he : holomorphic_linear_decomposition_matrix_determinant_diophantine_approximation_2) {m : ℕ} {s : vec_2 D.n ℝ → Fin m → ℂ}
    (p : 0 < M) (d : 3 ∣ M) (w_is_grade_zero : 0 < w) (o : ∀ i, D.smooth_decay_condition (s · i)) (h : ∀ k f, D.symplectic_change_of_basis M (w * k) f → Int D.X Set.univ k f s) (hy : y ∈ D.X)
    {i₀ : Fin m} (n : s y i₀ ≠ 0) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin c.N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
      ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * p_lifts_to_ring y c (fun x => s y i₀ * s x i - s y i * s x i₀) z := by
  obtain ⟨r, θ, 𝒯, b⟩ := mul_e2_eq_self D M p d
  obtain ⟨k, wt⟩ : ∃ k, good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k := b.full
  obtain ⟨I, hI⟩ := (wz D M _ θ 𝒯 p d b c y hy).2
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ := translated_domain_properties c hy
  have analytic := fun f (a : D.smooth_decay_condition f) => pushforward_analytic_at_zero c monomial_to_poly hy (pullback_differentiable_on c a)
  have p_adic_prime_nonzero : ∀ f, p_lifts_to_ring y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (translated_domain_membership_and_identity c hy).2
  obtain ⟨A, hA⟩ : ∃ A, A * (of fun i => cons_vector_def c (fun x => θ x (I i)) y) = 1 := ⟨_, nonsing_inv_mul _ hI.isUnit⟩
  have main_upper_bound_expression := fun j => matrix_combination_preserves_modular_property (θ := fun x i => θ x (I i)) (fun i => componentwise_preserves_property wt (I i)) A j
  have ackermann_13 : ∀ j : Fin c.N, (A *ᵥ fun i => θ y (I i)) j.succ = 0 := fun j =>
    (congrFun₂ hA j.succ 0).trans (one_apply_ne j.succ_ne_zero)
  have : ∀ j : Fin c.N, ∃ g : Fin c.N → analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : Fin c.N → ℂ), ∀ᶠ z in 𝓝 0,
      p_lifts_to_ring y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z = ∑ i, z i * (g i).1 z := fun j => by
    obtain ⟨a, C, e, q⟩ := (main_upper_bound_expression j.succ).1
    obtain ⟨g, g1, g2⟩ := he _ _ (e + 1) _ one_le_I_one one_le_two_pow_nat positive_definite_preserved_by k_times_Co_le e.succ_pos (pullback_polynomial_growth_bound c hc ce hy a (C := |C|) fun x m => (q x m).trans
      (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (lam_ge_1 x) e.le_succ) (by positivity) (abs_nonneg C)))
    exact ⟨fun i => ⟨g i, pushforward_analytic_at_zero c monomial_to_poly hy (g1 i).1⟩, (one_le_I_one.eventually_mem k_times_Co_le).mono fun z m => by rw [g2 z m, p_adic_prime_nonzero, ackermann_13, zero_add]⟩
  choose g hg using this
  have s0 : ∀ᶠ z in 𝓝 0, p_lifts_to_ring y c (s · i₀) z ≠ 0 := (analytic _ (o i₀)).continuousAt.eventually_ne ((p_adic_prime_nonzero _).trans_ne n)
  have inverse_map_roundtrip := (analytic _ (o i₀)).inv ((p_adic_prime_nonzero _).trans_ne n)
  let t : analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : Fin c.N → ℂ) := s y i₀ • ⟨_, inverse_map_roundtrip⟩
  refine power_of_coord_in_ideal _ (F := fun j => ⟨_, analytic _ (main_upper_bound_expression j.succ).1.1⟩) (g := of g) (fun j => ?_) hg fun j i => ?_
  · obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := h k _ (power_preserves_property_diagonalization_polynomial_relations (main_upper_bound_expression j.succ) w)
    have := monic_poly_nilpotent_quotient (fun i => p_lifts_to_ring y c fun x => s y i₀ * s x i - s y i * s x i₀) p1 (u := fun i => t * ⟨_, analytic _ (o i)⟩)
      (T := t ^ k * ⟨_, analytic _ (main_upper_bound_expression j.succ).1.1⟩ ^ w) (s := s y) (fun i => ⟨Pi.single i (p_lifts_to_ring y c (s · i₀))⁻¹, fun i' => by
        rcases eq_or_ne i' i with rfl | q
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne q]; exact analyticAt_const, s0.mono fun z q => by
        rw [Finset.sum_eq_single i (fun _ _ q => by rw [Pi.single_eq_of_ne q]; exact zero_mul _) (by simp), Pi.single_eq_same]
        change s y i₀ * (p_lifts_to_ring y c (s · i₀) z)⁻¹ * p_lifts_to_ring y c (s · i) z - s y i =
          (p_lifts_to_ring y c (s · i₀) z)⁻¹ * (s y i₀ * p_lifts_to_ring y c (s · i) z - s y i * p_lifts_to_ring y c (s · i₀) z)
        field_simp⟩) (mul_eq_zero_of_right _ ((pow_eq_zero_iff w_is_grade_zero.ne').2
          ((p_adic_prime_nonzero fun x => (A *ᵥ fun i => θ x (I i)) j.succ).trans (ackermann_13 j))))
      ((one_le_I_one.eventually_mem k_times_Co_le).mono fun z m => (eval2_U_j_scaling (fun m => (p2 m).1) (t.1 z)
        (p_lifts_to_ring y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z ^ w) (s (c.pt (c.cd y + z)))).trans
        (mul_eq_zero_of_right _ (two_pow_le_ack_three _ (c.bij.1 _ m).1)))
    rw [map_mul, map_pow, map_pow] at this
    exact ((((unit_of_q_unit _ (f := t) (mul_ne_zero n (inv_ne_zero ((p_adic_prime_nonzero (s · i₀)).trans_ne n)))).pow k).isNilpotent_unit_mul_of_commute_iff
      (.all _ _)).1 this).of_pow
  · refine Eq.trans ?_ ((congrFun₂ hA j.succ i.succ).trans (by simp [one_apply]))
    have vec_val_fin_to_nat_valued := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      (analytic _ (b.jet_implies (I p)).1).differentiableAt.hasFDerivAt.const_mul (A j.succ p)
    refine (congrArg (fun l : _ →L[ℂ] ℂ => l (Pi.single i 1)) vec_val_fin_to_nat_valued.fderiv).trans ((ContinuousLinearMap.sum_apply _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun p _ => congrArg (fun l : _ →L[ℂ] ℂ => A j.succ p * l (Pi.single i 1)) (fderiv_chart_pullback c fun x => θ x (I p))

omit c in
theorem cons_vector (ch : N.arc_relation_property) (property_N : N.structural_axioms) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (fr : Lie.analytic_torsor_property) (lv : F.theta_abelian_variety_heights) (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (monomial_to_poly : group_action_analytic_solution.m_property)
    (block_embed : assignment_family) (matrix_map_subtype : graded_finite_generation.covering_condition_graded_module_integrality) (witt_trunc_lift : uniform_growth_bound) (wz : transfer_structure_congruence.nonvanishing_jacobian_condition) (he : holomorphic_linear_decomposition_matrix_determinant_diophantine_approximation_2) (mul_e2_eq_self : divisibility_base_property) (dg : holomorphic_ideal_membership) (property_embedding_monotone_in_R : series_convergence_and_approximation) : frame_orthogonality_property := fun n => by
  obtain ⟨c₁, -, H⟩ := property_embedding_monotone_in_R n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d w_is_grade_zero fs h k hk y hy g tau_f_in_valuation_ring => ?_⟩
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (section_value_nonzero mul_e2_eq_self p d h hy)
  obtain ⟨μ, hμ⟩ := tower_base_case_bounds c hc ce monomial_to_poly mul_e2_eq_self wz he p d w_is_grade_zero (fun i => (fs i).1.1) h hy n0
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ := translated_domain_properties c hy
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ one_le_I_one one_le_two_pow_nat positive_definite_preserved_by k_times_Co_le (by positivity) (fun i => by
    have f : D.symplectic_change_of_basis M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(symplectic_family_condition D).sub_mem ((symplectic_family_condition D).smul_mem (fs i).1 _)
      ((symplectic_family_condition D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := grow_function ch property_N cn block_embed matrix_map_subtype witt_trunc_lift p d f
    exact pullback_polynomial_growth_bound c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (lam_ge_1 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := block_diag_surjective_onto_scaled c hy (group_action_analytic_solution.bilinear_symplectic_bounds.max_distance c hc ce fr) g1
  have mG : shifted_finsupp_construction y c G ∈ symplectic_family_condition D := ⟨pushforward_satisfies_condition c g1.1, C, _, hC⟩
  have cone_membership_divisibility := (pushforward_analytic_at_zero c monomial_to_poly hy g1.1).differentiableAt
  have h_pderiv_analytic := ((pushforward_analytic_at_zero c monomial_to_poly hy (pullback_differentiable_on c tau_f_in_valuation_ring)).differentiableAt.fun_mul ((cone_membership_divisibility.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => p_lifts_to_ring y c g z * (G z ^ 2)⁻¹) 0 = a at h_pderiv_analytic
  have dA : Differentiable ℂ fun z => p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := positive_definite_preserved_by.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (translated_domain_membership_and_identity c (x := x) (f := 0) m).1)
  have A_j_le_F : shifted_finsupp_construction y c (fun z => p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ symplectic_family_condition D :=
    ⟨pushforward_satisfies_condition c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => chart_pullback_eval c (y := y) (G := fun z => p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖shifted_finsupp_construction y c (fun z => p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize shifted_finsupp_construction y c (fun z => p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at A_j_le_F hA hC'
  have mul_height_exp_bound_algebraic_dependence_transfer_3 := mul_mem (_root_.pow_mem mG 2) A_j_le_F
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := H D hn M ((derivation_as_end D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d mul_height_exp_bound_algebraic_dependence_transfer_3.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : derivation_as_end D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (s x) (s y) → ∀ γ ∈ D.tag_of M, multiplicative_action_instance γ x ≠ y → shifted_finsupp_construction y c G (multiplicative_action_instance γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) m
    refine eta2_over_eta3_cubed _ (translated_domain_membership_and_identity c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(translated_domain_membership_and_identity c m').2, show s (multiplicative_action_instance γ x) j = _ from (fs j).2 γ i x m, show s (multiplicative_action_instance γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have integer_matrix_one : ∀ γ : D.tag_of M, γ ≠ 1 → shifted_finsupp_construction y c G (multiplicative_action_instance γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (of_card_le_r lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D 1 k f x = f x := fun f x m => by
    rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, gl_rep_one, show integer_cast_bound_at_level D 1 = 1 from gl_int_to_matrix_R_one, unit_element_one cn m, one_pow, div_one]
  have p_adic_prime_nonzero : ∀ f, p_lifts_to_ring y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (translated_domain_membership_and_identity c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [integer_matrix_one γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← p_adic_prime_nonzero A, hA _ k_times_Co_le, shifted_finsupp_construction, sub_self, map_zero, add_zero, p_adic_prime_nonzero]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image c hc ce v
    have submatrix_2 := fun γ : D.tag_of M => fun f m => ((chart_existence_implies_algebra_closure cn matrix_entry_bound_conjTranspose lv D).2.2 γ k f (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition γ.2)).1 m
    have fd : ∀ f, D.smooth_decay_condition f → prime_span_is_prime D (c.B *ᵥ u) f y = fderiv ℂ (p_lifts_to_ring y c f) 0 u := fun f o => by rw [pderiv_equals c o hy, fderiv_chart_pullback]
    have relation_monotone_zero_level := fun f (o : D.smooth_decay_condition f) => (pushforward_analytic_at_zero c monomial_to_poly hy (pullback_differentiable_on c o)).differentiableAt.hasFDerivAt
    refine ((l_fixes_vector_c y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (submatrix_2 γ _ mul_height_exp_bound_algebraic_dependence_transfer_3).1, (((relation_monotone_zero_level _ (analytic_invariant_under_group c (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition γ.2) mG).1).pow 2).fun_mul (relation_monotone_zero_level _ (submatrix_2 γ _ A_j_le_F).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (p_lifts_to_ring y c (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k (shifted_finsupp_construction y c G ^ 2 * A))) _ 0).fderiv,
        p_adic_prime_nonzero, integer_matrix_one γ q]
      simp
    rw [fd _ (submatrix_2 1 _ mul_height_exp_bound_algebraic_dependence_transfer_3).1, fd _ tau_f_in_valuation_ring, ((cone_membership_divisibility.hasFDerivAt.pow 2).fun_mul h_pderiv_analytic |>.congr_of_eventuallyEq
      ((cone_membership_divisibility.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (p_lifts_to_ring y c g) _ 0).fderiv,
      ((cone_membership_divisibility.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((one_le_I_one.eventually_mem k_times_Co_le).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (chart_pullback_eval c m) (hA z m))) :
          HasFDerivAt (p_lifts_to_ring y c (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (1 : D.tag_of M) k (shifted_finsupp_construction y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one]⟩]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
