import Proofs.lie_algebra_weight_support
import Proofs.eigenvalue_ideal_matrix

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.M
open MvPowerSeries almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.L Matrix Ideal.Quotient Topology
open Filter hiding mk map_map

theorem ring_hom_preserves_inverses_of_units {R B : Type} [CommRing R] [CommRing B] {f f' : R →+* B} (u : Rˣ) (h : f u = f' u) : f u⁻¹.1 = f' u⁻¹.1 :=
  (u.isUnit.map f).mul_left_cancel (by rw [← map_mul, h, ← map_mul, u.mul_inv, map_one, map_one])
open Polynomial in
theorem integral_element_derivation_vanishes {O R : Type} [CommRing O] [IsDomain O] [CharZero O] [CommRing R] [IsDomain R] {o : O →+* R} (i : ∀ a, o a = 0 → a = 0)
    {a : O} (h : IsIntegral ℤ a) (d : Derivation ℤ R R) : d (o a) = 0 := by
  have e : ∀ P : ℤ[X], aeval (o a) P = o (aeval a P) := aeval_algHom_apply o.toIntAlgHom a
  have := d.map_aeval (minpoly ℤ a) (o a)
  rw [e, e, minpoly.aeval, map_zero, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left fun z => (degree_derivative_lt (minpoly.ne_zero h)).not_ge
    (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (mt derivative_eq_zero.1 (minpoly.natDegree_pos h).ne') (i _ z))

variable {D : data_bundle_almost_complex_lattice_automorphic} {differential_matrix_data : D.galois_descent_data_approximation_admissibility} {s : approx_condition_A} {K : IntermediateField ℚ ℂ} {N : ℕ} {g : matrix_degree_bounded.tale_data_structure differential_matrix_data s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ : g.R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ} {Y G : sq_matrix s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)} {W : vec_2 s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)} {x : g.R →+* ℂ} {η : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds τ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l}
section
variable {B B' : Type} [CommRing B] [CommRing B'] (j : ℂ →+* B) {q q' Y : sq_matrix s.s.N B} {Z W : vec_2 s.s.N B}
theorem congruence_compatible_with_ring_hom (a : main_arithmetic_geometry_results s.H s.μ Λ Z) (f : B →+* B') : main_arithmetic_geometry_results s.H s.μ Λ (f ∘ Z) := fun i e => a i fun z => e ((congrArg f z).trans (map_zero f))
theorem neg_preserves_membership (a : main_arithmetic_geometry_results s.H s.μ Λ Z) : main_arithmetic_geometry_results s.H s.μ ⊤ (-Z) := fun i e => ⟨(a i (neg_ne_zero.1 e)).1, trivial⟩
theorem one_satisfies_congruence : strict_weight_vanishing s.H s.μ (1 : sq_matrix s.s.N B) := fun _ _ l => one_apply_ne fun e => l.ne (e ▸ rfl)
theorem ad_eq_implies_ex_eq (a : parabolic_automorphism_structure s.H.L q) (e : q * q' = 1) (Z : vec_2 s.s.N B) : ex s.H (q *ᵥ Z) = q * ex s.H Z * q' := by
  simp only [ex, a.ad_linear_expansion e, mul_add, add_mul, mul_one, e, sq, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc q' q, mul_eq_one_comm.1 e, one_mul]
include j
theorem congruence_cancellation (a : weight_condition_and_lattice_diff s.H ⊤ q) (f : strict_weight_vanishing s.H s.μ q) (l : main_arithmetic_geometry_results s.H s.μ ⊤ Z) (h : strict_weight_vanishing s.H s.μ (q * ex s.H Z)) : Z = 0 :=
  ((h_mu_property j).tower_one_lower_bound a ((h_mu_property j).pred_implies_unit_det a f)).unique ⟨l, h⟩ ⟨fun _ e => (e rfl).elim, by simpa [ex, ad_zero_simultaneous_diagonalization_lie] using f⟩
theorem iterated_power_tower_bounded_height_finiteness (a : weight_condition_and_lattice_diff s.H ⊤ q) (f : strict_weight_vanishing s.H s.μ q) (l : main_arithmetic_geometry_results s.H s.μ Λ Z) (l' : main_arithmetic_geometry_results s.H s.μ ⊤ W) (h : strict_weight_vanishing s.H s.μ (Y * ex s.H W))
    (h' : strict_weight_vanishing s.H s.μ (ex s.H (-Z) * q * ex s.H W)) : strict_weight_vanishing s.H s.μ (Y * ex s.H (q⁻¹ *ᵥ Z)) := by
  have e := nonsing_inv_mul _ (bounded_det_F a)
  rw [ad_eq_implies_ex_eq (action_inverse_id a).1.2 e, ← mul_assoc]
  refine relation_mul_limit_integral_valuation (cancel_2 h' (bounded_det_F (bounded_mul_F (bounded_mul_F ((h_mu_property j).ex_mul_vec_eq_id (neg_preserves_membership l)) a) ((h_mu_property j).ex_mul_vec_eq_id l'))).isRegular ?_) f
  simp only [mul_assoc]
  rwa [← mul_assoc (ex s.H Z), mul_eq_one_comm.1 ((h_mu_property j).ex_negation_inverse l), one_mul, ← mul_assoc _ q, e, one_mul]
theorem l_fixes_vector_c {c : sq_matrix s.s.N ℂ} (h : strict_weight_vanishing s.H s.μ (ex s.H (-Z) * c.map j * ex s.H W)) (f : B →+* B') {j' : ℂ →+* B'}
    (e : ∀ c, f (j c) = j' c) : strict_weight_vanishing s.H s.μ (ex s.H (-(f ∘ Z)) * c.map j' * ex s.H (f ∘ W)) := by
  have := quotient_ker_map_first h f
  rwa [Matrix.map_mul, Matrix.map_mul, (h_mu_property (s := s) j).ex_base_change, (h_mu_property (s := s) j).ex_base_change, map_map, show f ∘ j = j' from funext e,
    show f ∘ (-Z) = -(f ∘ Z) from funext fun _ => map_neg f _] at this
end
omit [Fintype σ] in
theorem unit_of_constant_coeff_unit (h : IsUnit (G.map constantCoeff)) : IsUnit G := (isUnit_iff_isUnit_det _).2
  (isUnit_iff_constantCoeff.2 (RingHom.map_det constantCoeff G ▸ (isUnit_iff_isUnit_det _).1 h))
omit [Fintype σ] in
theorem div_nat_map (a : weight_condition_and_lattice_diff s.H ⊤ G) (f : strict_weight_vanishing s.H s.μ (G.map constantCoeff)) :
    ∃ W, (main_arithmetic_geometry_results s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧ strict_weight_vanishing s.H s.μ (G * ex s.H W) := by
  obtain ⟨W, ⟨l, h⟩, -⟩ := (h_mu_property C).tower_one_lower_bound a (unit_of_constant_coeff_unit (by rw [prod_X_sub_C_map]; exact (h_mu_property (.id ℂ)).pred_implies_unit_det (map_weight_support_and_adic_conditions_3 a _) f))
  refine ⟨W, ⟨l, congrFun (congruence_cancellation (Z := constantCoeff ∘ W) (.id ℂ) (map_weight_support_and_adic_conditions_3 a _) f (congruence_compatible_with_ring_hom l _) ?_)⟩, h⟩
  rw [← (h_mu_property (s := s) C).ex_base_change, ← Matrix.map_mul]; exact quotient_ker_map_first h _
omit [Fintype σ] in
theorem ad_map_derivation_commutes (δ : Derivation ℂ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)) (v : vec_2 s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)) : (ad s.H.L _ v).map δ = ad s.H.L _ (δ ∘ v) :=
  Matrix.ext fun i j => by simp [ad_formula_weight_support_and_adic_conditions, mul_comm]
theorem unit_constant_coeff_implies_invertible_adic_lift_augmentation_ideal (y : Y.map constantCoeff = 1) (e : subring_def g (euler_operator σ) ψ Y) : weight_condition_and_lattice_diff s.H ⊤ Y := by
  refine ⟨⟨unit_of_constant_coeff_unit (y ▸ isUnit_one), LinearMap.congr_fun ((Pi.basisFun (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) _).ext (f₁ := .mulLeft _ Y ∘ₗ ad_linear_map_simultaneous_diagonalization_lie s.H.L _)
    (f₂ := .mulRight _ Y ∘ₗ ad_linear_map_simultaneous_diagonalization_lie s.H.L _ ∘ₗ Y.mulVecLin) fun i => ?_)⟩, fun _ _ _ => trivial⟩
  unfold subring_def at e
  generalize hω : (∑ j, euler_operator σ (ψ (g.t j)) • fun c => ψ (g.A j c)) = ω at e
  rw [Pi.basisFun_apply]
  refine sub_eq_zero.1 (euler_ode_trivial_solution (Y := Y * ad s.H.L _ (Pi.single i 1) - ad s.H.L _ (Y *ᵥ Pi.single i 1) * Y) (c := 0)
    (ad_in_matrix_ideal (v := ω) fun c => ?_) (fun _ => ?_) ?_)
  · rw [← hω, Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (euler_operator_maps_to_augmentation_ideal _)
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, ← map_ad_map, ← map_ad_map, ← phi_mul_vec_compat, y]; simp
  · rw [Matrix.map_sub _ (map_sub _), derivation_matrix_product_levi, derivation_matrix_product_levi, ad_map_derivation_commutes, ad_map_derivation_commutes, show euler_operator σ ∘ (Y *ᵥ Pi.single i 1) = Y.map (euler_operator σ) *ᵥ Pi.single i 1 by
      rw [mulVec_single_one, mulVec_single_one]; rfl, show euler_operator σ ∘ Pi.single i 1 = 0 from funext fun k => by
      simp [Pi.single_apply, apply_ite (euler_operator σ)], e, ← mulVec_mulVec, ad_antisymmetry_lie_algebra_adjoint_properties, ad_zero_simultaneous_diagonalization_lie, zero_smul]
    noncomm_ring
variable (x ψ W) in
def function_definable_alt : Prop := ((∀ r, constantCoeff (ψ r) = x r) ∧ ∀ a, ψ (g.o a) = C (x (g.o a))) ∧ (main_arithmetic_geometry_results s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧
  ∃ Y : sq_matrix s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ), Y.map constantCoeff = 1 ∧ strict_weight_vanishing s.H s.μ (Y * ex s.H W) ∧ ∀ δ, subring_def g δ ψ Y
theorem function_definable_alt.map (h : function_definable_alt ψ W x) (l : commutes_with_ad η) : function_definable_alt (η.comp ψ) (η ∘ W) x := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  refine ⟨⟨fun r => (l.2 _).trans (a.1 r), fun c => (congrArg η (a.2 c)).trans (l.1 _)⟩, ⟨congruence_compatible_with_ring_hom b.1 η, fun i => (l.2 _).trans (b.2 i)⟩,
    Y.map η, (Matrix.ext fun _ _ => l.2 _).trans y, ?_, derivation_condition_preserved_under_comp (fun _ => e _) l⟩
  rw [← (h_mu_property (s := s) C).ex_base_change, ← Matrix.map_mul]; exact quotient_ker_map_first f η
theorem function_definable_alt.iterate_R_ge_two (h : function_definable_alt ψ W x) : (∀ r, ψ r - C (x r) ∈ irrelevant_ideal σ ℂ ^ 2) ↔ ∀ i, W i ∈ irrelevant_ideal σ ℂ ^ 2 := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  have h1 : ∀ r, ψ r - (C.comp x) r ∈ irrelevant_ideal σ ℂ ^ 1 := fun r => (pow_one (irrelevant_ideal σ ℂ)).ge (image_membership_equiv.2 (by simp [a.1]))
  have one_le_y_x : Y - 1 ∈ (irrelevant_ideal σ ℂ ^ 1).matrix _ := (pow_one (irrelevant_ideal σ ℂ)).symm ▸ difference_in_ideal_matrix (y.trans one_maps_to_one_adic_lift_augmentation_ideal.symm)
  have e1 : subring_def g (euler_operator σ) (C.comp x) 1 := Matrix.ext fun i j => by
    simp [show ∀ c, euler_operator σ (C c) = 0 from (euler_operator σ).map_algebraMap, ad_zero_simultaneous_diagonalization_lie, one_apply, apply_ite (euler_operator σ)]
  replace f := quotient_ker_map_first f (mk (irrelevant_ideal σ ℂ ^ 2))
  rw [Matrix.map_mul, (h_mu_property (s := s) C).ex_base_change] at f
  refine ⟨fun h i => eq_zero_iff_mem.1 (congrFun (congruence_cancellation ((mk _).comp C) one_weight_support_and_adic_conditions one_satisfies_congruence (congruence_compatible_with_ring_hom b.1 _) ?_) i), fun h =>
    (approximate_function one_ne_zero a.2 h1 y one_le_y_x (e _) e1 fun i j l => ?_).1⟩
  · rwa [← (mk (irrelevant_ideal σ ℂ ^ 2)).mapMatrix.map_one, show (mk _).mapMatrix 1 = Y.map (mk (irrelevant_ideal σ ℂ ^ 2)) from Matrix.ext fun i j =>
      (Ideal.Quotient.eq.2 ((sub_add_cancel (Y - 1) _ ▸ add_mem (le_one_of_le_enum one_ne_zero h1 y one_le_y_x (e _) e1) (ad_in_matrix_ideal fun c => by
        rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)) :) i j)).symm]
  · rw [show mk _ ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (h i)] at f
    simpa [ex, ad_zero_simultaneous_diagonalization_lie, one_satisfies_congruence i j l] using f i j l
theorem convex_set_univ (h : ∀ a, x (g.o a) = (a : K)) (w : main_arithmetic_geometry_results s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) : ∃ ψ, function_definable_alt ψ W x := by
  obtain ⟨ψ, a, b⟩ := adic_complete_lift_adic_lift_augmentation_ideal g.etale_and_subring (g := C.comp x) exists_compl_x (MvPolynomial.eval₂Hom (C.comp (x.comp g.o)) fun i => C (x (g.t i)) + X i)
    (MvPolynomial.ringHom_ext (by simp) fun i => by simp [eq_zero_iff_mem.2 (col_elem_in_span (A := ℂ) i)])
  have o : ∀ c, ψ (g.o c) = C (x (g.o c)) := fun c => by simpa using a (.C c)
  have t : ∀ i, ψ (g.t i) = C (x (g.t i)) + X i := fun i => by simpa using a (.X i)
  have := g.dom
  have d : ∀ i r, pderiv i (ψ r) = ψ (g.d i r) := fun i r => sub_eq_zero.1 (derivation_vanishes_on_ring g.etale_and_subring (g := ψ) (δ := .mk'
    (fun r => pderiv i (ψ r) - ψ (g.d i r)) fun a b => by simp only [map_add]; ring) (fun a b => by simp; ring) (fun P => by
      refine sub_eq_zero.2 ?_
      induction P using MvPolynomial.induction_on with
      | C c => simp [o, integral_element_derivation_vanishes (o := g.o) (fun a z => by simpa [z] using (h a).symm) (NumberField.RingOfIntegers.isIntegral c)]
      | add p q u v => simp only [map_add, u, v]
      | mul_X p j u =>
        simp only [map_mul, Derivation.leibniz, u, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X', g.dt]
        simp [t, pderiv_X, Pi.single_apply, apply_ite ψ, eq_comm]) r)
  obtain ⟨Y, y, e⟩ := flat (A := fun i => ad s.H.L _ (ψ ∘ g.A i)) fun i j => by
    rw [ad_map_derivation_commutes, ad_map_derivation_commutes, ← ad_subtractive_simultaneous_diagonalization_lie, ← ad_antisymmetry_lie_algebra_adjoint_properties, map_ad_map, phi_mul_vec_compat, s.hH.2.1]
    exact congrArg _ (funext fun c => by simp only [Pi.sub_apply, Function.comp_apply, d, ← map_sub, g.valuation_implies])
  have e' := partial_deriv_implies_general_deriv (g := g) (ψ := ψ) fun i => (e i).trans (by simp [d, g.dt, apply_ite ψ]; rfl)
  obtain ⟨U, u, f⟩ := div_nat_map (unit_constant_coeff_implies_invertible_adic_lift_augmentation_ideal y (e' _)) (y ▸ one_satisfies_congruence)
  have F : function_definable_alt ψ U x := ⟨⟨fun r => by simpa [sub_eq_zero] using image_membership_equiv.1 (b r), o⟩, u, Y, y, f, e'⟩
  have lo : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → ∃ k, (s.s.low k).1 = i := fun i l => ⟨s.s.low.symm ⟨i, Fin.ext (by
    have := s.hH.2.2 i; change (s.s.w i : ℕ) = 0; omega)⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨φ, p, -, q⟩ := action_preserves_membership (G := fun k => U (s.s.low k).1) (fun _ => u.2 _) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v z => by
    obtain ⟨η, l⟩ := exists_shift_hom v
    have := (F.map l.1).iterate_R_ge_two.2 fun i => by_contra fun n => by
      obtain ⟨k, rfl⟩ := lo i (congruence_compatible_with_ring_hom u.1 η i fun e => n (e ▸ zero_mem _)).1
      exact n (by simpa [u.2] using l.iterate_R_ge_two z k)
    exact funext fun k => unit_ideal_coeff_vanishing (k := 1) (by simpa [t, l.1.1, l.2] using this (g.t k)))
  obtain ⟨η, l, r⟩ := exists_hom_from_vanishing_data (b := fun k => W (s.s.low k).1) fun _ => w.2 _
  refine ⟨_, (congrArg (function_definable_alt _ · x) (funext fun i => by_contra fun n => ?_)).mp (F.map (l.comp p))⟩
  obtain ⟨k, rfl⟩ := lo i ((ne_or_eq (W i) 0).elim (fun e => (w.1 i e).1) fun e => (congruence_compatible_with_ring_hom u.1 _ i (e ▸ n)).1)
  exact n ((congrArg η (q k)).trans (r k))

variable {y : vec_2 D.n ℝ} {E : period_domain_seminorm_axiom_bundle s D} {w : ℂ → vec_2 D.n ℝ} {Z : vec_2 s.s.N ℂ} {q : sq_matrix s.s.N ℂ}
theorem perturbed_matrix (from_conditions_q_submodule_and_formal_series : exponential_map_uniqueness_condition) (h : g.is_pull_family x y E) (a : weight_condition_and_lattice_diff s.H ⊤ q) (f : strict_weight_vanishing s.H s.μ q) {ψ : g.R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds Unit} {W} (F : function_definable_alt ψ W x)
    (l : main_arithmetic_geometry_results s.H s.μ Λ Z) (k : strict_weight_vanishing s.H s.μ (ex s.H (-fun i => X () * C (Z i)) * q.map C * ex s.H W)) (n : structure_factorization_bound s (q * E) Z w) (j) :
    power_series_expansion_field_extension_approximation (fun z => matrix_quadratic_form_bounds.F.proportional_entries_from (differential_matrix_data.θ 3) g.i (w z) j) (ψ (g.f j)) := by
  have e := nonsing_inv_mul _ (bounded_det_F a)
  obtain ⟨ψ', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := exponential_map_implies_power_series_existence from_conditions_q_submodule_and_formal_series D differential_matrix_data s K N g x y E (q⁻¹ *ᵥ Z) w h ⟨by
    have := congrArg (q⁻¹ * · * q) n.1
    simpa only [parabolic_automorphism_structure.ad_linear_expansion (action_inverse_id a).1.2 e, pow_three, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F a), zero_mul, mul_zero]
      using this, n.2.mono fun z m => by
    have := frame_at_zero_iff.1 ((from_conditions_q_submodule_and_formal_series D s _ _ (frame_at_zero_iff.2 m)).2.1 _ (action_inverse_id a).1 (product_inverse_in_S f (bounded_det_F a)))
    rw [analytic_path_structure, ← mulVec_smul, ← mulVec_neg, ad_eq_implies_ex_eq (action_inverse_id a).1.2 e, Matrix.mul_assoc, Matrix.mul_assoc]
    exact this⟩
  obtain ⟨b, c, Y, y, u, v⟩ := F
  have := iterated_power_tower_bounded_height_finiteness C (map_weight_support_and_adic_conditions_3 a C) (quotient_ker_map_first f C) (fun i e => l i fun z => e (by rw [z, map_zero, mul_zero])) c.1 u k
  rw [← inv_map_ring_hom (bounded_det_F a), show (fun i => X () * C (Z i)) = (X () : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds Unit) • C ∘ Z from rfl, mulVec_smul, phi_mul_vec_compat] at this
  rw [power_series_uniqueness_instance D differential_matrix_data s K N g ψ ψ' _ (fun r => (b.1 r).trans (a1 r).symm) (fun r => (b.2 r).trans (a2 r).symm) ⟨Y, y, this, v (pderiv ())⟩ a3]
  exact a_le_t_minus_invR_times_J_with_Q j
theorem trivial_property_holds_adic_lift_augmentation_ideal (from_conditions_q_submodule_and_formal_series : exponential_map_uniqueness_condition) : existence_of_power_series_solutions := fun D differential_matrix_data s K N g x y E Λ q c n δ h a f hk vanishing_on_invertible_R_matrices e => by
  classical
  replace a : weight_condition_and_lattice_diff s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  obtain ⟨-, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound, -⟩ := from_conditions_q_submodule_and_formal_series D s E y (implies_frame_at_zero h)
  obtain ⟨c', a', f', e'⟩ : ∃ c', weight_condition_and_lattice_diff s.H ⊤ c' ∧ strict_weight_vanishing s.H s.μ c' ∧ c' * c = 1 := by
    obtain ⟨β, -, b, -⟩ := hk.2.2
    have k : E * matrix_degree_bounded.le_pow_base_bound β * matrix_degree_bounded.le_pow_base_bound δ = E := by
      rw [Matrix.mul_assoc, show matrix_degree_bounded.le_pow_base_bound β * matrix_degree_bounded.le_pow_base_bound δ = 1 from (map_mul (Rat.castHom ℂ).mapMatrix β δ).symm.trans (b ▸ map_one _),
        Matrix.mul_one]
    obtain ⟨c', a', f', e'⟩ := m_divisible_by_three _ (vanishing_on_invertible_R_matrices ▸ choice_cp_log_q_bound n δ _ hk k :)
    obtain ⟨S, r⟩ := height_inv_le (implies_frame_at_zero h)
    exact ⟨c', ⟨a', fun _ _ _ => trivial⟩, f', by
      rw [← mul_one (c' * c), ← r, ← Matrix.mul_assoc, Matrix.mul_assoc c', ← e, ← Matrix.mul_assoc c']
      exact congrArg (· * S) ((congrArg (fun F : period_domain_seminorm_axiom_bundle s D => (F * matrix_degree_bounded.le_pow_base_bound δ : period_domain_seminorm_axiom_bundle s D)) e'.symm).trans k)⟩
  let ε : _ ≃ Fin (evaluate_group_homomorphism_at_point s Λ) := Finite.equivFin {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
  obtain ⟨Z, z, z0, integer_matrix_one, total_scale⟩ : ∃ Z : vec_2 s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds (Fin (evaluate_group_homomorphism_at_point s Λ))), main_arithmetic_geometry_results s.H s.μ Λ Z ∧ (∀ i, constantCoeff (Z i) = 0) ∧
      (∀ k, Z (ε.symm k).1 = X k) ∧ ∀ v η, alternating_bilinear_trace_nondegenerate v η → ∃ V, main_arithmetic_geometry_results s.H s.μ Λ V ∧ η ∘ Z = fun i => X () * C (V i) :=
    ⟨fun i => if m : _ then X (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), fun i => by
      dsimp only; split_ifs <;> simp, fun k => (dite_eq_left (ε.symm k).2).trans (congrArg X (ε.apply_symm_apply k)), fun v η l =>
      ⟨fun i => if m : _ then v (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), funext fun i => by
        dsimp only [Function.comp_apply]; split_ifs <;> simp [l.2]⟩⟩
  have cl := fun {Z : vec_2 s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds (Fin (evaluate_group_homomorphism_at_point s Λ)))} {q : sq_matrix s.s.N ℂ} (l : main_arithmetic_geometry_results s.H s.μ ⊤ (-Z)) (z : ∀ i, constantCoeff (Z i) = 0)
    (a : weight_condition_and_lattice_diff s.H ⊤ q) (f : strict_weight_vanishing s.H s.μ q) => div_nat_map (bounded_mul_F ((h_mu_property C).ex_mul_vec_eq_id l) (map_weight_support_and_adic_conditions_3 a C)) (by
      rwa [Matrix.map_mul, ex_map_constant_coeff_eq_one fun i => by simp [z], one_mul])
  obtain ⟨W, w, k⟩ := cl (neg_preserves_membership z) z0 a f
  obtain ⟨W', w', k'⟩ := cl (neg_preserves_membership w.1) w.2 a' f'
  have n := (h_mu_property C).ex_negation_inverse w.1
  obtain ⟨ψ, F⟩ := convex_set_univ ((g.all x).1 ⟨_, _, h⟩) w
  obtain ⟨ψ', F'⟩ := convex_set_univ ((g.all x).1 ⟨_, _, h⟩) w'
  obtain ⟨I, i⟩ := row_at_label (M := linear_combination_of_evaluations (ψ ∘ g.f)) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v o => by
    obtain ⟨η, l⟩ := exists_shift_hom v
    obtain ⟨u, u1, double_submodule_via_product⟩ := g.eta
    have G := F.map l.1
    have t : Subring.closure (Set.range g.o ∪ Set.range g.f) ≤ ((mk (irrelevant_ideal Unit ℂ ^ 2)).comp (η.comp ψ)).eqLocus ((mk _).comp (C.comp x)) :=
      Subring.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 fun c => congrArg (mk _) (G.1.2 c))
        (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.2 (F.1.1 (g.f j) ▸ l.iterate_R_ge_two o j :)))
    have r := l_fixes_vector_c C (l_fixes_vector_c C k η l.1.1) (mk (irrelevant_ideal Unit ℂ ^ 2)) (j' := (mk _).comp C) fun _ => rfl
    rw [show mk _ ∘ η ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (G.iterate_R_ge_two.1 (ring_hom_equality_mod_nilpotent double_submodule_via_product (g' := C.comp x) (RingHom.ext fun r =>
      (Subring.closure_le (t := RingHom.eqLocus _ _)).2 (Set.insert_subset (ring_hom_preserves_inverses_of_units u (t u1))
        (Subring.subset_closure.trans t)) r.2) fun r => image_membership_equiv.2 (by rw [map_sub, G.1.1]; exact sub_self _)) i),
      show ex s.H 0 = 1 by simp [ex, ad_zero_simultaneous_diagonalization_lie], mul_one] at r
    have := congruence_cancellation ((mk (irrelevant_ideal Unit ℂ ^ 2)).comp C) one_weight_support_and_adic_conditions one_satisfies_congruence (neg_preserves_membership (congruence_compatible_with_ring_hom (congruence_compatible_with_ring_hom z η) (mk _)))
      (by rw [one_mul]; exact cancel_2 (quotient_ker_map_first f _) (bounded_det_F (map_weight_support_and_adic_conditions_3 a _)).isRegular r)
    refine funext fun k => unit_ideal_coeff_vanishing (k := 1) ?_
    rw [pow_one, ← l.2, ← integer_matrix_one]
    exact eq_zero_iff_mem.1 (neg_eq_zero.1 (congrFun this (ε.symm k).1)))
  obtain ⟨φ, p, -, r⟩ := action_preserves_membership (G := fun i => ψ (g.f (I i)) - C (x (g.f (I i)))) (by simp [F.1.1]) (by
    convert i; ext; simp [← constant_coeff_pderiv_eq_linear_coeff])
  refine ⟨I, φ.comp ψ, φ.comp ψ', φ ∘ W, φ ∘ W', φ ∘ Z, ⟨(F.map p).1, (F.map p).2.1, (F.map p).2.2⟩,
    ⟨(F'.map p).1, (F'.map p).2.1, (F'.map p).2.2⟩, fun i => eq_add_of_sub_eq' (by rw [← r, map_sub, p.1]; rfl), congruence_compatible_with_ring_hom z φ,
    fun v v' o => ?_, l_fixes_vector_c C k φ p.1, l_fixes_vector_c C ?_ φ p.1, fun R m => ?_⟩
  · refine mulVec_injective_of_isUnit (.of_mul_eq_one_right _ ((p.linear_combination_of_evaluations _).symm.trans ((congrArg linear_combination_of_evaluations (funext r)).trans frobenius_map_X)))
      (funext fun k => ?_)
    simpa [mulVec, dotProduct, ← integer_matrix_one k] using congrFun o (ε.symm k).1
  · have u : ex s.H (-W') * c.map C * ex s.H W * (ex s.H (-W) * c'.map C * ex s.H W') = 1 := by
      simp only [mul_assoc]
      rw [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (c.map C), ← Matrix.map_mul, mul_eq_one_comm.1 e',
        Matrix.map_one _ (map_zero _) (map_one _), one_mul, (h_mu_property C).ex_negation_inverse w'.1]
    exact inv_eq_left_inv u ▸ product_inverse_in_S k' (isUnit_det_of_left_inverse u)
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (MvPolynomial.aeval _).toRingHom)
    (g := φ.comp (MvPolynomial.eval₂Hom C (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)))) (fun c => by simp [p.1]; rfl)
    (by rintro (j | j) <;> simp)) R).trans ((congrArg φ (tensor_balance_indicator_extended fun v η l => ?_)).trans (map_zero φ))
  obtain ⟨V, v1, v2⟩ := total_scale v η l
  obtain ⟨w, b⟩ := ((from_conditions_q_submodule_and_formal_series D s _ y (choice_q_H_pi_bound q a.1 f)).2.2.2.2 V (by rw [pow_three]; exact (h_mu_property (.id ℂ)).three_way_shifted_sum v1 v1 v1)).1
  have t := perturbed_matrix from_conditions_q_submodule_and_formal_series h a f (F.map l.1) v1 (v2 ▸ l_fixes_vector_c C k η l.1.1) b
  have t' := perturbed_matrix from_conditions_q_submodule_and_formal_series h (bounded_mul_F a a') (relation_mul_limit_integral_valuation f f') (F'.map l.1) v1 (w := fun z => matrix_degree_bounded.transpose_2 δ (w z)) (v2 ▸ l_fixes_vector_c C (by
    have := relation_mul_limit_integral_valuation k k'
    simp only [mul_assoc] at this
    rwa [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (q.map C), ← Matrix.map_mul, ← mul_assoc] at this) η l.1.1)
    ⟨b.1, b.2.mono fun z m => frame_at_zero_iff.1 ((from_conditions_q_submodule_and_formal_series D s _ _ (frame_at_zero_iff.2 m)).2.2.2.1 _ δ _ hk (by
      simp only [Matrix.mul_assoc]; rw [e, ← Matrix.mul_assoc c', e', Matrix.one_mul]; rfl))⟩
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := η.comp _) (g := T.comp (MvPolynomial.eval₂Hom cons_bit
    (Sum.elim (fun j => ⟨_, (t j).1⟩) fun j => ⟨_, (t' j).1⟩))) (fun c => by simp [T_const_eq_power_series_const, l.1.1]; rfl) ?_) R).trans
    ((T_injective_iff_agree_near_zero.2 ((m V w v1 b).mono fun z m => (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (ev z).comp _)
      (g := MvPolynomial.eval _) (fun c => by simp; rfl) (by rintro (j | j) <;> simp <;> rfl)) R).trans
        (Set.mem_ofPred_eq.mp m))).trans (map_zero T))
  rintro (j | j)
  exacts [by simpa using (T_germ_eq_power_series (t j)).symm, by simpa using (T_germ_eq_power_series (t' j)).symm]

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.M
