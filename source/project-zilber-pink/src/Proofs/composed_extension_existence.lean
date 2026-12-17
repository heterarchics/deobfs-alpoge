import Proofs.teichmuller_lift_congruence_4
import Proofs.bounded_coefficient_adic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification.N
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted almost_complex_lattice_automorphic.arithmetic_galois_representation_data
open matrix_degree_bounded (transcendental_witness refined_local_solution_data multiplier_structure transpose_2 le_pow_base_bound map_int_to_rat total_variable_type)
open derivations_valuations_frobenius (lifting_data_pade_approximation_main theta_function_properties_trace_identities_and_valuation_bounds bounded_spectrum_degree)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : good_tuple_structure_polynomial_representation_and_determinant_solvers C p} {d : ℕ} {a : refined_local_solution_data e.v C e.s 3} {α : sq_matrix D.n ℚ}
  {x : a.R →+* e.v.V} {y y' : vec_2 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {u : ℕ → sq_matrix D.n ℤ}

theorem existence_of_composed_extension (m : a ∈ e.𝒜 3) (o : a.is_pull_family x y E) (h : C.is_Galois_equivariant_pair e.σ y y' u) : ∃ E', a.is_pull_family (e.σ'.comp x) y' E' := by
  obtain ⟨-, X, s, -, q⟩ := (C.ex 3 _ three_pos dvd_rfl (e.M_of.fix _ (.inl e.sigma_is_unit.1)).1).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨i, f, co, -⟩ := e.F.fn 3 a m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  exact exists_specialized_factorization co m X (s := s * e.σ (C.θ 3 y i)) fun l => by
    rw [q, RingHom.comp_apply, e.sigma_is_unit.2, t, mul_assoc, ← map_mul, mul_div_cancel₀ _ n]; rfl
theorem existence_regular_element_with_coprime {δ₀} (c : d.Coprime p) (h : multiplier_structure D D d δ₀) (fx : transpose_2 δ₀ e.c = e.c) (hd : multiplier_structure D D p e.δ) (energy_vector : ∀ k, e.E₀ * le_pow_base_bound δ₀ = matrix_map_subtype e k * e.E₀ →
    ∃ g, (p : ℂ) • (e.E₀ * le_pow_base_bound e.δ) = matrix_map_subtype e (weight_condition_commute_frobenius p e.H e.μ _ * g) * e.E₀) : ∃ E' G, e.a₀.is_pull_family (e.σ'.comp e.x₀) e.c E' ∧
      (p : ℂ) • (E' * le_pow_base_bound e.δ) = matrix_map_subtype e G * e.E₀ ∧ IsRegular G.det ∧ ∃ g, G = weight_condition_commute_frobenius p e.H e.μ _ * g := by
  obtain ⟨m, o⟩ := e.h_pull_family
  obtain ⟨u, mk⟩ := (e.M_of.fix _ (.inl e.sigma_is_unit.1)).2
  obtain ⟨E', o'⟩ := existence_of_composed_extension m o mk
  obtain ⟨k, E₁, o₁, q₁⟩ := exists_scaling_witness m c h (fx.symm ▸ o)
  obtain ⟨g, q⟩ := energy_vector k (is_lift_unique m (fx ▸ o₁) o ▸ q₁)
  obtain ⟨k', t⟩ := exists_scaling_witness m c (norm_one_is_unit h.1) ((hom_identity_action e.c).symm ▸ o')
  have f := (growth_bound_structure.gamma_in_level3_implies_L_property ⟨d, 1, c, norm_one_is_unit h.1, t⟩ m).2
  obtain ⟨E₂, o₂, q₂⟩ := t
  rw [hom_identity_action] at o₂
  rw [one_integral_extension_automorphism, Matrix.mul_one] at q₂
  have z : (p : ℂ) • (E₂ * le_pow_base_bound e.δ) = matrix_map_subtype e (k' * (weight_condition_commute_frobenius p e.H e.μ _ * g)) * e.E₀ := by
    rw [q₂, Matrix.mul_assoc, ← Matrix.mul_smul, q, ← Matrix.mul_assoc, ← map_mul]
  refine ⟨E₂, _, o₂, z, .of_ne_zero fun n => ?_, _, by
    rw [← mul_assoc, (e.K.h_mu_property _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).commute_with_element f, mul_assoc]⟩
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity⟩ := exists_vecMul_eq_zero_iff.2 ((e.v.V.subtype.map_det _).symm.trans ((congrArg _ n).trans (map_zero _)))
  have := congrArg (of (fun _ : Fin e.s.N => w) * · * le_pow_base_bound e.δ⁻¹) z
  simp only [← Matrix.mul_assoc _ _ e.E₀, show of (fun _ => w) * matrix_map_subtype e _ = 0 from Matrix.ext fun _ => congrFun w_of_EE_identity, Matrix.zero_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation hd, Matrix.mul_one, smul_eq_zero, Nat.cast_eq_zero, hd.1.ne', false_or] at this
  exact w_is_grade_zero (funext fun i => congrFun₂ (matrix_congruence_left_cancellation o₂ (this.trans (Matrix.zero_mul _).symm)) i i)
theorem coprime_factorization_transfer (jet_universe_contains_special_set : spectral_data_statement) (hd : multiplier_structure D D p e.δ) (fx : transpose_2 e.δ e.c = e.c) (orthogonal_pair_l : e.a₀.is_pull_family (e.σ'.comp e.x₀) e.c E')
    (q₀ : (p : ℂ) • (E' * le_pow_base_bound e.δ) = matrix_map_subtype e e.G₀ * e.E₀) : type_one_condition D e.δ ∧ ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → multiplier_structure D D d α → exists_relation_scaling a x α k →
      ∃ α' β, multiplier_structure D D d α' ∧ β * α = α' * e.δ ∧ type_one_condition D β ∧ differential_matrix_data a β x k (transpose_2 α e.c) := by
  obtain ⟨u, mk⟩ := (e.M_of.fix _ (.inl e.sigma_is_unit.1)).2
  refine (jet_universe_contains_special_set D C p _ _ _ _ _ _ _ u Fact.out e.K.hp.2 e.M_of hd e.sigma_is_unit.1 fx mk).imp_right fun t a m x d α k c h w => ?_
  obtain ⟨α', β, u', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := t d α c h
  have r := bounded_det_F (growth_bound_structure.gamma_in_level3_implies_L_property ⟨d, α, c, h, w⟩ m).1
  obtain ⟨E, o, q⟩ := w
  obtain ⟨F, o'⟩ := existence_of_composed_extension m o a2
  have s := e.F.sg _ _ (.inl e.sigma_is_unit.1) e.sigma_is_unit.2 _ e.h_pull_family.1 a m d α α' _ _ _ _ _ _ _ _ _ _ _ h e.h_pull_family.2 o mk a2 a3 orthogonal_pair_l o' q
  refine ⟨α', β, a1, a_le_t_minus_invR_times_J_with_Q, iterate_ack_four_le_ack_six, ackermann_bound_by_A, E, F, o, by rwa [← hom_composition_action, a_le_t_minus_invR_times_J_with_Q, hom_composition_action, fx], ?_⟩
  rw [← Matrix.mul_one E, ← mul_one (le_pow_base_bound β), ← unit_mul_inv_eq_one_sieve_and_relation_foundation h, ← Matrix.mul_assoc E, q, ← Matrix.mul_assoc (matrix_map_subtype e _), ← Matrix.mul_assoc (matrix_map_subtype e _),
    ← map_mul, nonsing_inv_mul_cancel_right _ _ r, map_mul, Matrix.mul_assoc _ _ e.E₀, ← q₀, ← mul_assoc, ← mul_integral_extension_automorphism_4, a_le_t_minus_invR_times_J_with_Q, mul_integral_extension_automorphism_4,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc _ E',
    show matrix_map_subtype e (k.map e.σ') = (matrix_map_subtype e k).map e.σ from Matrix.ext fun _ _ => e.sigma_is_unit.2 _]
theorem unit_evaluation_implies_divisibility {i f} (co : total_variable_type a i f) (o : a.is_pull_family x y E) {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : IsUnit (x (MvPolynomial.aeval f h))) :
    matrix_degree_bounded.submodule_extension_structure e.v C (h.map (Int.castRingHom _)) y := ⟨i, (co _ _ _ o).1, by
  have : (e.v.V.subtype.comp x).comp (MvPolynomial.aeval f).toRingHom = (MvPolynomial.aeval (R := e.v.V)
      fun j => C.θ 3 y j / C.θ 3 y i).toRingHom.comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun j => by simp [(co _ _ _ o).2]
  exact (congrArg _ (DFunLike.congr_fun this h)).symm.trans ((e.v.V.valuation_eq_one_iff _).1 n)⟩
theorem valuation_subring_mul_closed {V : ValuationSubring ℂ} {κ : Type} {F G : MvPowerSeries κ ℂ} (h : lifting_data_pade_approximation_main V F) (h' : lifting_data_pade_approximation_main V G) : lifting_data_pade_approximation_main V (F * G) := fun a => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact sum_mem fun _ _ => mul_mem (h _) (h' _)
theorem scale_integer_matrix (derivation_closure_under_level_three_multiplication : derivation_closure_property_teichmuller_lifting_and_ramification) {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ε : m.κ ≃ Fin (C.r 3)} {δ : T.G} (hδ : e.δ = o.mat δ) (is : Is o 1 C 3 m)
    (inj : ∀ x, (m.triplet_structure e.v.V x → ∃ I τ, bounded_spectrum_degree m e.v.V x I τ) ∧ ∀ I τ, bounded_spectrum_degree m e.v.V x I τ → ∀ a : m.A e.v.V ⊤, lifting_data_pade_approximation_main e.v.V (τ a.1))
    (lie_main_result : ∀ x, matrix_degree_bounded.has_good_index e.v C (o.pr x) → ∃ t : ℂˣ, m.triplet_structure e.v.V (t • x)) (relation_B_unique : complex_matrix_G.stability_structure e.v C o m δ)
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ y, m.triplet_structure e.v.V y → ∃ s : ℂˣ, m.triplet_structure e.v.V (s • δ • y)) (admissible_from_relation : a ∈ e.𝒜 3) {i f} (co : total_variable_type a i f)
    (exp : ∀ x y E I τ, a.is_pull_family x (o.pr y) E → bounded_spectrum_degree m e.v.V y I τ → ∃ Θ : a.R →+* derivations_valuations_frobenius.analytic_path_structure T ℂ, (∀ r, lifting_data_pade_approximation_main e.v.V (Θ r) ∧
      MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (ε.symm l)) = Θ (f l) * τ (m.z (ε.symm j)))
    {B : Type} [CommRing B] {ι : a.R →+* B} {is_pull_family g} (matrix_entry_bound_conjTranspose : matrix_degree_bounded.commutation_condition_for_triple a ι is_pull_family g o m ε.symm f) : function_definable a ι is_pull_family g i f :=
    fun s φ x y E γ c s1 l n s2 h q => by
  have X := (convergence_from h).choose_spec.1
  obtain ⟨y, rfl, pt⟩ : ∃ z, o.pr z = y ∧ m.triplet_structure e.v.V z := by
    obtain ⟨z, rfl⟩ := o.im.1.ge X
    exact (lie_main_result z (convergence_from h)).elim fun t u => ⟨_, ((o.im.2 _ _).2 ⟨t, rfl⟩).symm, u⟩
  obtain ⟨I, τ, is_rat_of⟩ := (inj y).1 pt
  obtain ⟨Θ, t1, t2⟩ := exp x y E I τ h is_rat_of
  obtain ⟨g', hg⟩ := (o.inj.2 _).2 ⟨1, unit_for c⟩
  have entropy_bound_m : g'⁻¹ ∈ m.Γ := inv_mem ((is.tag_of g').2 ⟨γ, c, (one_mul _).trans (hg.trans (mul_one _).symm)⟩)
  have vector_x : ∀ j, T.ρ g'⁻¹ (m.z j) = m.z j := fun j => (m.full _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ entropy_bound_m
  have ev : ∀ (g : T.G) y f, T.ev (g • y) f = T.ev y (T.ρ g⁻¹ f) := fun g y f => by
    rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g (T.ρ g⁻¹ f), ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have auxiliary_complex_matrix_G_result : ∀ c, T.ρ g'⁻¹ (m.monomial_two_var c) = m.monomial_two_var c := fun c => by simp only [structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod, map_prod, map_pow, vector_x]
  have nonvanishing_specialization_derivation_wronskian_galois_invariance : m.triplet_structure e.v.V (g' • y) := by simpa only [structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.triplet_structure, ev, vector_x, auxiliary_complex_matrix_G_result] using pt
  have f1 : f i = 1 := (den admissible_from_relation).eq e.pad.1 p_is_nonunit prime_in_base_ring fun x ⟨_, _, _, _, _, _, u, _⟩ => Subtype.ext (((co _ _ _ u).2 i).trans
    ((div_self (co _ _ _ u).1.2.1).trans (by simp)))
  have s1' : ∀ r, s (ι r) = r := DFunLike.congr_fun s1
  have k := matrix_entry_bound_conjTranspose _ y (δ * g') I τ (Θ.comp s) (by rwa [map_mul, hg, ← hδ]) is_rat_of (fun r => (t1 _).2) (by
    simpa only [RingHom.comp_apply, s1'] using t2) i
  have matrix_right_inverse : ∀ j, τ (T.ρ (δ * g')⁻¹ (m.z j)) = Θ (φ (f (ε j))) * τ (T.ρ (δ * g')⁻¹ (m.z (ε.symm i))) := fun j =>
    mul_left_cancel₀ (a := Θ (s (g i))) (fun z => n (Subtype.ext ((t1 _).2.symm.trans (z ▸ map_zero _)))) (by
      simpa only [RingHom.comp_apply, ε.symm_apply_apply, ← mul_assoc, ← map_mul, ← s2] using k (ε j))
  have matrix_left_inverse : ∀ j, τ (m.z j) = Θ (f (ε j)) * τ (m.z (ε.symm i)) := fun j => by simpa [f1] using t2 i (ε j)
  have un : ∀ (g : T.G) {F : m.κ → _} {w}, (∀ j, τ (T.ρ g⁻¹ (m.z j)) = F j * w) → IsUnit w := fun g F w r => by
    obtain ⟨J, u, -⟩ := m.derivative_injectivity (g • y)
    rw [map_mul, ev, ← is_rat_of.2.2.1, r, map_mul] at u
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (right_ne_zero_of_mul (left_ne_zero_of_mul u)).isUnit
  obtain ⟨w, hw⟩ := un _ matrix_right_inverse
  obtain ⟨t, ht⟩ := extract_witness_from_existential_bounded_field_degree_framework _ nonvanishing_specialization_derivation_wronskian_galois_invariance
  rw [hδ]
  refine derivation_closure_under_level_three_multiplication D C p _ _ _ X γ c ?_
  rw [← hom_group_action_equiv, ← hg, ← o.eqv]
  refine relation_B_unique.main_result_with_five_hypotheses 1 (T.ρ δ⁻¹) _ I (τ.comp (T.ρ g'⁻¹)) (fun x f => by rw [one_smul, ev]) ⟨nonvanishing_specialization_derivation_wronskian_galois_invariance, ?_, fun f => (is_rat_of.2.2.1 _).trans (ev _ _ _).symm,
    fun b => by rw [ev, vector_x]; exact (congrArg τ (vector_x _)).trans (is_rat_of.2.2.2 b)⟩ ⟨τ (m.z (ε.symm i)) ^ p * w⁻¹.1, t,
    ((un 1 (by simpa using matrix_left_inverse)).pow p).mul w⁻¹.isUnit, ht, fun j a => ?_⟩
  · simpa only [derivations_valuations_frobenius.h_lift_zmod, ev, map_mul, vector_x, auxiliary_complex_matrix_G_result, m.congruence_vanishing_with_moment_data I _ entropy_bound_m] using is_rat_of.2.1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (l (f (ε j)))
  have : τ (m.z (ε.symm i)) ^ p * w⁻¹.1 * τ (T.ρ g'⁻¹ (T.ρ δ⁻¹ (m.z j))) - τ (T.ρ g'⁻¹ (m.z j)) ^ p =
      MvPowerSeries.C (p : ℂ) * (τ (m.z (ε.symm i) ^ p) * Θ r) := by
    rw [← AlgEquiv.mul_apply, ← map_mul T.ρ, ← _root_.mul_inv_rev, matrix_right_inverse, ← hw, vector_x, matrix_left_inverse j, eq_add_of_sub_eq hr, map_add, map_mul, map_pow, map_pow,
      map_natCast, map_natCast]
    linear_combination τ (m.z (ε.symm i)) ^ p * (p * Θ r + Θ (f (ε j)) ^ p) * w.inv_mul
  refine (congrArg (fun F => e.v.V.valuation (MvPowerSeries.coeff a F)) this).trans_lt ?_
  rw [MvPowerSeries.coeff_C_mul, map_mul]
  exact (mul_le_of_le_one_right' ((e.v.V.valuation_le_one_iff _).2 (valuation_subring_mul_closed ((inj y).2 I τ is_rat_of
    ⟨_, pow_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) p⟩) (t1 r).1 a))).trans_lt e.v.lt

theorem opaque_main_existence_approximate_solution {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (p_adic_norm_formula : weight_decomposition_data.inductive_hypothesis_master_statement) (sec : weight_decomposition_data.def_covering_existence) (inj : derivations_valuations_frobenius.good_point_characterization_derivations_valuations_frobenius) (jacobian_unit_implies_separation : jacobian_det_unit_implies_separation) (symmetric_complement_splitting : jacobian_nonvanishing_mod_p) (vanishing_implies_first_zero : uniqueness_of_fixed_element)
    (derivation_closure_under_level_three_multiplication : derivation_closure_property_teichmuller_lifting_and_ramification) (jet_universe_contains_special_set : spectral_data_statement) (residue_field_frobenius_power_identity : homogeneous_reduction_mod_p) (ind : interpolation_property) (lie_main_result : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) (energy_vector : fast_growing_bounds_algebraic.M.diagonal_matrix_factorization ℱ) : fast_growing_bounds_algebraic.M.pairwise_relation_polynomial (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  intro D 𝔱 T o m x R fin2_to_int_embedding z₀ _ ε _ s l H μ N K 𝒢 sh submatrix_2 p hp n₀ v r m₀ δ g 𝒜 F
  have b := fin2_to_int_embedding.2.1
  have is := z₀.is
  let approx_condition_a : approx_condition_A := ⟨s, l, H, μ, sh.2.1, sh.1.symm, sh.2.2⟩
  obtain ⟨d, δ₀, dl, h₀, f₀, energy_vector⟩ := energy_vector D _ 𝔱 R fin2_to_int_embedding
  replace lie_main_result := (lie_main_result D _ 3 T o m R z₀).2
  rw [sh.1] at submatrix_2
  obtain ⟨c, cl, -, inc⟩ := growth_function_bound_property isomorphism_property_F _ _ H sh.2.1 R fin2_to_int_embedding.1.1 submatrix_2
  have k := main_structure_holds weight_decomposition_data.transfer_relation_c weight_decomposition_data.lift_compat_map_eq weight_decomposition_data.gl_int_to_matrix_R
  have mor := weight_decomposition_data.auxiliary_uniqueness_inductive_claim
  have can := weight_decomposition_data.lift_factorization_existence
  have ext := weight_decomposition_data.automorphism_property_from_embedding_extension
  have n : (¬ p ∣ d ∧ ℱ R < p) ∧ c + extract_witness_from_existential_bounded_field_degree_framework k approx_condition_a + extract_witness_from_existential_bounded_field_degree_framework weight_decomposition_data.special_theta_set approx_condition_a + extract_witness_from_existential_bounded_field_degree_framework mor approx_condition_a + extract_witness_from_existential_bounded_field_degree_framework can approx_condition_a + extract_witness_from_existential_bounded_field_degree_framework ext approx_condition_a < p := by
    have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
    have := isomorphism_property_F.mul (ℱ R) (a := 99) (c := ℱ R)
    have := (fast_growing_bounds_algebraic.algebraic_group_decomposition.determinant_bound_by_T sh.2.1 submatrix_2 (fast_growing_bounds_algebraic.algebraic_group_decomposition.R_at_least_99 fin2_to_int_embedding.1.1)).trans (fast_growing_bounds_algebraic.algebraic_group_decomposition.spectrum_integer_gap_bound isomorphism_property_F fin2_to_int_embedding.1.1)
    have : extract_witness_from_existential_bounded_field_degree_framework k approx_condition_a ≤ _ := nat_find_le_bound _ (bounded_coefficient_instance_k4 _ _ H sh.2.1)
    have : extract_witness_from_existential_bounded_field_degree_framework weight_decomposition_data.special_theta_set approx_condition_a ≤ _ := nat_find_le_bound _ (weight_decomposition_data.bounded_coefficient_instance_3 _ _ H sh.2.1)
    have : extract_witness_from_existential_bounded_field_degree_framework mor approx_condition_a ≤ _ := nat_find_le_bound _ (weight_decomposition_data.bounded_coefficient_instance_5 _ _ H sh.2.1)
    have : extract_witness_from_existential_bounded_field_degree_framework can approx_condition_a ≤ _ := nat_find_le_bound _ (weight_decomposition_data.bounded_coefficient_instance_6 _ _ H sh.2.1)
    have : extract_witness_from_existential_bounded_field_degree_framework ext approx_condition_a ≤ _ := nat_find_le_bound _ (weight_decomposition_data.bounded_coefficient_instance_k2 _ _ H sh.2.1)
    beta_reduce at cl
    exact ⟨⟨Nat.not_dvd_of_pos_of_lt h₀.1 (by omega), by omega⟩, by omega⟩
  obtain ⟨u, -, valuation_power_set_bound⟩ := g.int_to_rat_coe.2
  have sigma_is_unit : v.near_frobenius_condition u.σ := fun a h => by
    have := (u.fr a).2 ((valuation_power_set_bound a).1 h)
    by_cases z : u.σ a - a ^ p = 0
    · simp [z]
    rwa [← not_le, ← inv_le_one₀ (u.ν.pos z), ← map_inv₀, ← valuation_power_set_bound, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).2 z), not_le] at this
  obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := g.M_of.gamma_component_divisibility.2
  obtain ⟨a₀, m₀', x₀, E₀, orthogonal_pair_l⟩ := F.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
  let e : _ → good_tuple_structure_polynomial_representation_and_determinant_solvers (S.C D) p := fun G => ⟨approx_condition_a, v, _, 𝔱, _, r, _, N, K, 𝒢, 𝒜, F.togood_family_conditions_adic_valuation_splitting, g.distance_bound_for_approximants_probabilistic_independence_bounds.1, g.M_of.tomatrix_split_data,
    ⟨.of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero), g.int_to_rat_coe.1⟩, u.σ, (u.σ.toRingHom.comp v.V.subtype).codRestrict v.V fun a =>
      (valuation_power_set_bound _).2 ((u.fr _).1.trans_le ((valuation_power_set_bound _).1 a.2)), ⟨sigma_is_unit, fun _ => rfl⟩, a₀, x₀, E₀, ⟨m₀', orthogonal_pair_l⟩, G, use k (by omega), p_adic_norm_formula, mor, can,
    by omega, by omega, by omega⟩
  have st := fun β h => (g.relation_B_unique.lift_matrix_invariance β h).imp_left (pow_one p ▸ · : _ → multiplier_structure D D p β)
  have hd := (st _ ⟨1, one_mem _, 1, one_mem _, by rw [show map_int_to_rat _ = _ from gamma_map_mul_inverse, one_mul, mul_one]⟩).1
  obtain ⟨fx, energy_vector⟩ := energy_vector p v _ _ hp.out n.1.1 g.M_of.opaque_composition_claim
  obtain ⟨E', G, o', q, g_bound⟩ := existence_regular_element_with_coprime (e := e 0) (hp.out.coprime_iff_not_dvd.2 n.1.1).symm h₀ f₀ hd fun k w =>
    diagonal_matrix_identity (e := e 0) v.V ▸ energy_vector s E₀ k (a₀.fr _ _ _ orthogonal_pair_l).2.1 w
  obtain ⟨trace_sequence, galois_span⟩ := coprime_factorization_transfer (e := e G) jet_universe_contains_special_set hd fx o' q
  obtain ⟨j, h, h1, h2, h3⟩ := g.relation_B_unique.one
  obtain ⟨j', h', h4, h5, reduction_coordinate_height_dichotomy⟩ := residue_field_frobenius_power_identity D _ p v r _ _ _ g.int_to_rat_coe.2 sigma_is_unit (g.M_of.fix _ (.inl sigma_is_unit)).1 g.M_of.dense.1 j h h1 h2
  obtain ⟨κ, cr⟩ := F.h_stab_exists
  refine ⟨_, main_conclusion_under_induction (e := e G) ⟨⟨ext, (by omega : extract_witness_from_existential_bounded_field_degree_framework ext approx_condition_a < p)⟩, sec, jacobian_unit_implies_separation, symmetric_complement_splitting, galois_span, g_bound, fun a admissible_from_relation i f co => ⟨_, F.g_S_bound a admissible_from_relation i f co j' h' h4 h5, fun x y E w z =>
    (h3 y (reduction_coordinate_height_dichotomy y (unit_evaluation_implies_divisibility (e := e G) co w z))).imp fun _ t => ⟨t.1, t.2.2⟩⟩, fun β w => ⟨(st β w).1, (st β w).2.1, ?_⟩⟩ (fun a admissible_from_relation => ?_)
    vanishing_implies_first_zero trace_sequence ind fun R k k' _ _ _ _ x x' g t => inc ⊤ R k k' x x' g ?_⟩
  · obtain ⟨γ, g1, γ', g2, rfl⟩ := w
    exact ⟨1, _, _, Nat.coprime_one_left p, inv_integral_extension_automorphism (unit_for g1), unit_for g2, by
      rw [mul_assoc, mul_assoc, show map_int_to_rat γ.1 * (int_vec_to_rat γ)⁻¹ = 1 from right_inv_2 (unit_for g1), mul_one]; rfl⟩
  · obtain ⟨i, f, co, -⟩ := F.fn 3 a admissible_from_relation
    obtain ⟨B, _, ι, is_pull_family, ε', g', c1, c2, abs_le_one_cases⟩ := cr 3 1 _ g.relation_B_unique.lift_matrix_invariance a admissible_from_relation i f co
    exact ⟨i, f, B, _, ι, is_pull_family, g', κ, ε', co, c1, abs_le_one_cases a admissible_from_relation i f co, scale_integer_matrix (e := e G) derivation_closure_under_level_three_multiplication rfl is (fun x => (inj T m _ p g.existence_bounded_morphism.h_mu_property x).imp_right
      fun t I τ c a => (t I τ c a).1) (fun x => ((lie_main_result p hp.out n.1.2 v.V v.lt v.lt).2.1 x).1) g.relation_B_unique (g.existence_bounded_morphism.extract_witness_from_existential_bounded_field_degree_framework δ) admissible_from_relation co (F.exp a admissible_from_relation i f co) c2⟩
  · have := t.2
    exact weight_decomposition_data.isUnit_of_coprime_p (Ideal.mem_span_singleton_self _) (hp.out.coprime_factorial_of_lt (by omega)).symm

end almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification.N

