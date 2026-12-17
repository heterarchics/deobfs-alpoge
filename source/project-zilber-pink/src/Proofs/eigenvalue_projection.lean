import Proofs.valuation_dependent_determinant

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.span_of_pair
open almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism Subring
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is)
open arithmetic_galois_representation_data.structure_equiv_lift (local_inclusion_map_is_injective_graded_algebra_evaluation_complex ext_iota_commutes rho_ev_commute rho_mul_graded_algebra_evaluation_complex rho_inv mul_reverses_order trace_power_mul_index rho_invariant graded_component_zero_of_algebra_map graded_map_coeff_is_graded graded_map_of_graded_component graded_map_eval_one injective_eventually ev_eq_implies_f_eq_f symplectic_structure)
open evaluation_subspace (Val)
open measurable_bounded_measurable_bounded_integrability (filtration_pair)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ε : m.κ ≃ Fin (C.r 3)} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : vec_2 D.n ℝ}

theorem pr_maps_to_D_X (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (x : T.X) : o.pr x ∈ D.X := o.im.1 ▸ ⟨x, rfl⟩
theorem pr_surjective_onto_D_X (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (k : y ∈ D.X) : ∃ x, o.pr x = y := ⟨_, (o.sc y k).1⟩
theorem pr_scalar_invariance (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 _ _).2 ⟨c, rfl⟩).symm
theorem normalize_eigenvalue {k : m.κ} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (n : T.ev x (m.z k) ≠ 0) : ∃ x', o.pr x' = o.pr x ∧ T.ev x' (m.z k) = 1 :=
  ⟨(Units.mk0 _ n)⁻¹ • x, pr_scalar_invariance o _ _, by rw [arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois]; simp [n]⟩
variable (t : auxiliary_data_weight_decomposition_proximity o m ε W ψ)
include t
theorem relate_eigenvalues_W {c : ℂ} (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (d' : T.cyclic_vector_property_cartan_subalgebra_spectral j f') (n : T.ev x f' ≠ 0) (u : T.φ (ψ a) * T.ι f' = T.ι f)
    (v : c * T.ev x f' = T.ev x f) : W.set_indicator_representation (o.pr x) a c := (t.ev _ _ _).2 ⟨j, f, mem_bot_2 _, f', mem_bot_2 _, d, d', n, u, v⟩
theorem vanishing_of_matrix_power : ∃ c : ℂ, ∀ y ∈ D.X, c ≠ 0 ∧ ∀ l, T.ev (o.sec y) (m.z (ε.symm l)) = c * C.θ 3 y l :=
  let ⟨c, h⟩ := t.is.2.1.2
  ⟨c, fun y k => ⟨let ⟨i, n⟩ := m.zeta_one_nonzero (o.sec y); left_ne_zero_of_mul (h y k i ▸ n), fun l => by rw [h y k, ε.apply_symm_apply]⟩⟩
theorem linear_combination_of_evaluations (x : T.X) : ∃ c : ℂ, c ≠ 0 ∧ ∀ l, T.ev x (m.z (ε.symm l)) = c * C.θ 3 (o.pr x) l := by
  obtain ⟨c, h⟩ := vanishing_of_matrix_power t
  obtain ⟨u, r⟩ := (o.im.2 _ _).1 (o.sc _ (pr_maps_to_D_X o x)).1
  have h := h _ (pr_maps_to_D_X o x)
  exact ⟨u * c, mul_ne_zero u.ne_zero h.1, fun l => by rw [mul_assoc, ← h.2, ← arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois, ← r]⟩
theorem ev_nonzero_iff_theta_nonzero_zeta_theta_valuation_subring : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := let ⟨_, n, h⟩ := linear_combination_of_evaluations t x; by simp [h, n]
theorem unit_ratio_witness (h : valuation_ratio_condition_valuation_dependent_determinant ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) ≠ 0) (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) :
    W.set_indicator_representation (o.pr x) (e f) (T.ev x f / T.ev x (m.z (ε.symm i)) ^ j) :=
  relate_eigenvalues_W t d (integral_closure_power_mem (m.integer_matrix_one _) j) (by rw [map_pow]; exact pow_ne_zero _ n) ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff d).2 rfl))
    (by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)])
theorem unit_ev_at_one (h : valuation_ratio_condition_valuation_dependent_determinant ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) = 1) (f : T.R) : W.set_indicator_representation (o.pr x) (e f) (T.ev x f) := by
  obtain ⟨N, c, u, rfl⟩ := T.to_onnf_abbrev f
  rw [map_sum, map_sum]
  exact cong_app_finset_sum (pr_maps_to_D_X o x) _ fun j _ => by simpa only [n, one_pow, div_one] using unit_ratio_witness t h (n.trans_ne one_ne_zero) (u j)
theorem ev_nonzero_from_zeta (n : W.ζ 1 i ≠ 0) (u : ∀ l, W.f i l ∈ W.L (o.pr x)) : T.ev x (m.z (ε.symm i)) ≠ 0 := by
  obtain ⟨k, r⟩ := m.zeta_one_nonzero x
  obtain ⟨j, p, -, q, -, -, -, q0, w, -⟩ := (t.ev x _ _).1 (rel_exists_ev (pr_maps_to_D_X o x) ⟨_, u (ε k)⟩)
  rw [d_dx2 t, ε.symm_apply_apply, div_mul_eq_mul_div, div_eq_iff (inclusion_map_nonzero_preserved ((zeta_nonzero_iff_z_ne_zero t).1 n)), ← map_mul, ← map_mul] at w
  have := mul_ne_zero r q0
  rw [← map_mul, local_inclusion_map_is_injective_graded_algebra_evaluation_complex w, map_mul] at this
  exact right_ne_zero_of_mul this
theorem unit_equiv_under_group_action {c : ℂ} (u : W.set_indicator_representation (o.pr (g • x)) a c) : W.set_indicator_representation (o.pr x) (W.π (o.mat g) a) c := by
  obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev _ _ _).1 u
  exact relate_eigenvalues_W t (rho_invariant dp) (rho_invariant dq) (by rwa [rho_ev_commute, inv_inv]) (equiv_action_compatibility_valuation_dependent_determinant t w g) (by rwa [rho_ev_commute, rho_ev_commute, inv_inv])
theorem pi_inv_left_inverse (g : T.G) (a : W.F) : W.π (o.mat g⁻¹) (W.π (o.mat g) a) = a := by
  obtain ⟨j, p, q, -, -, q0, w⟩ := uniform_ratio_holds (ψ a)
  have := equiv_action_compatibility_valuation_dependent_determinant t (equiv_action_compatibility_valuation_dependent_determinant t w g) g⁻¹
  rw [inv_inv, rho_inv, rho_inv, ← w] at this
  exact inj ψ (mul_right_cancel₀ (inclusion_map_nonzero_preserved q0) this)
theorem Z_F_family {T₀ : Finset (Fin (C.r 3))} (k : T₀ ∈ C.𝒯 3) (i : Fin (C.r 3)) {S X : Type} [CommRing S] [CommRing X] (ι : S →+* T.R)
    (n : Function.Injective ι) (y : m.κ → S) (r : ∀ k, ι (y k) = m.z k) (p : S →+* X)
    (u : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (ε.symm l)))) : ∃ c ∈ m.χ, ∀ k ∈ c.support, IsUnit (p (y k)) := by
  classical
  obtain ⟨a, E, h1, h2, h3⟩ := t.is.1.deriv_coefficient_vanishing
  have v : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (E.symm fun _ => l))) := fun l q => by
    have : y (ε.symm l) * y (ε.symm l) ^ (a + 1) = y (E.symm fun _ => l) * ∏ j, y (ε.symm (E (ε.symm l) j)) := n (ev_eq_implies_f_eq_f fun x => by
      obtain ⟨c, -, w⟩ := linear_combination_of_evaluations t x
      obtain ⟨b, w'⟩ := h1 x
      rw [hom_identity_action] at w'
      simp only [map_mul, map_pow, map_prod, r]
      rw [w' (E.symm _)]
      nth_rw 1 [w']
      simp only [w, E.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring)
    have q := (u l q).mul ((u l q).pow (a + 1))
    rw [← map_pow, ← map_mul, this, map_mul] at q
    exact isUnit_of_mul_isUnit_left q
  refine ⟨(T₀.val.map (E.symm fun _ => ·) + .replicate (m.e - T₀.card) (E.symm fun _ => i)).toFinsupp, (h3 _).2 ⟨?_, T₀, k, fun l q =>
    ⟨E.symm fun _ => l, by simp [q, funext_iff], 0, by simp⟩⟩, fun l q => ?_⟩
  · exact (Multiset.toFinsupp_sum_eq _).trans (by simp [h2 _ k])
  · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at q
    obtain ⟨l, q, rfl⟩ | ⟨-, rfl⟩ := q
    exacts [v l (.inr q), v i (.inl rfl)]
theorem span_of_algebra_map_image : W.germ_data_structure o m ε.symm := fun x τ c => by
  let S := (nonZeroDivisors ℂ).comap (T.ev x)
  have hS : S ≤ nonZeroDivisors T.R := fun _ k => mem_nonZeroDivisors_of_ne_zero (eval_nonzero_implies_nonzero (nonZeroDivisors.ne_zero k))
  have u : ∀ r : S, IsUnit (τ.toRingHom r) := fun r =>
    MvPowerSeries.isUnit_iff_constantCoeff.2 ((c r).symm ▸ (nonZeroDivisors.ne_zero r.2).isUnit)
  have v := fun a : W.L (o.pr x) => (t.ev x _ _).1 (rel_exists_ev (pr_maps_to_D_X o x) a)
  let k := ((T.φ.comp ψ.toRingHom).comp (W.L (o.pr x)).subtype).codRestrict (Localization.subalgebra.ofField T.Ω S hS) fun a =>
    let ⟨_, p, _, q, _, _, _, q0, w, _⟩ := v a
    ⟨p, q, mem_nonZeroDivisors_of_ne_zero q0, (eq_mul_inv_iff_mul_eq₀ (inclusion_map_nonzero_preserved (eval_nonzero_implies_nonzero q0))).2 w⟩
  have key : ∀ (a : W.L (o.pr x)) p q, T.φ (ψ a) * T.ι q = T.ι p → IsLocalization.lift u (k a) * τ q = τ p := fun a p q w => by
    have := congrArg (IsLocalization.lift u) (Subtype.ext w : k a * algebraMap _ _ q = algebraMap _ _ p)
    rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this
  refine ⟨(IsLocalization.lift u).comp k, fun a => ?_, fun i n => ⟨(ev_nonzero_iff_theta_nonzero_zeta_theta_valuation_subring t).2 n, fun β l a r => key a _ _ ?_⟩⟩
  · obtain ⟨_, p, _, q, _, _, _, q0, w, r⟩ := v a
    have := congrArg MvPowerSeries.constantCoeff (key a p q w)
    rw [map_mul, c, c, ← r] at this
    exact mul_right_cancel₀ q0 this
  · rw [r, integer_matrix_one t, div_mul_cancel₀ _ (inclusion_map_nonzero_preserved (eval_nonzero_implies_nonzero ((ev_nonzero_iff_theta_nonzero_zeta_theta_valuation_subring t).2 n)))]
theorem den (E : Finset W.F) : ∃ y ∈ D.X, ∀ a ∈ E, ∃ z, W.set_indicator_representation y a z ∧ (z = 0 → a = 0) := by
  classical
  choose j p q dp dq q0 w using fun a => uniform_ratio_holds (ψ a)
  have p0 : ∀ a, p a = 0 → a = 0 := fun a u => by simpa [u, q0] using w a
  obtain ⟨x, n⟩ := not_forall.1 (mt injective_eventually (Finset.prod_ne_zero_iff.2 fun a (k : a ∈ E.erase 0) =>
    mul_ne_zero (mt (p0 a) (Finset.ne_of_mem_erase k)) (q0 a)))
  rw [map_prod] at n
  refine ⟨_, pr_maps_to_D_X o x, fun a k => ?_⟩
  rcases eq_or_ne a 0 with rfl | u
  · exact ⟨0, cong_app_zero (pr_maps_to_D_X o x), fun _ => rfl⟩
  have := Finset.prod_ne_zero_iff.1 n a (Finset.mem_erase.2 ⟨u, k⟩)
  rw [map_mul, mul_ne_zero_iff] at this
  exact ⟨_, relate_eigenvalues_W t (dp a) (dq a) this.2 (w a) (div_mul_cancel₀ _ this.2), fun r => (div_ne_zero this.1 this.2 r).elim⟩
theorem p_adic_norm_formula (i) : W.B ⊤ 3 i ≤ W.Z ⊤ i := fun a u => by
  by_cases n : W.ζ 1 i = 0
  · have v : IsIntegral algebraic_closure_Q_in_C a := isIntegral_trans (A := integralClosure algebraic_closure_Q_in_C W.F) a (is_integral_mono_integral_extension_automorphism (Z_O_i_le_S (S := (integralClosure algebraic_closure_Q_in_C W.F).toSubring)
      (integral_closure_le_of_mem fun c _ => isIntegral_algebraMap) fun l => by simp [arithmetic_data_bundle_integral_extension_automorphism.f, n]) u.2)
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one algebraic_closure_Q_in_C a (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible v))
    exact le_sup_left (a := ring_hom_agreement_on_vanishing_elements _ _) (coeq_mem_span trivial)
  obtain ⟨e, h⟩ := unit_sum_mod_p t n
  obtain ⟨j, f, p, -, rfl⟩ := B_element_has_preimage (V := ⊤) t h three_is_positive_and_divisible_by_three t.is.1.tag_of u
  exact e_maps_integral_closure_into_Z (V := ⊤) t h f (m.root_space_is_top (m.mem_B_iff_mem_Galois_and_integral.1 p).1)
omit t
theorem a_le_t_minus_invR_times_J : tree_edge := fun D C s K T o m ε W ψ _ _ _ t => by
  refine ⟨fun y k => ?_, den t, fun d α h y k a z => ?_, fun d α h i l => ?_, fun d α d' β h h' => ?_, fun a => ?_, fun y k i => ?_,
    fun M i η v c n ⟨T₀, k, u⟩ => ?_, fun M i η y y' v n p p' => ?_, fun γ h y k u => ?_, p_adic_norm_formula t, span_of_algebra_map_image t⟩
  · obtain ⟨x, rfl⟩ := pr_surjective_onto_D_X o k
    refine ⟨fun c => relate_eigenvalues_W t (graded_component_zero_of_algebra_map c) conj_one_eq_one (by simp) (by rw [t.cs, map_one, mul_one]) (by simp), fun a n => ?_⟩
    obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev x _ _).1 (rel_exists_ev k a)
    have p0 : T.ev x p ≠ 0 := r ▸ mul_ne_zero n q0
    exact (relate_eigenvalues_W t dq dp p0 (by rw [map_inv₀, map_inv₀, ← w, inv_mul_cancel_left₀ (left_ne_zero_of_mul (w ▸ inclusion_map_nonzero_preserved (eval_nonzero_implies_nonzero p0)))])
      (div_mul_cancel₀ _ p0)).lift_zero_mem
  · obtain ⟨x, rfl⟩ := pr_surjective_onto_D_X o k
    obtain ⟨g, rfl⟩ := matrix_map_surjectivity_onto_rational_element o h
    rw [← o.eqv]
    exact ⟨fun u => pi_inv_left_inverse t g a ▸ unit_equiv_under_group_action t ((inv_smul_smul g x).symm ▸ u), unit_equiv_under_group_action t⟩
  · obtain ⟨g, rfl⟩ := matrix_map_surjectivity_onto_rational_element o h
    have q : ∀ {e}, valuation_ratio_condition_valuation_dependent_determinant ψ (m.z (ε.symm i)) e → e (T.ρ g⁻¹ (m.z (ε.symm l))) = W.ζ (o.mat g) l / W.ζ 1 i := fun h =>
      inj ψ (by rw [h.2 1 _ (rho_invariant (m.integer_matrix_one _)), integer_matrix_one t, pow_one])
    refine ⟨?_, fun y k => ?_⟩
    · by_cases n : W.ζ 1 i = 0
      · rw [n, div_zero]; exact zero_mem _
      obtain ⟨e, h⟩ := unit_sum_mod_p t n
      exact q h ▸ e_maps_integral_element_into_integral_closure (V := ⊤) t h (m.all_elements_integral _)
    obtain ⟨c, r⟩ := vanishing_of_matrix_power t
    obtain ⟨u, v, w⟩ := (o.sc y k).2 g
    refine ⟨fun n => u.ne_zero (by rw [w, n, zero_pow T.kpos.ne']), fun n => ?_⟩
    have n' := ((r y k).2 i).trans_ne (mul_ne_zero (r y k).1 n)
    obtain ⟨e, h'⟩ := unit_sum_mod_p t ((zeta_nonzero_iff_z_ne_zero t).2 (eval_nonzero_implies_nonzero n'))
    have a := unit_ratio_witness t h' n' (rho_invariant (g := g⁻¹) (m.integer_matrix_one (ε.symm l)))
    have b := unit_ratio_witness t h' n' (m.integer_matrix_one (ε.symm l))
    have r' := (r _ (action_preserves_X_integral_extension_automorphism h k)).2 l
    rw [v, arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois, mul_comm, ← eq_div_iff u.ne_zero] at r'
    rw [q h', rho_ev_commute, inv_inv, r', div_div] at a
    rw [e_of_z_symm_eq_f t h', (r y k).2 l] at b
    rw [(o.sc y k).1, (r y k).2 i, pow_one] at a b
    rw [mul_left_comm] at a
    rw [mul_div_mul_left _ _ (r y k).1] at a b
    exact ⟨by rwa [t.is.2.2, ← w], b⟩
  · obtain ⟨g, rfl⟩ := matrix_map_surjectivity_onto_rational_element o h
    obtain ⟨g', rfl⟩ := matrix_map_surjectivity_onto_rational_element o h'
    refine ⟨fun i l => inj ψ ?_, fun γ k => funext fun l => inj ψ (mul_right_cancel₀ (inclusion_map_nonzero_preserved T.nu_nonzero_parabolic.1) ?_)⟩
    · rw [← map_mul, twist_unit t, t.pi, integer_matrix_one t, map_div₀, ext_iota_commutes, ext_iota_commutes, mul_inv_rev, rho_mul_graded_algebra_evaluation_complex]; rfl
    · obtain ⟨c, u, w⟩ := bounded_rel_index_implies_property t.is.1.tag_of k
      rw [← w, ← map_mul, t.main_bounded_result, t.main_bounded_result, mul_inv_rev, rho_mul_graded_algebra_evaluation_complex, m.z_in_gamma_invariant _ _ (inv_mem u)]
  · obtain ⟨j, p, q, -, -, q0, w⟩ := uniform_ratio_holds (ψ a)
    obtain ⟨A, v, r⟩ := m.congruence_subset ![p, q]
    obtain ⟨M, n, u⟩ := (o.op A).1 v.op
    refine ⟨3 * M, ⟨by positivity, dvd_mul_right _ _⟩, fixed_field_antitone (dvd_mul_left _ _) (invariant_characterization.2 fun γ k => ?_)⟩
    obtain ⟨g, c⟩ := matrix_map_surjectivity_onto_rational_element o (unit_for k)
    have := equiv_action_compatibility_valuation_dependent_determinant t w g
    rw [show T.ρ g⁻¹ p = p from r 0 _ (inv_mem (u g γ k c)), show T.ρ g⁻¹ q = q from r 1 _ (inv_mem (u g γ k c)), ← w, c] at this
    exact inj ψ (mul_right_cancel₀ (inclusion_map_nonzero_preserved q0) this)
  · obtain ⟨x, rfl⟩ := pr_surjective_onto_D_X o k
    rw [← ev_nonzero_iff_theta_nonzero_zeta_theta_valuation_subring t]
    refine ⟨fun n => ⟨(zeta_nonzero_iff_z_ne_zero t).2 (eval_nonzero_implies_nonzero n), fun a u => ?_⟩, fun n => ev_nonzero_from_zeta t n.1 fun l => n.2 (subset_integral_closure (f_i_l_in_Z_O_i l))⟩
    obtain ⟨e, h⟩ := unit_sum_mod_p t ((zeta_nonzero_iff_z_ne_zero t).2 (eval_nonzero_implies_nonzero n))
    obtain ⟨j, f, -, q, rfl⟩ := integral_Z_element_has_integral_preimage (V := ⊤) t h u
    exact (unit_ratio_witness t h n q).lift_zero_mem
  · obtain ⟨e, h⟩ := unit_sum_mod_p t n
    obtain ⟨A, L⟩ := exists_subgroup_for_N o M
    have l := set_A_satisfies_good_parameters t.is.1 v L
    let p : symplectic_structure A →+* ℂ := η.comp (e.restrict _ _ fun f r => e_maps_integral_closure_B_into_B (V := ⊤) t h v L f (arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.valuation_top_membership r))
    let y : m.κ → symplectic_structure A := fun k => ⟨_, fun g r => m.z_in_gamma_invariant k g (l.le r)⟩
    have p1 : p (y (ε.symm i)) = 1 := (congrArg η (Subtype.ext (h.one_2 (m.integer_matrix_one _)))).trans η.map_one
    obtain ⟨x, r⟩ := m.exists_shift_adjusting (symplectic_structure A).val ⟨p, fun b => c _ b (e_preserves_algebra_map t h b)⟩ l.op (·.2) (fun b w => (congrArg p (Subtype.ext w)).trans p.map_zero)
      y (fun _ => rfl) ((Z_F_family t k i (symplectic_structure A).val.toRingHom Subtype.val_injective y (fun _ => rfl) p fun l q => q.elim
        (fun q => q ▸ p1 ▸ isUnit_one) fun q => (u l q _ (e_of_z_symm_eq_f t h l)).isUnit).imp fun _ => And.imp_right fun w k q => (w k q).ne_zero)
    refine ⟨o.pr x, fun ⟨a, w⟩ => ?_⟩
    obtain ⟨j, f, q, -, rfl⟩ := B_element_has_preimage (V := ⊤) t h v L w
    exact (r ⟨f, (m.mem_B_iff_mem_Galois_and_integral.1 q).1⟩ : η _ = T.ev x f).symm ▸ unit_ev_at_one t h ((r (y _)).symm.trans p1) f
  · obtain ⟨e, h⟩ := unit_sum_mod_p t n
    obtain ⟨A, L⟩ := exists_subgroup_for_N o M
    have l := set_A_satisfies_good_parameters t.is.1 v L
    have b := e_maps_integral_closure_B_into_B (V := ⊤) t h v L
    have q : ∀ {y}, W.triplet_structure y η → ∃ x, o.pr x = y ∧ ∀ f r, T.ev x f = η ⟨_, b f r⟩ := fun p => by
      obtain ⟨x, rfl⟩ := pr_surjective_onto_D_X o p.lift_zero_mem
      obtain ⟨x', r, w⟩ := normalize_eigenvalue o (ev_nonzero_from_zeta t n fun k => p.le (e_of_z_symm_eq_f t h k ▸ b _ (m.integral_closure_top_le_B l.le (m.z_in_A_V_K _ _))))
      exact ⟨x', r, fun f u => (r ▸ unit_ev_at_one t h w f).is_lift_unique (p ⟨_, b f u⟩)⟩
    obtain ⟨x, rfl, r⟩ := q p
    obtain ⟨x', rfl, r'⟩ := q p'
    obtain ⟨g, u, rfl⟩ := m.sep A l.op l.le x x' fun f k => (r' f (arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.valuation_top_membership k)).trans (r f (arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.valuation_top_membership k)).symm
    obtain ⟨γ, w, c⟩ := (membership_iff_matrix_equals_embedding L).1 u
    exact ⟨γ, w, by rw [o.eqv, c, hom_group_action_equiv]⟩
  · obtain ⟨x, rfl⟩ := pr_surjective_onto_D_X o k
    obtain ⟨g, r, w⟩ := bounded_rel_index_implies_property t.is.1.tag_of h
    obtain ⟨c, q⟩ := (o.im.2 x (g • x)).1 (by rw [o.eqv, w, hom_group_action_equiv, u])
    rw [m.free g r x c q, map_one, ← norm_one_integral_extension_automorphism] at w
    exact Units.ext (norm_injective w).symm

end almost_complex_lattice_automorphic.integral_extension_automorphism.span_of_pair
