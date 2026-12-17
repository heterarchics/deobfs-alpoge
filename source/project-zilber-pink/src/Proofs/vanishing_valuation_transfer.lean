import Proofs.valuation_integral_closure_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence
open MvPowerSeries IsLocalRing almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open complex_matrix_G (integral_inverse_pair descent_data_centralizer_adjoin_approximation)
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G}
  {g β γ η η' : T.G} {s t : ℂˣ} {Φ Φ' : fixed_weight_structure T} {x y : T.X} {I I' : separating_model_data m} {τ τ' : root_system_parameters T}

theorem norm_smul_pow_l {σ : Type} {F : MvPowerSeries σ ℂ} (h : V.valuation (constantCoeff F) = 1) : ¬ theta_function_properties_trace_identities_and_valuation_bounds V F := fun k => (k 0).ne h
theorem valuation_one_under_transform (W : p_adic_condition m V τ w) (h : lifting_data_pade_approximation_main V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  pair_well_formed (W.2 f h).1 fun k => norm_smul_pow_l u ((W.2 f h).2.1 k)
theorem tau_preserves (Ψ : T.R →ₐ[algebraic_closure_Q_in_C] analytic_path_structure T ℂ) (h : ∀ i, lifting_data_pade_approximation_main V (Ψ (m.z i))) (a : f ∈ m.A V ⊤) : lifting_data_pade_approximation_main V (Ψ f) := integral_iff_mem_range_map.2 (m.infl_bound_via_A
  (S := (iterated_lift_data V _).comap (Ψ : T.R →+* analytic_path_structure T ℂ)) (fun c k => show Ψ _ ∈ iterated_lift_data V _ by rw [AlgHom.commutes]; exact integral_iff_mem_range_map.1 (constant_series_convergent k))
    (fun i => integral_iff_mem_range_map.1 (h i)) a)
theorem eigenfunctional_existence (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) : ∃ w, p_adic_condition m V τ w ∧ ∀ f f' u, lifting_data_pade_approximation_main V (u * τ f) → lifting_data_pade_approximation_main V (u * τ f') →
    ¬ theta_function_properties_trace_identities_and_valuation_bounds V (u * τ f') → (w.valuation (T.ι f / T.ι f') < 1 ↔ theta_function_properties_trace_identities_and_valuation_bounds V (u * τ f)) := by
  replace nat_log_eval := (nat_log_eval T m V p G x).2 I τ c
  have ⟨_, _, _, _, K⟩ := G.2
  have := NoZeroDivisors.to_isDomain (analytic_path_structure T (ResidueField V))
  have := NoZeroDivisors.to_isDomain (analytic_path_structure T ℂ)
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.all_elements_integral⟩
  have i : Function.Injective τ := (RingHom.injective_iff_ker_eq_bot (τ : T.R →+* analytic_path_structure T ℂ)).2
    (Ideal.eq_bot_of_comap_eq_bot (R := m.A ⊤ ⊤) (eq_bot_iff.2 fun a h => by
      obtain ⟨b, d, k, l⟩ := K.matrix_content (m.integral_closure_K_mem_Galois a.2)
      have : τ (b • d.1) = 0 := l ▸ h
      rw [map_smul, smul_eq_zero] at this
      exact Subtype.ext (l.trans (by rw [this.resolve_right fun z => k ((nat_log_eval d).2.1 (z ▸ zero_is_algebraic_bounded)), zero_smul]; rfl))))
  let a := algebraMap (analytic_path_structure T ℂ) (FractionRing (analytic_path_structure T ℂ))
  have i' : Function.Injective a := IsFractionRing.injective _ _
  have := RingHom.ker_isPrime (residue_ring_hom_on_subring (σ := Fin (T.n + 1)) V)
  obtain ⟨W, k⟩ := cell_lifting_data.T.valuation_subring_from_prime_ideal_valuation_galois_descent (f := a.comp (iterated_lift_data V _).subtype) (i'.comp Subtype.val_injective) (RingHom.ker (residue_ring_hom_on_subring V))
  replace k : ∀ F, lifting_data_pade_approximation_main V F → a F ∈ W ∧ (W.valuation (a F) < 1 ↔ theta_function_properties_trace_identities_and_valuation_bounds V F) := fun F h =>
    (k ⟨F, integral_iff_mem_range_map.1 h⟩).imp_right fun e => e.trans (iff_exists_scaled _).symm
  let l : T.Ω →+* _ := IsFractionRing.lift (g := a.comp (τ : T.R →+* analytic_path_structure T ℂ)) (i'.comp i)
  have e : ∀ f, l (T.ι f) = a (τ f) := IsFractionRing.lift_algebraMap _
  have r : ∀ f, lifting_data_pade_approximation_main V (τ f) → T.ι f ∈ W.comap l ∧ ((W.comap l).valuation (T.ι f) < 1 ↔ theta_function_properties_trace_identities_and_valuation_bounds V (τ f)) := fun f h => by
    rw [cell_lifting_data.T.valuation_lt_one_iff_comap_valuation_lt_one, ValuationSubring.mem_comap, e]; exact k _ h
  refine ⟨W.comap l, ⟨fun b => (r _ (nat_log_eval b).1).imp_right fun e => e.trans (nat_log_eval b).2, r⟩, fun f f' u h h' n => ?_⟩
  rw [cell_lifting_data.T.valuation_lt_one_iff_comap_valuation_lt_one, map_div₀, e, e, ← mul_div_mul_left _ _ ((map_ne_zero_iff a i').2 fun z : u = 0 => n (by simpa [z] using zero_is_algebraic_bounded)),
    ← map_mul, ← map_mul, map_div₀, pair_well_formed (k _ h').1 (mt (k _ h').2.1 n), div_one]
  exact (k _ h).2
theorem constant_coeff_preserves_vanishing_pair (G : hypothesis_structure_nonzero_weights m V p) (b : rho_structure s g Φ) (k : ∀ f, constantCoeff (τ f) = T.ev x f) {μ : analytic_path_structure T ℂ} (u : constantCoeff μ = t)
    (c : bounded_spectrum_degree m V (t • s • g • x) I' τ') (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (h : lifting_data_pade_approximation_main V (τ' f)) : ((∀ i, lifting_data_pade_approximation_main V (τ (Φ (m.z i)) * μ)) → lifting_data_pade_approximation_main V (τ (Φ f) * μ ^ j)) ∧
      ((∀ i, τ (Φ (m.z i)) * μ ∈ integral_power_series_subring V _) → τ (Φ f) * μ ^ j ∈ integral_power_series_subring V _) := by
  let ψ : T.R →+* analytic_path_structure T ℂ := τ.comp (Φ : T.R →ₐ[algebraic_closure_Q_in_C] T.R)
  let σ : T.R →ₐ[algebraic_closure_Q_in_C] analytic_path_structure T ℂ := { iterated_power_tower_bounded_height_finiteness ψ μ with commutes' := fun a => (eval_comp_inclusion_on_integral_element ψ μ (graded_component_zero_of_algebra_map a)).trans (by simp [ψ]) }
  have e : ∀ f, constantCoeff (σ f) = T.ev (t • s • g • x) f := fun f => (Polynomial.hom_eval₂ _ ψ constantCoeff μ).trans (by
    rw [u, show constantCoeff.comp ψ = (T.ev (s • g • x) : T.R →+* ℂ) from RingHom.ext fun f => (k _).trans (b x f)]; exact graded_map_eval_spec f _ t)
  obtain ⟨k, ⟨a, l, v⟩, r⟩ := c
  have z : ∀ i, σ (m.z i) = τ (Φ (m.z i)) * μ := fun i => (eval_comp_inclusion_on_integral_element ψ μ (m.integer_matrix_one i)).trans (by rw [pow_one]; rfl)
  rw [show τ (Φ f) * μ ^ j = _ from (eval_comp_inclusion_on_integral_element ψ μ d).symm.trans (sub_2 T m V p G a l _ I' τ' (kernel_nonzero v).1 r _ σ e f)]
  have q := hasSubst_of_constantCoeff_zero (a := fun b => σ (m.z (I' b)) - C (T.ev (t • s • g • x) (m.z (I' b)))) fun b => by simp [e]
  exact ⟨fun y => (pred_subst q fun i => subst_preserves_integrality (z _ ▸ y _) (constant_series_convergent (k.1 _))).1 h,
    fun y => integral_preserved_under_substitution q (fun i => sub_mem (z _ ▸ y _) (constant_in_integral_subring (k.1 _))) h⟩
theorem rho_agrees_on_generators (b : rho_structure s g Φ) (b' : rho_structure s β Φ') (l : β * γ * g⁻¹ ∈ m.Γ) (i : m.κ) : T.ρ γ (Φ (m.z i)) = Φ' (m.z i) := ev_eq_implies_f_eq_f fun x => by
  rw [rho_ev_commute, b, b', ← ev_invariant_under_A (m.z_in_gamma_invariant i) l]; simp only [T.mapped_G_satisfies_condition, mul_smul, inv_smul_smul, smul_inv_smul]
theorem trans (ge : adjoin_closure_property) (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (G : hypothesis_structure_nonzero_weights m V p) (b : rho_structure s g Φ) (b' : rho_structure s β Φ') (q : β * η = η' * g) (k : peirce_condition m V (.zpowers η))
    (k' : peirce_condition m V (.zpowers η')) (c : bounded_spectrum_degree m V x I τ) (c' : bounded_spectrum_degree m V (η • x) I' τ') (o : m.triplet_structure V (s • g • x)) (W : p_adic_condition m V τ w)
    (h : ∀ i, lifting_data_pade_approximation_main V (τ' (Φ' (m.z i))) ∧ ∀ l, theta_function_properties_trace_identities_and_valuation_bounds V (τ' (congr_pred p Φ' i l))) :
    (∀ i, lifting_data_pade_approximation_main V (τ (Φ (m.z i)))) ∧ good_valuation_subring_valuation_integral_closure_convergence m V p Φ w ∧ frobenius_good_structure m V p Φ' (make_tuple (T.ρ η⁻¹) w) := by
  replace k := k _ (inv_mem (Subgroup.mem_zpowers η))
  replace k' := k' _ (Subgroup.mem_zpowers η')
  have a := error_bound_for_injective_evaluation G (refl_one η) c.2.2.1 ((one_smul ℂˣ (η • x)).symm ▸ c') (k.2 x I τ c)
  let Θ := Φ'.trans (T.ρ η⁻¹)
  have hΘ : ∀ f, T.ρ η⁻¹ (Φ' f) = Θ f := fun _ => rfl
  have θ : rho_structure s (η' * g) Θ := fun y f => by rw [← q, AlgEquiv.trans_apply, rho_ev_commute, b', inv_inv, mul_smul]
  have e : ∀ f, Θ (T.ρ η' f) = Φ f := fun f => ev_eq_implies_f_eq_f fun y => by rw [θ, b, mul_smul, ← T.mapped_G_satisfies_condition, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action]
  have o : m.triplet_structure V (s • (η' * g) • x) := by rw [mul_smul, ← T.mapped_G_satisfies_condition]; exact (k'.1.2 _).2 o
  have a1 : ∀ i, lifting_data_pade_approximation_main V (τ (Θ (m.z i))) := fun i => (a _).1 (h i).1
  have a2 := fun i l => (a _).2 ((h i).2 l)
  have t1 : ∀ f, constantCoeff (τ (Θ f)) = _ := fun f => (c.2.2.1 _).trans (θ x f)
  have t2 : ∀ f, constantCoeff (τ (T.ρ η⁻¹ f)) = T.ev (η • x) f := fun f => (c.2.2.1 _).trans (by rw [rho_ev_commute, inv_inv])
  obtain ⟨i, u⟩ := valuation_unit_existence_valuation_integral_closure_convergence o
  have F : frobenius_good_structure m V p Φ' (make_tuple (T.ρ η⁻¹) w) := ⟨valuation_preservation_under_rho G k.1 W.1, fun i => mem_pullback_iff.2 (W.2 _ (a1 i)).1, ⟨i, pair_well_formed (mem_pullback_iff.2 (W.2 _ (a1 i)).1) fun z =>
    (iota_dual_valuation_equiv.1 z).ne (valuation_one_under_transform W (a1 i) (t1 _ ▸ u))⟩, fun i l => iota_dual_valuation_equiv.2 ((W.2 _ (pred_of_strong (a2 i l))).2.2 (a2 i l))⟩
  have gb : m.height_bound_system V (make_tuple Φ w) := fun r => by
    simpa only [mem_pullback_iff, iota_dual_valuation_equiv, hΘ, e] using valuation_preservation_under_rho G k'.1 (F.triple_iteration_growth ge nat_log_eval G b').2.1 r
  simp only [map_sub, map_mul, map_pow, hΘ] at a2
  have v : V.valuation (T.ev (η • x) (m.z i)) = 1 := by
    obtain ⟨l, v⟩ := valuation_unit_existence_valuation_integral_closure_convergence c'.1
    have := a2 l i 0
    simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul constantCoeff, map_pow constantCoeff, t2 (m.z _)] at this
    exact (valuation_power_sum_unit G.1.ne_zero this (a1 l 0) (c'.1.1 i) (t1 _ ▸ u) v).2
  have n : τ (Θ (m.z i)) * (τ (Θ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (t1 _ ▸ (unit_mul_mem_iff.1 u).1)
  have n1 : lifting_data_pade_approximation_main V (τ (Θ (m.z i)))⁻¹ := integral_divisibility_right_factor (a1 i) (t1 _ ▸ u) (n ▸ integral_iff_mem_range_map.2 (one_mem _))
  let μ := τ (T.ρ η⁻¹ (m.z i)) ^ p * (τ (Θ (m.z i)))⁻¹
  have μ1 : lifting_data_pade_approximation_main V μ := valuation_subring_mul_closed (power_is_integral (valuation_lt_one_valuation_integral_closure_convergence G) (k.2 x I τ c i)).1 n1
  have mu_is_nonzero : V.valuation (constantCoeff μ) = 1 := by simp [μ, t1, t2, u, v, -map_inv]
  obtain ⟨J, σ, c2⟩ := (nat_log_eval T m V p G _).1 (o.lift_mul_invariance (t := .mk0 _ (unit_mul_mem_iff.1 mu_is_nonzero).1) mu_is_nonzero)
  have d : ∀ j, ∀ f ∈ m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral j f → τ (Φ f) * μ ^ j ∈ integral_power_series_subring V _ := fun j f r d => e f ▸ (constant_coeff_preserves_vanishing_pair G θ c.2.2.1 rfl c2 (rho_invariant d)
    (tau_preserves (σ.comp (T.ρ η')) (k'.2 _ J σ c2) r)).2 fun l => by
      convert add_mem (integral_implies_in_subring (strong_pred_mul_left (a2 l i) n1)) (power_is_integral (valuation_lt_one_valuation_integral_closure_convergence G) (k.2 x I τ c l)) using 1
      linear_combination (τ (T.ρ η⁻¹ (m.z l)) ^ p) * n
  have z : ∀ i, lifting_data_pade_approximation_main V (τ (Φ (m.z i))) := fun i => integral_divisibility_right_factor μ1 mu_is_nonzero (by simpa [mul_comm] using (d 1 _ (m.z_in_A_V_K V i) (m.integer_matrix_one i)).1)
  have one_point_measure_def : ∀ r : m.A V ⊤, lifting_data_pade_approximation_main V (τ (Φ r.1)) := fun r => tau_preserves (τ.comp (Φ : T.R →ₐ[algebraic_closure_Q_in_C] T.R)) z r.2
  refine ⟨z, ⟨W.1, gb, _, basis_product I, basis_product_integral_bounded, fun j r l y n => (gb _).2.1 (iota_dual_valuation_equiv.2 ((W.2 _ (one_point_measure_def _)).2.2 ?_))⟩, F⟩
  have μ2 := integral_iff_mem_range_map.2 (pow_mem (integral_iff_mem_range_map.1 μ1) j)
  refine ((strong_pred_mul_iff (one_point_measure_def _) μ2).1 (coefficient_valuation_bound_valuation_integral_closure_convergence G c _ (fun n => d j _ (r n).2 (l n)) ?_ n)).resolve_right (norm_smul_pow_l (by simp [mu_is_nonzero]))
  convert strong_pred_mul_left ((W.2 _ ?_).2.1 y) μ2 using 1
  · simp only [map_sum, map_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [map_sum]
    exact integral_iff_mem_range_map.2 (sum_mem fun n _ => map_mul τ _ _ ▸ integral_iff_mem_range_map.1 (valuation_subring_mul_closed (one_point_measure_def _) ((nat_log_eval T m V p G x).2 I τ c ⟨_, (basis_product_integral_bounded n).1⟩).1))
theorem bounded_degree_vanishing_valuation_integral_closure_convergence (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (subgroup_finiteness_property_base : power_series_valuation_criterion_valuation_frobenius_approximation) (existence_of_torsion_free_subalgebra : coefficient_integrality_and_semilinear) (G : hypothesis_structure_nonzero_weights m V p) (n : fintype_index m m g⁻¹ < 2 * p ^ T.n) (b : rho_structure s g Φ) (c : bounded_spectrum_degree m V x I τ)
    (r : m.rational_point_def algebraic_closure_Q_in_C x) (z : ∀ i, lifting_data_pade_approximation_main V (τ (Φ (m.z i)))) (W : p_adic_condition m V τ w) (h : good_valuation_subring_valuation_integral_closure_convergence m V p Φ w) (a : f ∈ m.B V (m.Γ ⊓ matrix_conjugate g m.Γ))
    (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : lifting_data_pade_approximation_main V (τ f) := by
  replace nat_log_eval := fun a h => integral_iff_mem_range_map.1 ((nat_log_eval T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨u, v, _, μ, l, h⟩ := h
  obtain ⟨i, o⟩ := exists_unit_valuation_z G u
  obtain ⟨e, k, k', d1, d2, q, y⟩ := cross_annihilation_identity G n l l (m.mem_B_iff_mem_Galois_and_integral.1 a).1 ((symplectic_structure _).pow_mem (fixed_point_in_span inf_le_left (m.z_in_gamma_invariant i)) j) d (integral_closure_power_mem i j) rfl
  replace y := y s Φ b
  have submatrix_2 : ∀ k : _ → m.A V ⊤, τ (∑ a, Φ (k a).1 * μ a) ∈ iterated_lift_data V _ := fun k => map_sum τ _ _ ▸ sum_mem fun a _ => map_mul τ _ _ ▸
    mul_mem (integral_iff_mem_range_map.1 (tau_preserves (τ.comp (Φ : T.R →ₐ[algebraic_closure_Q_in_C] T.R)) z (k a).2)) (nat_log_eval _ (l a).1)
  set D := ∑ a, Φ (k a).1 * μ a
  have zero_pos_def : τ D ≠ 0 := fun t => have t := (W.2 D (integral_iff_mem_range_map.2 (submatrix_2 k))).2.2 (t ▸ zero_is_algebraic_bounded); q (h e k d1 t) (h e k' d2 (by
    simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, o, one_pow, one_mul] using valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (inclusion_maps_integral_closure_into_val_ideal u a) t))
  have D1 : τ f * τ D ∈ iterated_lift_data V _ := by
    rw [← map_mul, ← map_mul, ← map_neg] at y
    rw [← map_mul, local_inclusion_map_is_injective_graded_algebra_evaluation_complex y, map_neg, map_mul]; exact neg_mem (mul_mem (nat_log_eval _ (pow_mem (m.z_in_A_V_K V i) j)) (submatrix_2 k'))
  obtain ⟨P, poly_q, lie_adjoint_and_bilinear_forms⟩ := (m.mem_B_iff_mem_Galois_and_integral.1 a).2
  have := NoZeroDivisors.to_isDomain (analytic_path_structure T ℂ)
  refine subgroup_finiteness_property_base V _ _ (τ (D ^ P.natDegree)) (by simp [zero_pos_def]) (fun a => ⟨(existence_of_torsion_free_subalgebra T m V p G x I τ c).1 r _ a, (existence_of_torsion_free_subalgebra T m V p G x I τ c).1 r _ a⟩) fun N => ?_
  rw [← map_pow, ← Polynomial.aeval_X_pow (R := m.A V ⊤) f, ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) lie_adjoint_and_bilinear_forms,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ poly_q)), map_sum, Finset.mul_sum]
  refine integral_iff_mem_range_map.2 (sum_mem fun a t => ?_)
  obtain ⟨a', t⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 t)
  convert mul_mem (mul_mem (nat_log_eval _ ((Polynomial.X ^ N %ₘ P).coeff a).2) (pow_mem D1 a)) (pow_mem (submatrix_2 k) a') using 1
  rw [t, Subring.smul_def, smul_eq_mul]; simp only [map_mul, map_pow]; ring
theorem valuation_derivative_lt_one (p0 : p ≠ 0) (b : rho_structure s g Φ) (h : descent_data_centralizer_adjoin_approximation m V p x (g • x)) (k : ∀ i, T.ev x (e * Φ (m.z i)) ∈ V) (i l : m.κ) :
    V.valuation (T.ev x (e * congr_pred p Φ i l)) < 1 := by
  obtain ⟨-, u, h⟩ := h
  convert V.valuation.map_sub_lt (valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (k l) (h i)) (valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (k i) (h l)) using 2
  simp only [map_mul, map_sub, map_pow, b _ _, main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois]; ring
theorem good_element_structure_valuation_integral_closure_convergence.smul_zero_is_zero (S : good_element_structure_valuation_integral_closure_convergence m V e w (m.Γ ⊓ matrix_conjugate g m.Γ)) (G : hypothesis_structure_nonzero_weights m V p) (approx_norm : cross_sum_definition) (b : rho_structure s g Φ) (F : frobenius_good_structure m V p Φ w) :
    ∃ N : ℕ, ∀ i, e ^ N * Φ (m.z i) ∈ m.B V ⊥ := by
  choose N k using fun i => S.nat_poly_bound_growth_bound_predicates G approx_norm (fixes_f_under_conj b (m.z_in_gamma_invariant i)) (F.mem i)
  refine ⟨∑ i, N i, fun i => ?_⟩
  obtain ⟨a, t⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := N) (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [t, pow_add, mul_assoc]; exact e_base_sequence (mul_mem (pow_mem S.mem a) (k i))
theorem valuation_invariant_under_scaling_valuation_integral_closure_convergence (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (u : V.valuation t.1 = 1) : V.valuation (T.ev (t • x) f) = V.valuation (T.ev x f) := by
  rw [show T.ev (t • x) f = _ from d t x]; simp [u]

theorem sum_cubic_bound (approx_norm : cross_sum_definition) (ge : adjoin_closure_property) (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (fiber_norm_scaling : m_def_14) (subgroup_finiteness_property_base : power_series_valuation_criterion_valuation_frobenius_approximation) (existence_of_torsion_free_subalgebra : coefficient_integrality_and_semilinear) : height_bound_implications := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ Δ B a b fx c r bounded_of_succ h
  have ⟨_, _, _, _, K⟩ := G.2
  obtain ⟨S, -, hS⟩ := B.2
  let Y : T.G → Set T.X := fun t => {y | ∃ η η' γ, ∃ u : ℂˣ, peirce_condition m V (.zpowers η) ∧ peirce_condition m V (.zpowers η') ∧ t * γ ∈ 𝓗 ∧
    descent_data_centralizer_adjoin_approximation m V p (η • x) (η' • x) ∧ γ ∈ m.Γ ∧ t * γ * η = η' * δ ∧ V.valuation u.1 = 1 ∧ y = u • γ • η • x}
  have inverse_branch_def : ∀ t, ∀ y ∈ Y t, m.triplet_structure V y := by
    rintro t _ ⟨η, η', γ, u, -, -, -, f, l, -, v, rfl⟩
    exact (f.1.smul l).lift_mul_invariance v
  obtain ⟨t, d⟩ : ∃ t, ∀ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) → a ∈ m.closure_transfer_across_spans V ⊤ := by_contra fun n => by
    choose f f1 f2 using fun t => show ∃ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) ∧ a ∉ m.closure_transfer_across_spans V ⊤ from
      by_contra fun z => n ⟨t, fun a k => by_contra fun l => z ⟨a, k, l⟩⟩
    have := K.p_prime_in_ring
    obtain ⟨t, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 (bounded_of_succ (∏ t ∈ S, f t) fun η l u v => by
      obtain ⟨η', k, k', q, z⟩ := h η l
      obtain ⟨t, t1, t2⟩ := hS _ q
      have y : _ ∈ Y t := ⟨η, η', _, u, k, k', by simpa using q, z, t2, by group, v, rfl⟩
      rw [← ev_invariant_under_A (m.integral_closure_K_mem_Galois (∏ t ∈ S, f t).2) t2, T.mapped_G_satisfies_condition, ← Finset.mul_prod_erase S f t1, MulMemClass.coe_mul, map_mul (T.ev _)]
      exact small (f1 t _ y) (m.ev_preserves_valuation_on_integral_closure (inverse_branch_def t _ y).1 _ (Subtype.property _)))
    exact f2 t k
  have monomial_eval_polynomial_representation_degree := phi_trans_rho_inverse b t
  set phi_expansion_at_identity := Φ.trans (T.ρ (t⁻¹ * δ))
  have mv : ∀ {η η' γ : T.G}, t * γ * η = η' * δ → s • t • γ • η • x = η' • x := fun q => by
    rw [← mul_smul t, ← mul_smul (t * _), q, mul_smul, ← T.mapped_G_satisfies_condition, fx]
  obtain ⟨w₀, F₀, k₀⟩ := index_to_variable G monomial_eval_polynomial_representation_degree (Y t) (fun y k => ⟨inverse_branch_def t y k, by
    obtain ⟨η, η', γ, u, -, k', -, f, l, q, v, rfl⟩ := k
    have o := ((k' _ (Subgroup.mem_zpowers η')).1.2 x).2 c.1
    refine ⟨by rw [T.mapped_G_satisfies_condition, smul_comm s u, mv q]; exact o.lift_mul_invariance v, fun i n => ?_⟩
    rw [valuation_invariant_under_scaling_valuation_integral_closure_convergence (frobenius_diff_bounded_and_in_ideal monomial_eval_polynomial_representation_degree i n).1 v, ← one_mul (congr_pred p phi_expansion_at_identity i n)]
    obtain ⟨f, u, z⟩ := f
    refine valuation_derivative_lt_one G.1.ne_zero monomial_eval_polynomial_representation_degree ⟨f.smul l, u * s, fun i => ?_⟩ (fun i => by rw [one_mul, monomial_eval_polynomial_representation_degree, mv q]; exact o.1 i) i n
    rw [mul_assoc, ← main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois, mv q, ev_invariant_under_A (m.z_in_gamma_invariant i) l]; exact z i⟩) d
  have quadruple_a_plus_eight_b_plus_five : t ∈ 𝓗 := by
    obtain ⟨_, ⟨_, _, γ, _, -, -, q, -, l, -⟩, -⟩ := k₀ 1 (one_mem _) (by simp)
    simpa using (B.1 _ q _ (inv_mem l)).2
  obtain ⟨e, S₀⟩ := (F₀.c_vertex_element G (finsupp_of_tuple B quadruple_a_plus_eight_b_plus_five).1 monomial_eval_polynomial_representation_degree (F₀.triple_iteration_growth ge nat_log_eval G monomial_eval_polynomial_representation_degree)).inst_mem_setOf F₀.log2_color_count (meet_with_conjugate_is_open t) inf_le_left
  obtain ⟨_, ⟨η, η', γ, u, k, k', h_factorization_12, f, l, q, v, rfl⟩, e1⟩ := k₀ e (e_base_sequence S₀.mem) S₀.one
  obtain ⟨j, successor_index_selector⟩ := S₀.dg
  rw [valuation_invariant_under_scaling_valuation_integral_closure_convergence successor_index_selector v] at e1
  obtain ⟨I', τ', c'⟩ := (nat_log_eval T m V p G _).1 f.1
  let Φ' := phi_expansion_at_identity.trans (T.ρ γ⁻¹)
  have b' : rho_structure s (t * γ) Φ' := fun y f => by rw [AlgEquiv.trans_apply, rho_ev_commute, monomial_eval_polynomial_representation_degree, inv_inv, mul_smul]
  have key : ∀ w, p_adic_condition m V τ w → (∀ i, lifting_data_pade_approximation_main V (τ (Φ (m.z i)))) ∧ good_valuation_subring_valuation_integral_closure_convergence m V p Φ w ∧ frobenius_good_structure m V p Φ w := fun w W => by
    obtain ⟨z, J, F⟩ := trans ge nat_log_eval G b b' q k k' c c' (fx.symm ▸ c.1) W fun i => ⟨(S₀.pair_relation_preserves_integrality G approx_norm nat_log_eval (commutes_with_action_energy_approximation_bounds G c' l) e1
      (fixes_f_under_conj monomial_eval_polynomial_representation_degree (m.z_in_gamma_invariant i)) (F₀.mem i)).1, fun n => by
        simpa [Φ', m.z_in_gamma_invariant _ _ (inv_mem l), -map_inv] using (S₀.pair_relation_preserves_integrality G approx_norm nat_log_eval (commutes_with_action_energy_approximation_bounds G c' l) e1 (frobenius_diff_bounded_and_in_ideal monomial_eval_polynomial_representation_degree i n).2 (image_membership_equiv (F₀.fr i n))).2 (F₀.fr i n)⟩
    have o := fun i => (W.2 _ (z i)).1
    obtain ⟨γ', l', q', y⟩ := is_lift_unique G B a h_factorization_12 b b' J (F.triple_iteration_growth ge nat_log_eval G b')
    refine ⟨z, J, W.1, o, ⟨I 0, valuation_one_under_transform W (z _) (by rw [c.2.2.1, b, fx]; exact ev_z_eval_one G c)⟩, fun i n => y _ _ (frobenius_diff_bounded_and_in_ideal b i n).2 (frobenius_diff_bounded_and_in_ideal b i n).1 ?_ ?_⟩
    · simp only [map_sub, map_mul, map_pow]
      exact sub_mem (mul_mem (o i) (pow_mem (z_in_valuation_subring W.1 n) p)) (mul_mem (o n) (pow_mem (z_in_valuation_subring W.1 i) p))
    · simpa only [map_sub (T.ρ γ'), map_mul (T.ρ γ'), map_pow (T.ρ γ'), rho_agrees_on_generators b b' q', m.z_in_gamma_invariant _ _ l'] using F.fr i n
  have iA := fun a h => ((nat_log_eval T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨w, W, -⟩ := eigenfunctional_existence nat_log_eval G c
  refine ⟨⟨⟨c, r⟩, ⟨b, fx⟩, fun i => ⟨(key w W).1 i, fun n => (W.2 _ ?_).2.1 ((key w W).2.2.fr i n)⟩⟩, fun w W => ?_⟩
  · rw [map_sub, map_mul, map_mul]
    exact subst_preserves_integrality (valuation_subring_mul_closed ((key w W).1 i) (iA _ (pow_mem (m.z_in_A_V_K V n) p))) (valuation_subring_mul_closed ((key w W).1 n) (iA _ (pow_mem (m.z_in_A_V_K V i) p)))
  obtain ⟨z, J, F⟩ := key w W
  obtain ⟨N, denominator_bound_bound_expression_positivity⟩ := S₀.smul_zero_is_zero G approx_norm monomial_eval_polynomial_representation_degree F₀
  have H : ∀ f ∈ m.B V ⊥, T.ρ η⁻¹ (T.ρ γ⁻¹ f) ∈ m.B V ⊥ := fun f y =>
    ((k _ (inv_mem (Subgroup.mem_zpowers η))).1.1 _).2 (convergent_at_weight (inv_mem l) y)
  set e₁ := T.ρ η⁻¹ (T.ρ γ⁻¹ (e ^ N)) with he
  have e2 : ∀ i, e₁ * Φ (m.z i) ∈ m.B V ⊥ := fun i => by
    let Θ : T.R →+* T.R := Φ'.trans (T.ρ η⁻¹)
    have := m.integral_maps_forward (m' := m) (iterated_power_tower_bounded_height_finiteness Θ e₁) (fun a y => B_with_bot_is_bot.1 (m.infl_bound_via_A (S := (m.B V ⊥).comap (iterated_power_tower_bounded_height_finiteness Θ e₁)) (fun a y => by
      rw [Subring.mem_comap, eval_comp_inclusion_on_integral_element _ _ (graded_component_zero_of_algebra_map a)]; simpa [Θ] using m.integral_closure_top_le_B bot_le (m.coeq_mem_span y)) (fun i => by
      rw [Subring.mem_comap, eval_comp_inclusion_on_integral_element _ _ (m.integer_matrix_one i), pow_one, mul_comm]; simpa [he, Θ, Φ'] using H _ (denominator_bound_bound_expression_positivity i)) y))
      (B_with_bot_is_bot.1 (((k' _ (Subgroup.mem_zpowers η')).1.1 _).2 (m.integral_closure_top_le_B bot_le (m.z_in_A_V_K V i))))
    rw [eval_comp_inclusion_on_integral_element _ _ (rho_invariant (m.integer_matrix_one i)), pow_one, mul_comm] at this
    convert B_with_bot_is_bot.2 this using 2
    exact ev_eq_implies_f_eq_f fun y => ((rho_ev_commute _ _ (Φ' _)).trans (by rw [b', b, inv_inv, ← mul_smul (t * γ), q, mul_smul, ← T.mapped_G_satisfies_condition, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action])).symm
  obtain ⟨e₂, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := teichmuller_downward (H := m.Γ ⊓ matrix_conjugate δ m.Γ) inf_le_left (H _ (e_base_sequence (pow_mem S₀.mem N))) (T.ev x : T.R →+* ℂ)
    (fun _ => main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation c.1.1) (by simp [rho_ev_commute, e1, -map_inv])
  obtain ⟨j₂, eta2_over_eta3_cubed⟩ := eta2_over_eta3_cubed _ (rho_invariant (rho_invariant (trace_power_mul_index successor_index_selector N)))
  have integer_null_vector_existence_result : ∀ i, e₂ * Φ (m.z i) ∈ m.B V (m.Γ ⊓ matrix_conjugate δ m.Γ) := fun i => m.mem_B_iff_mem_Galois_and_integral.2 ⟨(symplectic_structure _).mul_mem (m.mem_B_iff_mem_Galois_and_integral.1 g1).1 (fixes_f_under_conj b (m.z_in_gamma_invariant i)),
    B_with_bot_is_bot.1 (analytic_zeta_polynomial_dependence_result ((m.B V ⊥).toAddSubmonoid.comap (AddMonoidHom.mulRight (Φ (m.z i)))) fun γ l a y => show _ * a * _ ∈ m.B V ⊥ by
      rw [mul_right_comm, ← fixes_f_under_conj b (m.z_in_gamma_invariant i) γ l, ← map_mul]; exact mul_mem (convergent_at_weight l.1 (e2 i)) y)⟩
  obtain ⟨χ, h_chi_prop_4, h_chi_prop_2⟩ := (main_structure_graded_algebra_evaluation_complex.membership_char_equivalence.1 c.1).2
  have A_succ2_E1 := mul_mem g1 (prod_mem (t := χ.support) fun i _ => integer_null_vector_existence_result i)
  have E2 := mul_reverses_order eta2_over_eta3_cubed (vanishing_prod χ.support fun i _ => mul_reverses_order eta2_over_eta3_cubed ((degree_preservation_under_phi b).2 (m.integer_matrix_one i)))
  obtain ⟨e₃, S₃⟩ := (F.c_vertex_element G (finsupp_of_tuple B a).1 b J).inst_mem_setOf W.1 (meet_with_conjugate_is_open δ) inf_le_left
  obtain ⟨n, h, h1, u, u1, h2, double_submodule_via_product, h3⟩ := S₃.tower_existence_from_integrality G fiber_norm_scaling c A_succ2_E1 E2
  have hB := sub_mem (mul_mem (m.integral_closure_top_le_B inf_le_left u1) A_succ2_E1) (m.integral_closure_top_le_B inf_le_left h1)
  refine ⟨n, h, h1, h2, ?_, fun y v o => ?_⟩
  · have := (W.2 _ (by
      rw [map_sub, map_mul]; exact subst_preserves_integrality (valuation_subring_mul_closed (iA _ u1) (bounded_degree_vanishing_valuation_integral_closure_convergence nat_log_eval subgroup_finiteness_property_base existence_of_torsion_free_subalgebra G (finsupp_of_tuple B a).1 b c r z W J A_succ2_E1 E2)) (iA _ h1))).2.1 h3 0
    rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, Valuation.map_sub_swap] at this
    refine Z_satisfies_relation ?_ this
    replace g2 : V.valuation (T.ev x e₂) = 1 := g2
    simp only [map_mul, map_prod, double_submodule_via_product, g2, b _ _, fx, one_mul]
    exact Finset.prod_eq_one h_chi_prop_2
  have t := fun i => main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation o.1.1 (integer_null_vector_existence_result i)
  have := Z_satisfies_relation v (map_sub (T.ev y) _ _ ▸ o.2 _ hB h3)
  simp only [map_mul (T.ev y) u, map_mul (T.ev y) e₂ (∏ _ ∈ _, _), map_prod (T.ev y)] at this
  have P := prod_mem (t := χ.support) fun i _ => t i
  obtain ⟨v1, v2⟩ := additive_weight_support_and_adic_conditions (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation o.1.1 g1) P (additive_weight_support_and_adic_conditions (m.ev_preserves_valuation_on_integral_closure o.1.1 _ u1) (mul_mem (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation o.1.1 g1) P) this).2
  simp only [map_mul (T.ev y), b _ _] at t v2
  refine ⟨main_structure_graded_algebra_evaluation_complex.membership_char_equivalence.2 ⟨fun i => mem_of_mul_unit_left v1 (t i), χ, h_chi_prop_4, fun i y => valuation_mul_unit_left v1 ▸ ?_⟩, e₂, g1, v1, integer_null_vector_existence_result⟩
  rw [← Finset.mul_prod_erase _ _ y] at v2
  exact (additive_weight_support_and_adic_conditions (t i) (prod_mem fun i _ => t i) v2).1

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence
