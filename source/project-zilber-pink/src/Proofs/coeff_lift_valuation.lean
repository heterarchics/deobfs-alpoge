import Proofs.valuation_ring_derivations

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

theorem valuation_comap_le {Ω σ : Type} [Field Ω] [CharZero Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N : ℕ} {π : Ω} (d : filtered_ring_structure_witt_verschiebung_filtration K L N)
    (h : valuation_subring K w π) {Θ : Ω →+* MvPowerSeries σ Ω} (c0 : ∀ y, constantCoeff (Θ y) = y) (cs : Θ π = C π)
    (k : ∀ μ, ∀ a ∈ K, a ∈ w → coeff μ (Θ a) ∈ w) (e : ∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y - a) ≤ w.valuation π)
    (μ : σ →₀ ℕ) : ∀ y ∈ L, y ∈ w → coeff μ (Θ y) ∈ w := by
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    obtain rfl | mu_is_nonzero := eq_or_ne μ 0
    · exact fun y _ b => by rwa [coeff_zero_eq_constantCoeff_apply, c0]
    obtain ⟨n, hn⟩ := bounded_on Ω K L w π N d h (.mk' (fun y => coeff μ (Θ y)) fun x y => by simp only [map_add])
      (fun a x b y z u => product_coefficient_leibniz_mod_subring c0 w.toSubring mu_is_nonzero (fun ν l => ih ν l a x z) fun ν l => ih ν l b y u) (k μ)
    induction n with
    | zero => simpa using hn
    | succ n ih' =>
      refine ih' fun y a b => ?_
      obtain ⟨c, c1, c2⟩ := e y a b
      have := add_mem (mul_mem (pow_mem (image_membership_equiv h.2.2.1) n) (k μ c c1 (sub_sub_cancel y c ▸ sub_mem b (image_membership_equiv (c2.trans_lt h.2.2.1)))))
        (hn _ (div_mem (sub_mem a (d.1 c1)) (d.1 h.1)) (dvd_map c2))
      rwa [pow_succ, mul_assoc, ← mul_add, AddMonoidHom.mk'_apply, ← coeff_C_mul, ← cs, ← map_mul, mul_div_cancel₀ _ h.2.1,
        ← map_add, ← map_add, add_sub_cancel] at this

variable {T : structure_equiv_lift} {m m' : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R}
theorem integral_element_of_range (h : ∀ i, IsIntegral (m'.A V ⊤) (Φ (m.z i))) {f : T.R} (a : f ∈ m.A V ⊤) : IsIntegral (m'.A V ⊤) (Φ f) :=
  m.infl_bound_via_A (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (Φ : T.R →+* T.R)) (fun c k => show IsIntegral _ (Φ _) by
    rw [Φ.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.coeq_mem_span k⟩ : m'.A V ⊤))) h a

theorem at_4 (approx_norm : cross_sum_definition) (le : subring_containment_property) : ring_closure_property := by
  intro T m m' V p s g Φ ⟨⟨_, G, G', _⟩, ⟨b, _⟩, _⟩ int f hf H x I τ ⟨h, ⟨c, hc, u⟩, t⟩ h' μ
  obtain ⟨Θ, θ⟩ := coefficient_true_branch T m V p G c hc I (kernel_nonzero u).2
  obtain ⟨N, g₀, e, -⟩ := θ.reg f μ
  obtain ⟨j, hj⟩ := ((approx_norm T m' V p G').2.1 (Φ.symm g₀)).1
  obtain ⟨M, hM⟩ := ((approx_norm T m' V p G').2.1 _).2.2 (integral_element_of_range int (monomial_element_in_adic_topology G c I))
  have := m'.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev (s • g • x) : T.R →+* ℂ) V (m'.ev_preserves_valuation_on_integral_closure h'.1) (((approx_norm T m' V p G').2.1
    (Φ.symm (h_lift_zmod m c I ^ (M * j) * g₀))).2.1 fun w' u' => by
      by_cases q : w'.valuation (T.ι (Φ.symm (m.z (I 0)))) < 1
      · have := mul_mem (pow_mem (dvd_map ((map_pow _ _ M).trans_le (hM w' u' (by
          rw [h_lift_zmod, mul_left_comm, map_mul, map_mul]
          exact small q (u'.int (integral_element_of_range int (mul_mem (m.aeval_monomial_in_V V c) (ideal_j_in_adic_topology G I)))))))) j) (u'.int hj)
        simp only [map_mul, map_pow, map_natCast, div_pow, ← mul_assoc, pow_mul] at this ⊢
        rwa [div_mul_cancel₀ _ (pow_ne_zero j (Nat.cast_ne_zero.2 G.1.ne_zero))] at this
      obtain ⟨v, twist_map, theta_log_map⟩ := H (make_tuple Φ.symm w') ((pullback_symm_pullback_id (Φ := Φ.symm) (w := w')).symm ▸ u')
        ⟨_, (r_le_f_r (mem_pullback_iff.2 (u'.int (int _)))).eq_of_not_lt (mt iota_dual_valuation_equiv.1 q)⟩
      rw [← mem_pullback_iff, map_mul, ← e]
      generalize make_tuple Φ.symm w' = w at v twist_map theta_log_map
      have hw := fun n => (v ⟨_, pow_mem (monomial_element_in_adic_topology G c I) n⟩).1
      obtain ⟨K, π, ⟨⟨d, q⟩, theta_log_map⟩, vanishing_set_function_family⟩ := le.1 T V p _ G.1 (e2_product_positive G) (opaque_property_conjunction (le.2 T m V p G _ (comap_conj_in_Op (m' := m') g) (twist_unit m' Φ) (by
        rintro _ ⟨i, rfl⟩ γ q; exact fixes_f_under_conj b q (m'.z_in_gamma_invariant i)) (Set.finite_range _)) theta_log_map) 1 _ _ fun _ => hf
      refine mul_mem (hw _) (mul_mem (hw _) (valuation_comap_le d (q w v).1 θ.c0 (θ.cs π) (fun ν y one_le_y_x y2 => ?_) theta_log_map μ _ (vanishing_set_function_family 0) twist_map))
      have derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities : ∀ ν (a : m.A V ⊤), coeff ν (Θ (T.ι a.1)) ∈ w := fun ν a => by
        obtain ⟨N, g, e, q⟩ := θ.reg a ν
        exact approx_le_of_scaled (a := T.ι (h_lift_zmod m c I ^ N)) (by
          rw [map_pow, map_pow, v.lift_mul_invariance (a := ⟨_, monomial_element_in_adic_topology G c I⟩) fun n => (valuation_lt_one_of_ev h.1 n).ne u, one_pow]) (e ▸ (v ⟨g, q a.2⟩).1)
      obtain ⟨a, a', bound_iterated, k_leq_R_bound⟩ := (q w v).2 y one_le_y_x y2
      induction ν using WellFoundedLT.induction with
      | ind ν ih =>
        obtain rfl | weight_bound_mul := eq_or_ne ν 0
        · rwa [coeff_zero_eq_constantCoeff_apply, θ.c0]
        have := product_coefficient_leibniz_mod_subring θ.c0 w.toSubring weight_bound_mul ih fun ν _ => derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities ν a'
        rw [k_leq_R_bound] at this
        exact approx_le_of_scaled (v.lift_mul_invariance bound_iterated) (sub_sub_cancel _ (T.ι a'.1 * _) ▸ sub_mem (sub_mem (derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities ν a) (mul_mem y2 (derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities ν a'))) this))
  rw [RingHom.coe_coe, ← b, Φ.apply_symm_apply, map_mul, ← ev_coeff_compat G hc (kernel_nonzero u).1 θ t _ _ _ _ e, ← mul_assoc] at this
  exact approx_le_of_scaled (by simp [u]) this

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open Polynomial almost_complex_lattice_automorphic.arithmetic_galois_representation_data
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {a : m.A V ⊤} {j l : ℕ} {y y' : κ}
theorem exists_coefficient_lift_to_poly (r : m.A V ⊤ →+* κ) : ∃ γ : m.A V ⊤ →+* κ[X], ∀ a n, (γ a).coeff n = r ⟨_, m.integral_element_coeffs_in_integral_closure a.2 n⟩ := by
  have i := map_injective (m.A V ⊤).subtype Subtype.val_injective
  choose P e using fun a : m.A V ⊤ => (lifts_iff_coeff_lifts (f := (m.A V ⊤).subtype) (T.indicator_nnreal_module_map_teichmuller a.1)).2 fun n => ⟨⟨_, m.integral_element_coeffs_in_integral_closure a.2 n⟩, rfl⟩
  replace e : ∀ a, (P a).map (m.A V ⊤).subtype = T.indicator_nnreal_module_map_teichmuller a.1 := e
  exact ⟨(mapRingHom r).comp ⟨⟨⟨P, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩,
    fun a n => (coeff_map _ n).trans (congrArg r (Subtype.ext ((coeff_map _ n).symm.trans (congrArg (·.coeff n) (e a)))))⟩
def coeff_lift_derivations_and_valuations (r : m.A V ⊤ →+* κ) : m.A V ⊤ →+* κ[X] := (exists_coefficient_lift_to_poly r).choose
theorem coeff_lift_coeff_spec (a : m.A V ⊤) (n : ℕ) : (coeff_lift_derivations_and_valuations r a).coeff n = r ⟨_, m.integral_element_coeffs_in_integral_closure a.2 n⟩ := (exists_coefficient_lift_to_poly r).choose_spec a n
theorem coeff_lift_monomial (h : T.cyclic_vector_property_cartan_subalgebra_spectral j a.1) : coeff_lift_derivations_and_valuations r a = monomial j (r a) := Polynomial.ext fun n => by
  rw [coeff_lift_coeff_spec, coeff_monomial, ← map_zero r, ← apply_ite r]
  exact congrArg r (Subtype.ext (by rw [apply_ite Subtype.val]; exact (congrArg (·.coeff n) (graded_map_of_graded_component h)).trans coeff_monomial))
theorem ring_hom_ext_from_generators_derivations_and_valuations {S : Type} [Ring S] {f g : m.A V ⊤ →+* S} (c : ∀ a, a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ → f a = g a) (z : ∀ i, f (one_point_measure_def m V i) = g (one_point_measure_def m V i))
    (a : m.A V ⊤) : f a = g a := by
  obtain ⟨b, h, e⟩ := m.infl_bound_via_A (S := (f.eqLocus g).map (m.A V ⊤).subtype) (fun b k => ⟨⟨_, m.coeq_mem_span k⟩, c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨_, z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem degree_zero_membership (h : a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤) : T.cyclic_vector_property_cartan_subalgebra_spectral 0 a.1 := h.elim fun c e => e.2 ▸ graded_component_zero_of_algebra_map c
theorem coeff_lift_eval_one (a : m.A V ⊤) : (coeff_lift_derivations_and_valuations r a).eval 1 = r a := ring_hom_ext_from_generators_derivations_and_valuations (f := (evalRingHom 1).comp (coeff_lift_derivations_and_valuations r))
  (fun a h => by simp [coeff_lift_monomial (degree_zero_membership h)]) (fun i => by simp [coeff_lift_monomial (a := one_point_measure_def m V i) (m.integer_matrix_one i)]) a
variable (R : divisibility_structure r)
include R
theorem coeff_lift_injective_on_kernel {a b : m.A V ⊤} (h : r a = r b) : coeff_lift_derivations_and_valuations r a = coeff_lift_derivations_and_valuations r b := by
  have : m.closure_transfer_across_spans V ⊤ ≤ RingHom.ker (coeff_lift_derivations_and_valuations r) := Ideal.span_le.2 fun a ⟨c, l, e⟩ => show coeff_lift_derivations_and_valuations r a = 0 by
    rw [coeff_lift_monomial (e ▸ graded_component_zero_of_algebra_map c), (R.1 a).2 (main_structure_graded_algebra_evaluation_complex.valuation_lt_one_membership_valuation_integral_closure_galois l a e), map_zero]
  exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (this ((R.1 _).1 (by rw [map_sub, h, sub_self]))))
theorem divisibility_coeff_lift_iff : hat_map_def r j y ↔ ∀ a a', y * r a' = r a → coeff_lift_derivations_and_valuations r a = monomial j y * coeff_lift_derivations_and_valuations r a' := by
  refine ⟨fun ⟨d, b, b', h1, h2, h3, h4⟩ a a' e => mul_left_cancel₀ (a := monomial d (r b')) (by simpa) ?_, fun h => ?_⟩
  · rw [← mul_assoc, monomial_mul_monomial, mul_comm _ y, h4, ← coeff_lift_monomial h1, ← coeff_lift_monomial h2, ← map_mul, ← map_mul]
    exact coeff_lift_injective_on_kernel R (by rw [map_mul, map_mul, ← e, ← h4]; ring)
  · obtain ⟨a, a', z, e⟩ := uniform_ratio_holds R y
    obtain ⟨d, k⟩ := not_forall.1 (mt Polynomial.ext (show coeff_lift_derivations_and_valuations r a' ≠ 0 from fun q => z (by rw [← coeff_lift_eval_one, q, eval_zero])))
    exact ⟨d, ⟨_, m.integral_element_coeffs_in_integral_closure a.2 (d + j)⟩, ⟨_, m.integral_element_coeffs_in_integral_closure a'.2 d⟩, graded_map_coeff_is_graded _ _, graded_map_coeff_is_graded _ _, coeff_lift_coeff_spec (r := r) a' d ▸ k, by
      rw [← coeff_lift_coeff_spec, ← coeff_lift_coeff_spec, h a a' e, coeff_monomial_mul]⟩
theorem divisibility_coeff_lift_converse {a a'} (z : r a' ≠ 0) (e : y * r a' = r a) (h : coeff_lift_derivations_and_valuations r a = monomial j y * coeff_lift_derivations_and_valuations r a') : hat_map_def r j y :=
  (divisibility_coeff_lift_iff R).2 fun b b' e' => mul_left_cancel₀ (show coeff_lift_derivations_and_valuations r a' ≠ 0 from fun q => z (by rw [← coeff_lift_eval_one, q, eval_zero])) (by
    rw [← mul_assoc, mul_comm (coeff_lift_derivations_and_valuations r a') (monomial j y), ← h, ← map_mul, ← map_mul]
    exact coeff_lift_injective_on_kernel R (by rw [map_mul, map_mul, ← e, ← e']; ring))
theorem zeta_nonzero_iff_z_ne_zero (G : hypothesis_structure_nonzero_weights m V p) : ∃ i, r (one_point_measure_def m V i) ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h⟩ := g.Z_F_family
  exact (exists_unit_valuation_basis_element h).imp fun i e z => (valuation_lt_one_of_ev h.1 ((R.1 _).1 z)).ne e
theorem polynomial_vanishing_implies_trivial (G : hypothesis_structure_nonzero_weights m V p) {N : ℕ} (c : ℕ → m.A V ⊤) (h : ∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral (N - i) (c i).1) (z : ∃ i ≤ N, r (c i) ≠ 0)
    (e : ∑ i ∈ Finset.range (N + 1), r (c i) * y ^ i = 0) : hat_map_def r 1 y := by
  classical
  obtain ⟨i, hi⟩ := zeta_nonzero_iff_z_ne_zero R G
  have : Infinite κ := .of_injective (fun n : ℕ => r (one_point_measure_def m V i ^ n)) fun a b e => by
    have := congrArg natDegree (coeff_lift_injective_on_kernel R e)
    simpa [coeff_lift_monomial (a := one_point_measure_def m V i) (m.integer_matrix_one i), hi] using this
  obtain ⟨a, a', z', q⟩ := uniform_ratio_holds R y
  have Q_nonneg_diagonal : (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))) ≠ 0 := z.elim fun i k n => k.2 (by
    simpa [coeff_monomial, k.1] using congrArg (·.coeff i) n)
  have k := coeff_lift_injective_on_kernel R (a := ∑ i ∈ Finset.range (N + 1), c i * a ^ i * a' ^ (N - i)) (b := 0) (by
    rw [map_zero, ← zero_mul (r a' ^ N), ← e, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i k => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← q, mul_pow, mul_assoc, mul_assoc, mul_assoc, pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k)])
  have v0 : X * coeff_lift_derivations_and_valuations r a' ≠ 0 := mul_ne_zero X_ne_zero fun q => z' (by rw [← coeff_lift_eval_one, q, eval_zero])
  obtain ⟨ρ, -, t⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 (Polynomial.funext (q := 0) (p := X * coeff_lift_derivations_and_valuations r a' *
    ∏ ρ ∈ (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))).roots.toFinset, (coeff_lift_derivations_and_valuations r a - C ρ * (X * coeff_lift_derivations_and_valuations r a'))) fun t => by
      rw [eval_mul, eval_zero, mul_eq_zero, or_iff_not_imp_left, eval_prod]
      refine fun n => Finset.prod_eq_zero (i := (coeff_lift_derivations_and_valuations r a).eval t / (X * coeff_lift_derivations_and_valuations r a').eval t) (Multiset.mem_toFinset.2
        ((mem_roots Q_nonneg_diagonal).2 (mul_right_cancel₀ (pow_ne_zero N n) (.trans ?_ ((congrArg (eval t) k).trans (by simp))))))
        (by rw [eval_sub, eval_C_mul, div_mul_cancel₀ _ n, sub_self])
      rw [map_sum, eval_finsetSum, eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i k => ?_
      rw [← pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k), eval_monomial, mul_assoc, ← mul_assoc (_ ^ i), ← mul_pow,
        div_mul_cancel₀ _ n]
      simp [coeff_lift_monomial (h i)]
      ring)).resolve_left v0)
  rw [sub_eq_zero] at t
  obtain rfl : y = ρ := mul_right_cancel₀ z' (q.trans (by simpa [coeff_lift_eval_one] using congrArg (eval 1) t))
  exact divisibility_coeff_lift_converse R z' q (by rw [t, ← mul_assoc, C_mul_X_eq_monomial])

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
