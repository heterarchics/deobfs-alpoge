import Proofs.valuation_ring_derivations
import Proofs.spectral_valuation_conditions
import Proofs.scalar_mul_congruence

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data Matrix
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open matrix_degree_bounded (multiplier_structure Eqv toroidal_decomposition_data map_int_to_rat le_pow_base_bound)

variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem predicate_conjunction_power_series_valuation_galois (h : holds_for_all_large_primes_def P) (k : holds_for_all_large_primes_def Q) : holds_for_all_large_primes_def fun p V => P p V ∧ Q p V := by
  obtain ⟨⟨N, a, b⟩, N', c, d⟩ := h, k
  exact ⟨N * N', Nat.mul_pos a c, fun p hp n V v => ⟨b p hp (fun e => n (e.mul_right _)) V v, d p hp (fun e => n (e.mul_left _)) V v⟩⟩
theorem conditional_membership_implication {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (it : finite_witness_existence_derivations_valuations_frobenius) {x : T.X} (h : m.rational_point_def algebraic_closure_Q_in_C x) : holds_for_all_large_primes_def fun _ V => 1 ∉ m.closure_transfer_across_spans V ⊤ → m.triplet_structure V x := by
  obtain ⟨S, a, -, N, b, c⟩ := it T m 0 {x} (fun _ e => e ▸ h) fun f k d z => by
    obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval algebraic_closure_Q_in_C m.z).le ((m.full f).1 k)
    have e : ∀ P : MvPolynomial m.κ algebraic_closure_Q_in_C, (T.indicator_nnreal_module_map_teichmuller (MvPolynomial.aeval m.z P)).coeff 0 = algebraMap algebraic_closure_Q_in_C T.R (P.coeff 0) := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add P Q a b => simp [a, b]
      | mul_X P i _ => simp [graded_map_of_graded_component (m.integer_matrix_one i), ← MvPolynomial.constantCoeff_eq]
    have q := (Polynomial.coeff_monomial_same 0 _).symm.trans ((congrArg (·.coeff 0) (graded_map_of_graded_component d)).symm.trans (e P))
    have := z x rfl
    rw [q, AlgHom.commutes, map_eq_zero] at this
    rw [q, this, map_zero]
  exact ⟨N, b, fun p hp n V v o => by_contra fun k => o ((c p hp n V v).1 1 (fun s x => by simp) fun y e =>
    absurd ((c p hp n V v).2 y e) (a e ▸ k))⟩
theorem scale_predicate_by_natural {D : data_bundle_almost_complex_lattice_automorphic} {d e : ℕ} {α} (h : multiplier_structure D D d α) (e0 : 0 < e) : multiplier_structure D D (d * e) α := by
  obtain ⟨a, b, β, c, f, g, k⟩ := h
  have : ∀ q : ℚ, (d * q).den = 1 → ((d * e : ℕ) * q).den = 1 := fun q z => by
    rw [Nat.cast_mul, mul_right_comm, ← Rat.den_eq_one_iff _ |>.1 z, ← Int.cast_natCast e, ← Int.cast_mul, Rat.den_intCast]
  exact ⟨Nat.mul_pos a e0, b, β, c, f, g, fun i j => ⟨this _ (k i j).1, this _ (k i j).2⟩⟩

theorem unit_for {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : multiplier_structure D D 1 (map_int_to_rat γ.1) := by
  have k := fun γ h => ((L.field_property_instance D M).2 γ (((L.field_property_instance D M).1 γ).1 h).1).2.2
  have e : ∀ a b : gl_int D.n, a * b = 1 → map_int_to_rat a.1 * map_int_to_rat b.1 = 1 := fun a b e =>
    (map_mul (Int.castRingHom ℚ).mapMatrix a.1 b.1).symm.trans (by rw [← Units.val_mul, e, Units.val_one, map_one])
  exact ⟨one_pos, k γ h, map_int_to_rat γ⁻¹.1, k _ (inv_mem h), e _ _ (inv_mul_cancel γ), e _ _ (mul_inv_cancel γ), fun i j =>
    ⟨by simp, by simp [-coe_units_inv]⟩⟩

theorem composite_implication_holds : composite_implication_bilinear_form_shift_operator := by
  classical
  intro sp _ co it embed_to_r_vector mk_indexed_function nb cp de ta D 𝔱 ρ C M T o m on M0 block_matrix_type is
  obtain ⟨K₀, π, s, d₀, sp⟩ := sp T m
  obtain ⟨d, F, -, co⟩ := co T m K₀ π s d₀
  obtain ⟨x, x1, c0_prime_bound, de⟩ := de D 𝔱 ρ C M T o m on M0 block_matrix_type is
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 block_matrix_type is x x1
  have al : ∀ f, T.ev x f ∈ algebraic_closure_Q_in_C := fun f => mem_algebraicClosure_iff.2 (((m.all_elements_integral f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict algebraic_closure_Q_in_C fun a => m.infl_bound_via_A (S := algebraic_closure_Q_in_C.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ algebraic_closure_Q_in_C by rw [AlgHom.commutes]; exact c.2) c0_prime_bound a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, S1, extended_structure_polynomial_ring_hom_triangulation, it'⟩ := it T m (d + 2) {y | ∃ g, Commute (o.mat g) (map_int_to_rat ρ.ω) ∧ g • x = y} (by
    rintro _ ⟨g, -, rfl⟩ i
    rw [← inv_inv g, ← rho_ev_commute]
    exact al _) fun f _ k z => de _ f k fun g c => z _ ⟨g, c, rfl⟩
  have := (extended_structure_polynomial_ring_hom_triangulation.insert x).to_subtype
  choose g g1 g2 using fun y : ↥(insert x S) => show ∃ g, Commute (o.mat g) (map_int_to_rat ρ.ω) ∧ g • x = y.1 from
    y.2.elim (fun e => ⟨1, by simp, (one_smul _ _).trans e.symm⟩) fun e => S1 e
  choose e he using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have := Fintype.ofFinite ↥(insert x S)
  have e0 : 0 < e 1 * ∏ y, e (g y) := Nat.mul_pos (he 1).1 (Finset.prod_pos fun y _ => (he _).1)
  have e1 : ∀ y, multiplier_structure D D (e 1 * ∏ y, e (g y)) (o.mat (g y)) := fun y => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y), mul_left_comm]
    exact scale_predicate_by_natural (he _) (Nat.mul_pos (he 1).1 (Finset.prod_pos fun y _ => (he _).1))
  have e2 := scale_predicate_by_natural (he 1) (Finset.prod_pos (s := .univ) fun y _ => (he (g y)).1)
  generalize e 1 * ∏ y, e (g y) = e at e0 e1 e2
  have := d₀.1
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range fun q : ↥(insert x S) × m.κ => T.ev q.1 (m.z q.2)) (by
    rintro _ ⟨q, rfl⟩
    simp only [← g2]
    rw [← inv_inv (g _), ← rho_ev_commute]
    exact (mem_algebraicClosure_iff.1 (al _)).isIntegral)
  obtain ⟨K, K1, K2, base_case_prop⟩ : ∃ K, K₀ ≤ K ∧ FiniteDimensional ℚ K ∧ ∀ y ∈ insert x S, m.rational_point_def K y := ⟨K₀ ⊔ .adjoin ℚ
    (Set.range fun q : ↥(insert x S) × m.κ => T.ev q.1 (m.z q.2)), le_sup_left, IntermediateField.finiteDimensional_sup _ _,
    fun y a i => le_sup_right (a := K₀) (IntermediateField.subset_adjoin ℚ _ ⟨(⟨y, a⟩, i), rfl⟩)⟩
  obtain ⟨N, triangular_action_conditions, H⟩ := predicate_conjunction_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (sp K K1 K2).2 (cp D 𝔱 ρ C M T o m on M0 block_matrix_type is)) (predicate_conjunction_power_series_valuation_galois it' (conditional_membership_implication m it c0_prime_bound)))
    (nb D 𝔱 ρ M M0 block_matrix_type on.2.1)
  refine ⟨K, e ^ 2, x, K2, pow_pos e0 2, x1, base_case_prop x (.inl rfl), N * e, Nat.mul_pos triangular_action_conditions e0, fun p hp n V h => ?_⟩
  obtain ⟨⟨⟨h_mu_property, cp⟩, ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩, pt⟩, nb⟩ := H p hp (fun e => n (e.mul_right _)) V h
  replace pt := pt ((Ideal.ne_top_iff_one _).1 h_mu_property.p_prime_in_ring.ne_top)
  have G : hypothesis_structure_nonzero_weights m V p := ⟨hp, K, π, s, (sp K K1 K2).1, h_mu_property⟩
  have h_quad_bound := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.tag_of g)
    fun γ a => (o.inj.2 _).2 ⟨1, unit_for a⟩
  refine ⟨G, cp, pt, h_quad_bound, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, multiplier_structure D D e (o.mat g) → Commute (o.mat g) (map_int_to_rat ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ ((hp.coprime_iff_not_dvd.2 fun e => n (e.mul_left _)).symm) a (by
        rw [← map_mul, mul_inv_cancel, map_one]) b (tor j)
  have m1 := fun j => mem j 1 e2 (by simp)
  simp only [one_mul, inv_one, mul_one] at m1
  choose t l l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound le_H_plus_one_times_pi using fun j => ta (δ j) (tor j).2.1
  have lv : ∀ j i, V.valuation (l j (ρ.J i)) = if i = j.cast o.can.2 then V.valuation p else 1 := fun j i => by
    have := (tor j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
      rw [ρ.wt]; simp [eq_comm]) (l1 j _)
    split_ifs at this ⊢ <;> simpa using this
  have T1 := fun j => mk_indexed_function T m m V p κ κ r r G G R R o.can.1 cp _ (h_quad_bound _) _ (m1 j) (t j) x (by
      obtain ⟨i, z⟩ := exists_unit_valuation_basis_element pt
      have q := ev_smul_eq_mul_derivations_and_valuations (t j) (δ j • x) i
      rw [m_divisible_by_three, ← inv_inv (δ j), ← rho_ev_commute] at q
      rw [eq_div_of_mul_eq (right_ne_zero_of_mul (q ▸ (unit_mul_mem_iff.1 z).1)) q.symm]
      exact div_mem (al _) (al _))
    (by simpa [lv] using congrArg V.valuation (choice_q_H_pi_bound j)) ⟨pt, (m_divisible_by_three j).symm ▸ pt⟩
  choose Φ φ pf using fun j => (T1 j).1
  have fa : compatible_family_truncated_gauge_approximation p r x t δ Φ φ := ⟨pf, ⟨pt, fun j => ⟨m_divisible_by_three j, fun i => le_H_plus_one_times_pi i _ (tor j).2.1⟩⟩, v, fun j i => l j (ρ.J (i.cast o.can.2)), v1,
    fun j i => ⟨choice_cp_log_q_bound j _ (pf j).pb i, (lv j _).trans (if_congr (Fin.cast_inj _) rfl rfl)⟩⟩
  obtain ⟨F', -, solve_linear_system, zmod_two⟩ := co K V p K1 (sp K K1 K2).1 h_mu_property κ r R
  refine ⟨t, Φ, φ, fa, embed_to_r_vector T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S solve_linear_system (zmod_two 1) i_two_ge_one fun y a =>
    ⟨inv_gamma_mul_eq_one y a, fun i => hK _ (base_case_prop y (.inr a) i) ((inv_gamma_mul_eq_one y a).1 i), fun j => ?_⟩⟩
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 ⟨y, .inr a⟩) (g1 _))
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  have q := g2 ⟨y, .inr a⟩
  generalize g ⟨y, .inr a⟩ = g at q
  obtain rfl : g • x = y := q
  simp [mul_smul, ← T.mapped_G_satisfies_condition, (T.mapped_G_satisfies_condition _ _ _).trans (m_divisible_by_three j)]

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
