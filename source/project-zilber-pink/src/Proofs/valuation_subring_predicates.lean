import Mathlib
import Proofs.valuation_ring_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data good_submodule_condition growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli has_good_index matrix_inverse_data multiplicative_submultiplicative shift_le_out submodule_extension_structure ramification_controlled_set chain_and_tails_property mellin_transform_zeta nonvanishing_existence valuation_uniqueness_implies_alpha_existence span_condition_with_coprimality_and_red)

theorem valuation_of_coprime_is_one_valuation_frobenius_approximation (V : ValuationSubring ℂ) {p d : ℕ} (hp : p.Prime)
    (hV : V.valuation (p : ℂ) < 1) (hd : ¬ p ∣ d) : V.valuation (d : ℂ) = 1 := by
  have hle : ∀ z : ℤ, V.valuation (z : ℂ) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hd
  have hg := Nat.gcd_eq_gcd_ab p d
  rw [Nat.Coprime.gcd_eq_one hcop] at hg
  have h1 : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p d : ℂ) + (d : ℂ) * (Nat.gcdB p d : ℂ) := by
    exact_mod_cast hg
  have h_moller_cond : V.valuation (d : ℂ) ≤ 1 := by simpa using hle d
  by_contra kernel_nonzero
  have hlt : V.valuation (d : ℂ) < 1 := lt_of_le_of_ne h_moller_cond kernel_nonzero
  have h2 : V.valuation (1 : ℂ) < 1 := by
    rw [h1]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hV
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at h2

theorem integral_element_in_every_valuation_subring_valuation_frobenius_approximation (V : ValuationSubring ℂ) (x : ℂ) (hx : IsIntegral ℤ x) : x ∈ V := by
  have boolean_component_weight : V.valuation.Integers V :=
    ⟨Subtype.val_injective, fun y => (V.valuation_le_one_iff _).2 y.2,
      fun r h => ⟨⟨r, (V.valuation_le_one_iff _).1 h⟩, rfl⟩⟩
  have h := boolean_component_weight.mem_of_integral (IsIntegral.tower_top (A := V) hx)
  exact (V.valuation_le_one_iff _).1 ((Valuation.mem_integer_iff _ _).1 h)

theorem algebraic_integer_belongsto_large_valuations (a : ℂ) (ha : a ∈ algebraic_closure_Q_in_C) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ →
    ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 → a ∈ V := by
  have hq : IsAlgebraic ℚ a := mem_algebraicClosure_iff.1 ha
  have hz : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hq
  obtain ⟨y, hy0, hyi⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp hpn V hV => ?_⟩
  have hmem : (y : ℂ) * a ∈ V := by
    have := integral_element_in_every_valuation_subring_valuation_frobenius_approximation V _ hyi
    rwa [zsmul_eq_mul] at this
  have hyv : V.valuation (y : ℂ) = 1 := by
    have h := valuation_of_coprime_is_one_valuation_frobenius_approximation V hp hV hpn
    rcases Int.natAbs_eq y with hy | hy
    · rw [hy, Int.cast_natCast]; exact h
    · rw [hy, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h
  have complex_sign_to_zmod2 : V.valuation a = V.valuation ((y : ℂ) * a) := by rw [map_mul, hyv, one_mul]
  exact (V.valuation_le_one_iff a).1 (complex_sign_to_zmod2 ▸ (V.valuation_le_one_iff _).2 hmem)

theorem conj_of_closed_under_and {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : holds_for_all_large_primes_def P) (hQ : holds_for_all_large_primes_def Q) :
    holds_for_all_large_primes_def fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hpd V hV =>
    ⟨h p hp (fun hd => hpd (Dvd.dvd.mul_right hd _)) V hV,
      h' p hp (fun hd => hpd (Dvd.dvd.mul_left hd _)) V hV⟩⟩

theorem closed_under_finite_intersection {ι : Type} [Fintype ι] {P : ι → ℕ → ValuationSubring ℂ → Prop}
    (h : ∀ i, holds_for_all_large_primes_def (P i)) : holds_for_all_large_primes_def fun p V => ∀ i, P i p V := by
  choose N hN hP using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun p hp hpd V hV i =>
    hP i p hp (fun hd => hpd (hd.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) V hV⟩

theorem predicate_monotone_in_field {K K' : filtration_structure_filtration_weight_decomposition} (hle : K ≤ K') (V : ValuationSubring ℂ) (p : ℕ)
    (h : weight_data_structure_analytic_structural_axioms K' V p) : weight_data_structure_analytic_structural_axioms K V p := fun a ha boolean_component_weight => h a (hle ha) boolean_component_weight

theorem finite_intersection_of_predicate {ι : Type} [Fintype ι] {P : ι → ∀ p, transcendental_witness p → Prop} (h : ∀ i, group_action_analytic_solution (P i)) :
    group_action_analytic_solution fun p v => ∀ i, P i p v := by
  choose K hK hP using h
  have hfin : ∀ i, FiniteDimensional ℚ (K i) := hK
  obtain ⟨N, hN, hh⟩ := closed_under_finite_intersection (P := fun i p V => ∀ h, weight_data_structure_analytic_structural_axioms (K i) V p → P i p ⟨V, h⟩) hP
  exact ⟨⨆ i, K i, IntermediateField.finiteDimensional_iSup_of_finite, N, hN,
    fun p hp hpd V hV hl h_splits_2 i => hh p hp hpd V hV i hl (predicate_monotone_in_field (le_iSup K i) V p h_splits_2)⟩

theorem binary_intersection_of_predicate {P Q : ∀ p, transcendental_witness p → Prop} (hP : group_action_analytic_solution P) (hQ : group_action_analytic_solution Q) :
    group_action_analytic_solution fun p v => P p v ∧ Q p v := by
  have := finite_intersection_of_predicate (ι := Bool) (P := fun b => if b then P else Q) (by
    intro b; cases b <;> simpa)
  obtain ⟨K, hK, h⟩ := this
  obtain ⟨N, hN, hh⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs =>
    ⟨by simpa using hh p hp hpd V hV hl hs true, by simpa using hh p hp hpd V hV hl hs false⟩⟩

theorem strong_implies_weak_predicate {P : ∀ p, transcendental_witness p → Prop} (h : contraction_like_map P) : group_action_analytic_solution P := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨⊥, inferInstance, N, hN, fun p hp hpd V hV hl _ => h p hp hpd V hV hl⟩

theorem predicate_lift_to_underlying_set {Q : ℕ → ValuationSubring ℂ → Prop} (h : holds_for_all_large_primes_def Q) : contraction_like_map fun p v => Q p v.V := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV _ => h p hp hpd V hV⟩

theorem valuation_bound_from_linear_combination {n : ℕ} (V : ValuationSubring ℂ) (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ)
    (hc : ∀ i, c i ∈ V) (a : Fin n → ℂ) (hg : ∀ i, V.valuation (∑ e, a e * g i e) < 1) (b : Fin n)
    (hsum : ∑ i, c i • g i = Pi.single b 1) : V.valuation (a b) < 1 := by
  have fiber_product_construction : a b = ∑ i, c i * ∑ e, a e * g i e := by
    calc a b = ∑ e, a e * (∑ i, c i • g i) e := by rw [hsum]; simp [Pi.single_apply]
      _ = ∑ i, c i * ∑ e, a e * g i e := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [fiber_product_construction]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hc i))) (hg i)

theorem dual_basis_existence_valuation_frobenius_approximation {n : ℕ} (W : Set (Fin n → ℂ)) (halg : ∀ ξ ∈ W, ∀ b, ξ b ∈ algebraic_closure_Q_in_C)
    (exists_integer_valued_element_sharing_kernel : Submodule.span ℂ W = ⊤) (b : Fin n) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ),
    (∀ i, c i ∈ algebraic_closure_Q_in_C) ∧ (∀ i, g i ∈ W) ∧ ∑ i, c i • g i = Pi.single b 1 := by
  let ι : algebraic_closure_Q_in_C →+* ℂ := algebraMap algebraic_closure_Q_in_C ℂ
  let up : (Fin n → algebraic_closure_Q_in_C) → (Fin n → ℂ) := fun η e => ι (η e)
  let W' : Set (Fin n → algebraic_closure_Q_in_C) := {η | up η ∈ W}
  have hmem : (Pi.single b 1 : Fin n → algebraic_closure_Q_in_C) ∈ Submodule.span algebraic_closure_Q_in_C W' := by
    by_contra hx
    obtain ⟨f, hf, is_unit_preserved_under_ring_map⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    let F : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => ∑ e, v e * ι (f (Pi.single e 1))
        map_add' := by intro v w; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro r v; simp [Finset.mul_sum, mul_assoc] }
    have hF : ∀ η : Fin n → algebraic_closure_Q_in_C, F (up η) = ι (f η) := by
      intro η
      have hf' : f η = ∑ e, η e * f (Pi.single e 1) := by
        rw [LinearMap.pi_apply_eq_sum_univ f η]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [smul_eq_mul]
        congr 2
        ext j; simp [Pi.single_apply, eq_comm]
      show ∑ e, ι (η e) * ι (f (Pi.single e 1)) = ι (f η)
      rw [hf', map_sum]
      simp [map_mul]
    have hW : ∀ ξ ∈ W, F ξ = 0 := by
      intro ξ hξ
      let η : Fin n → algebraic_closure_Q_in_C := fun e => ⟨ξ e, halg ξ hξ e⟩
      have hη : up η = ξ := rfl
      have h_eta_in_w : η ∈ W' := by simpa [W', hη] using hξ
      have : f η = 0 := by
        have : f η ∈ (Submodule.span algebraic_closure_Q_in_C W').map f := Submodule.mem_map_of_mem (Submodule.subset_span h_eta_in_w)
        rw [is_unit_preserved_under_ring_map] at this; simpa using this
      rw [← hη, hF, this, map_zero]
    have existence_of_differentiable_determinant_function : Submodule.span ℂ W ≤ LinearMap.ker F := Submodule.span_le.2 fun ξ hξ => hW ξ hξ
    rw [exists_integer_valued_element_sharing_kernel] at existence_of_differentiable_determinant_function
    have h0 : F (up (Pi.single b 1)) = 0 := existence_of_differentiable_determinant_function Submodule.mem_top
    rw [hF] at h0
    exact hf (by simpa [ι] using h0)
  obtain ⟨l, c, g, hs⟩ := Submodule.mem_span_set'.1 hmem
  refine ⟨l, fun i => ι (c i), fun i => up (g i), fun i => (c i).2, fun i => (g i).2, ?_⟩
  ext e
  have := congrArg (fun v : Fin n → algebraic_closure_Q_in_C => ι (v e)) hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, up, this]
  by_cases h : e = b <;> simp [Pi.single_apply, h]

theorem evaluation_scalar_homogeneity {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (s : ℂˣ) (x : T.X) (c : m.κ →₀ ℕ) :
    T.ev (s • x) (m.monomial_two_var c) = s.1 ^ c.degree * T.ev x (m.monomial_two_var c) := by
  have hz : ∀ i, T.ev (s • x) (m.z i) = s.1 * T.ev x (m.z i) := fun i => by
    simpa using m.integer_matrix_one i s x
  simp only [main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod, map_prod, map_pow, hz, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem unit_valuation_one_from_integrality {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (x : T.X) (s : ℂˣ)
    (h1 : m.triplet_structure V x) (h2 : m.triplet_structure V (s • x)) : V.valuation s.1 = 1 := by
  have key : ∀ (y : T.X) (t : ℂˣ), m.triplet_structure V y → m.triplet_structure V (t • y) → V.valuation t.1 ≤ 1 := by
    intro y t hy h_bound_97
    obtain ⟨c, hc, h_s_c_ne_zero⟩ := hy.2
    have hint : T.ev (t • y) (m.monomial_two_var c) ∈ V := by
      simp only [main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod, map_prod, map_pow]
      exact prod_mem fun i _ => pow_mem (h_bound_97.1 i) _
    have total_coeff_degree : 0 < c.degree := by rw [m.degree_eq_e.2 c hc]; exact m.degree_eq_e.1
    rw [evaluation_scalar_homogeneity] at hint
    have h := (V.valuation_le_one_iff _).2 hint
    rw [map_mul, map_pow, h_s_c_ne_zero, mul_one] at h
    by_contra hlt
    exact absurd h (not_le.2 (one_lt_pow' (not_le.1 hlt) total_coeff_degree.ne'))
  refine le_antisymm (key x s h1 h2) ?_
  have h3 : V.valuation (s⁻¹).1 ≤ 1 := key (s • x) s⁻¹ h2 (by rwa [inv_smul_smul])
  calc (1 : _) = V.valuation (s.1 * (s⁻¹).1) := by simp
    _ = V.valuation s.1 * V.valuation (s⁻¹).1 := map_mul _ _ _
    _ ≤ V.valuation s.1 * 1 := by gcongr
    _ = V.valuation s.1 := mul_one _

theorem integrality_invariant_under_unit_scaling {T : structure_equiv_lift} (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (f : T.R) (h : divisibility_at_point V Δ x f) : divisibility_at_point V Δ (s • x) f := by
  intro η hη t ht
  have := h η hη (t * s) (by rw [Units.val_mul, map_mul, ht, hs, one_mul])
  rwa [T.mapped_G_satisfies_condition, smul_smul]

theorem integrality_invariant_under_unit_scaling_m {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (h : is_clearable_by_scaling m V Δ x) : is_clearable_by_scaling m V Δ (s • x) := by
  intro a ha
  apply h a
  have := integrality_invariant_under_unit_scaling V Δ (s • x) s⁻¹ (by simp [hs]) a.1 ha
  rwa [inv_smul_smul] at this

theorem degree_additive_under_product {T : structure_equiv_lift} {a b : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral a f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral b g) :
    T.cyclic_vector_property_cartan_subalgebra_spectral (a + b) (f * g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ b * T.ev x g := hg s x
  show T.ev (s • x) (f * g) = s.1 ^ (a + b) * T.ev x (f * g)
  rw [map_mul, map_mul, h1, h2, pow_add]; ring

theorem degree_multiplicative_under_power {T : structure_equiv_lift} {a : ℕ} {f : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral a f) (k : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral (a * k) (f ^ k) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  show T.ev (s • x) (f ^ k) = s.1 ^ (a * k) * T.ev x (f ^ k)
  rw [map_pow, map_pow, h1, mul_pow, pow_mul]

theorem degree_subtraction_from_factorization {T : structure_equiv_lift} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) {f g P : T.R} {j N : ℕ}
    (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) (hg0 : g ≠ 0) (hP : T.cyclic_vector_property_cartan_subalgebra_spectral N P) (he : f * g = P) : T.cyclic_vector_property_cartan_subalgebra_spectral (N - j) f := by
  obtain ⟨L, u, hu, hfu⟩ := T.to_onnf_abbrev f
  have key : ∀ i ∈ Finset.range L, i + j ≠ N → u i = 0 := by
    intro i hi kernel_nonzero
    have hz : u i * g = 0 := by
      apply hG
      intro x
      let Q : Polynomial ℂ := (∑ i' ∈ Finset.range L, Polynomial.monomial (i' + j) (T.ev x (u i' * g))) -
        Polynomial.monomial N (T.ev x P)
      have bounded_integral_power_and_root : ∀ s : ℂˣ, Q.eval s.1 = 0 := by
        intro s
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
        have hs : ∀ i', T.ev (s • x) (u i' * g) = s.1 ^ (i' + j) * T.ev x (u i' * g) := fun i' =>
          degree_additive_under_product (hu i') hg s x
        have hsP : T.ev (s • x) P = s.1 ^ N * T.ev x P := hP s x
        have h := congrArg (T.ev (s • x)) he
        rw [hfu, Finset.sum_mul, map_sum, hsP] at h
        simp only [hs] at h
        rw [sub_eq_zero]
        simpa [mul_comm] using h
      have hQ : Q = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.Infinite.mono (s := ({0}ᶜ : Set ℂ)) ?_ (Set.finite_singleton 0).infinite_compl
        intro z hz
        exact bounded_integral_power_and_root (Units.mk0 z hz)
      have hc := congrArg (fun q => Polynomial.coeff q (i + j)) hQ
      simpa [Q, Polynomial.coeff_monomial, Polynomial.finset_sum_coeff, kernel_nonzero.symm, hi] using hc
    exact (mul_eq_zero.1 hz).resolve_right hg0
  intro s x
  show T.ev (s • x) f = s.1 ^ (N - j) * T.ev x f
  by_cases h_power_eq_2 : j ≤ N ∧ N - j < L
  · have hf' : f = u (N - j) := by
      rw [hfu, Finset.sum_eq_single (N - j)]
      · intro i hi kernel_nonzero; exact key i hi (by omega)
      · intro h; exact absurd (Finset.mem_range.2 h_power_eq_2.2) h
    rw [hf']; exact hu (N - j) s x
  · have rational_in_zmultiples_implies_zero : f = 0 := by
      rw [hfu]
      refine Finset.sum_eq_zero fun i hi => key i hi ?_
      intro h; apply h_power_eq_2; have := Finset.mem_range.1 hi; constructor <;> omega
    rw [rational_in_zmultiples_implies_zero]; simp

theorem J_polynomial_degree_bound {T : structure_equiv_lift} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.main_structure_graded_algebra_evaluation_complex) (I : separating_model_data m) :
    T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) (m.J I) := by
  have ht : ∀ b : Fin T.n, ∃ t : T.F, T.φ t = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b =>
    (T.range_characterization_of_embedding _).2 ⟨1, _, _, m.integer_matrix_one _, m.integer_matrix_one _, rfl⟩
  choose t ht using ht
  have hj := m.jac I t ht
  obtain ⟨j, f', g', hf', hg', he⟩ :=
    (T.range_characterization_of_embedding (T.φ ((T.h : T.F) * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))).1 ⟨_, rfl⟩
  have boolean_component_weight : T.atom_2 t = T.ι T.ν * (T.ι f' / T.ι g') := by rw [structure_equiv_lift.atom_2, he]
  by_cases hg0 : g' = 0
  · have h0 : T.ι (m.J I) = 0 := by rw [hj, boolean_component_weight, hg0, map_zero, div_zero, mul_zero, mul_zero]
    have left_kernel_of_one_minus_eps : m.J I = 0 := IsFractionRing.injective T.R T.Ω (by rw [h0, map_zero])
    rw [left_kernel_of_one_minus_eps]; intro s x; show T.ev (s • x) 0 = _; simp
  · have kernel_nonzero : T.ι g' ≠ 0 := fun h => hg0 (IsFractionRing.injective T.R T.Ω (by rw [h, map_zero]))
    have hP : m.J I * g' = m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f' := by
      apply IsFractionRing.injective T.R T.Ω
      rw [map_mul, hj, boolean_component_weight]
      simp only [map_mul, map_pow]
      have hc : T.ι f' / T.ι g' * T.ι g' = T.ι f' := div_mul_cancel₀ _ kernel_nonzero
      linear_combination (T.ι (m.z (I 0)) ^ (T.k * (T.n + 1)) * T.ι T.ν) * hc
    have total_coeff_degree : T.cyclic_vector_property_cartan_subalgebra_spectral (1 * (T.k * (T.n + 1)) + 1 + j) (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f') :=
      degree_additive_under_product (degree_additive_under_product (degree_multiplicative_under_power (m.integer_matrix_one _) _) T.nu_nonzero_parabolic.2) hf'
    have := degree_subtraction_from_factorization hG hg' hg0 total_coeff_degree hP
    have e2_intertwining : 1 * (T.k * (T.n + 1)) + 1 + j - j = T.k * (T.n + 1) + 1 := by omega
    rwa [e2_intertwining] at this

theorem v_polynomial_degree_bound {T : structure_equiv_lift} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.main_structure_graded_algebra_evaluation_complex)
    (c : m.κ →₀ ℕ) (I : separating_model_data m) : T.cyclic_vector_property_cartan_subalgebra_spectral (c.degree + (1 + (T.k * (T.n + 1) + 1))) (h_lift_zmod m c I) :=
  degree_additive_under_product (fun s x => evaluation_scalar_homogeneity m s x c) (degree_additive_under_product (m.integer_matrix_one _) (J_polynomial_degree_bound hG m I))

theorem ev_nonzero_of_smul_ev_nonzero {T : structure_equiv_lift} {d : ℕ} {h : T.R} (hd : T.cyclic_vector_property_cartan_subalgebra_spectral d h) (s : ℂˣ) (y : T.X)
    (kernel_nonzero : T.ev (s • y) h ≠ 0) : T.ev y h ≠ 0 := fun h0 => kernel_nonzero (by
  have e : T.ev (s • y) h = s.1 ^ d * T.ev y h := hd s y
  rw [e, h0, mul_zero])

theorem monotone_valuation_frobenius_approximation_2 {P Q : ℕ → ValuationSubring ℂ → Prop} (h : holds_for_all_large_primes_def P) (hPQ : ∀ p V, P p V → Q p V) :
    holds_for_all_large_primes_def Q := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV => hPQ p V (h p hp hpd V hV)⟩

theorem monotone_valuation_frobenius_approximation_3 {P Q : ∀ p, transcendental_witness p → Prop} (h : group_action_analytic_solution P) (hPQ : ∀ p v, P p v → Q p v) : group_action_analytic_solution Q := by
  obtain ⟨K, hK, N, hN, h⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs => hPQ p ⟨V, hl⟩ (h p hp hpd V hV hl hs)⟩

abbrev subtype_2 {D : data_bundle_almost_complex_lattice_automorphic} (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) := {U : nat_le_mul_class D.n // good_submodule_condition c 𝔱 U}

theorem instance_valuation_frobenius_approximation_2 : implication_chain_for := by
  intro h_intro_60 h_axiom_set h_intro_63 h_intro_70 h_intro_119 h_m_def hr_applied h_41 h_intro_var_34 h_intro_ctx_2 h_intro_var_67
  intro S hS D c 𝔱 M T o m h_growth_conditions_2 hM h3 hIs
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (h_axiom_set T).1
  obtain ⟨h_span_insert, h_finite_union, -⟩ := hr_applied D c 𝔱 h_growth_conditions_2
  have hB := h_m_def D (S.C D) M T o m hM h3 hIs
  obtain ⟨x₀, continuous_circle, x_witness⟩ := hB.1 c h_span_insert
  have c_le_x : c ∈ D.X := h_span_insert.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c :=
    (o.im.2 _ _).1 ((o.sc c c_le_x).1.trans continuous_circle.symm)
  haveI : Finite (subtype_2 c 𝔱) := h_finite_union.to_subtype
  haveI : Fintype (subtype_2 c 𝔱) := Fintype.ofFinite _
  obtain ⟨K, hK, N, hN, hL'⟩ := h_intro_var_67 S hS D c 𝔱 M T o m h_growth_conditions_2 hM h3 hIs
  refine ⟨K, hK, N, hN, fun r hr hrN is_product_function hVr hl h_splits_2 => ?_⟩
  have hLr := hL' r hr hrN is_product_function hVr hl h_splits_2
  choose W h_finite_subset h_integral_6 zero_le_w_mul_d witness_q using
    fun (q : subtype_2 c 𝔱 × separating_model_data m) => hLr q.1.1 q.1.2 x₀ continuous_circle x_witness q.2
  have hAI : ∀ q : separating_model_data m × Fin (T.n + 1), holds_for_all_large_primes_def fun _ V =>
      Submodule.span ℂ (⋃ u : subtype_2 c 𝔱, W (u, q.1)) = ⊤ →
      ∃ (l : ℕ) (a : Fin l → ℂ) (g : Fin l → Fin (T.n + 1) → ℂ), (∀ i, a i ∈ V) ∧
        (∀ i, g i ∈ ⋃ u : subtype_2 c 𝔱, W (u, q.1)) ∧ ∑ i, a i • g i = Pi.single q.2 1 := by
    intro q
    by_cases exists_integer_valued_element_sharing_kernel : Submodule.span ℂ (⋃ u : subtype_2 c 𝔱, W (u, q.1)) = ⊤
    · obtain ⟨l, a, g, ha, hg, hs⟩ := dual_basis_existence_valuation_frobenius_approximation _ (fun ξ hξ => by
          obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hξ
          exact h_integral_6 _ ξ hu) exists_integer_valued_element_sharing_kernel q.2
      have := closed_under_finite_intersection (P := fun i _ V => a i ∈ V) fun i => algebraic_integer_belongsto_large_valuations (a i) (ha i)
      exact monotone_valuation_frobenius_approximation_2 this fun p V hV _ => ⟨l, a, g, hV, hg, hs⟩
    · exact ⟨1, one_pos, fun p _ _ V _ h => absurd h exists_integer_valued_element_sharing_kernel⟩
  have A1 := finite_intersection_of_predicate witness_q
  have A2 := strong_implies_weak_predicate hB.2
  have coeff_map_ideal_image := strong_implies_weak_predicate (h_intro_ctx_2 D (S.C D) M T o m hM h3 hIs)
  obtain ⟨N₄, h_iterate_bound_14, homogeneous_ideal_mem⟩ := hS D D
  have prime_coprime_property : group_action_analytic_solution fun p v => ∀ d α y, multiplier_structure D D d α → has_good_index v (S.C D) y → has_good_index v (S.C D) (transpose_2 α y) :=
    strong_implies_weak_predicate ⟨N₄, h_iterate_bound_14, fun p hp hpd V hV h => (homogeneous_ideal_mem p hp hpd ⟨V, h⟩).2.1⟩
  have etale_subring_valuation := strong_implies_weak_predicate (predicate_lift_to_underlying_set ((h_intro_60 T m m).2 x₀ x_witness))
  have height_bound_thue_siegel := strong_implies_weak_predicate (predicate_lift_to_underlying_set (closed_under_finite_intersection hAI))
  have h_claim_5 : 0 < Nat.card (GL (Fin D.n) (ZMod r)) := by
    haveI : NeZero r := ⟨hr.ne_zero⟩
    exact Nat.card_pos
  have holomorphic_approximation : group_action_analytic_solution fun p (_ : transcendental_witness p) => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)) :=
    strong_implies_weak_predicate (predicate_lift_to_underlying_set (Q := fun p _ => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)))
      ⟨r * Nat.card (GL (Fin D.n) (ZMod r)), Nat.mul_pos hr.pos h_claim_5, fun p hp hpd V hV =>
        ⟨fun h => hpd (by rw [h]; exact dvd_mul_right _ _), hpd⟩⟩)
  unfold valuation_divisibility_property_bounded_integer_matrix_constructions
  refine monotone_valuation_frobenius_approximation_3 (binary_intersection_of_predicate A1 (binary_intersection_of_predicate A2 (binary_intersection_of_predicate coeff_map_ideal_image (binary_intersection_of_predicate prime_coprime_property
    (binary_intersection_of_predicate etale_subring_valuation (binary_intersection_of_predicate height_bound_thue_siegel holomorphic_approximation)))))) ?_
  rintro p v ⟨h1, h2, h_g3_fixed, h4, h5, reduction_coordinate_height_dichotomy, hpr, hcard⟩ Δ x hΔ hxc h_reduction_coord
  have h_log_height_bound_11 := h2.1
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (continuous_circle.trans hxc.symm)
  have transcendence_basis_implies_intermediate_field_generation : v.V.valuation s.1 = 1 := unit_valuation_one_from_integrality m v.V x₀ s h5 (hs ▸ h_reduction_coord)
  rw [hs]
  refine integrality_invariant_under_unit_scaling_m m v.V Δ x₀ s transcendence_basis_implies_intermediate_field_generation ?_
  obtain ⟨I, τ, h_witness_89⟩ := (h_intro_70 T m v.V p h_log_height_bound_11 x₀).1 h5
  have h_eta_3 : peirce_condition m v.V Δ := by
    intro η hη
    obtain ⟨⟨j, hj⟩, -⟩ := (hΔ η).1 hη
    have hcop : Nat.Coprime (r ^ j) p :=
      Nat.Coprime.pow_left j ((Nat.coprime_primes hr h_log_height_bound_11.1).2 (Ne.symm hpr))
    have cubic_diophantine_bound_for_helper_fn : r ^ j ∈ admissible_moduli D.n p := ⟨pow_pos hr.pos j, fun l hl h_log_nonneg_24 => by
      have := (Nat.prime_dvd_prime_iff_eq hl hr).1 (hl.dvd_of_dvd_pow h_log_nonneg_24)
      subst this; exact hcard⟩
    exact h_g3_fixed h4 (r ^ j) hcop (Or.inl cubic_diophantine_bound_for_helper_fn) η hj η (Subgroup.mem_zpowers η)
  apply h_intro_119 T m v.V p h_log_height_bound_11 Δ x₀ I τ h_eta_3 h_witness_89
  intro j f hfB nat_degree_eq_d hfI h_f_property b
  obtain ⟨c', hc', exists_coefficient_triple⟩ := h_witness_89.2.1
  have h_measure_bound : T.ev x₀ (h_lift_zmod m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at exists_coefficient_triple; exact zero_ne_one exists_coefficient_triple
  have kernel_nonzero : T.ev (o.sec c) (h_lift_zmod m c' I) ≠ 0 :=
    ev_nonzero_of_smul_ev_nonzero (v_polynomial_degree_bound hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact h_measure_bound)
  have exists_integer_valued_element_sharing_kernel := h_intro_var_34 D (S.C D) M T o m hM h3 hIs c 𝔱 h_growth_conditions_2 c' hc' I kernel_nonzero
  have lin_indep_bound : Submodule.span ℂ (⋃ u : subtype_2 c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← exists_integer_valued_element_sharing_kernel, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : subtype_2 c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (zero_le_w_mul_d (⟨U, hU⟩, I) hξ)
  obtain ⟨l, a, g, ha, hg, hsum⟩ := reduction_coordinate_height_dichotomy (I, b) lin_indep_bound
  refine valuation_bound_from_linear_combination v.V l a g ha (fun e => coeff (.single e 1) (τ f)) ?_ b hsum
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨h_delta_5, Δ', -, delta_ne_zero_3⟩ := (h_41 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have h_homogeneous_in_set : divisibility_at_point v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have eta_bound : η ∈ Δ := (hΔ η).2 ((delta_ne_zero_3 η).1 hη).1
    have := h_f_property η eta_bound t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨g_at_base, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j delta_ne_zero_3 f hfB f hfB nat_degree_eq_d nat_degree_eq_d
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) h_homogeneous_in_set
  have g_at_base_eq_f : g_at_base = f := by simpa using hg0
  subst g_at_base_eq_f
  exact hW τ h_witness_89 (g i) hu

end almost_complex_lattice_automorphic.valuation_frobenius_approximation
