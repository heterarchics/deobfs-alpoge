import Proofs.good_reduction_prime
import Proofs.lagrange_eq_equivalence
import Proofs.loc_integral_matrix_conds
import Proofs.adjugate_intertwining

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix Finset almost_complex_lattice_automorphic.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : structure_alt_jac n} {h : vec_2 n ℚ_[q]} {E : ℤ → sq_matrix n ℚ_[q]} {τ τ' κ κ' : sq_matrix n ℚ_[q]}
abbrev denominable_element (q : ℕ) [Fact q.Prime] : Subring ℚ_[q] := (NormedField.valuation (K := ℚ_[q])).integer
theorem projection_matrix : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
variable (H : SolutionBundle L c h E)
include H
theorem eigenvalue_scaling_bound_idempotent_eigenvalue_bounds (i : ∀ i, monotone_predicate_le (denominable_element q) (E i)) {s : ℤ} (hs : |s| ≤ c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ (s * i) • E i) :
    monotone_predicate_le (denominable_element q) (((q ^ (c₀ * c) : ℕ) : ℚ_[q]) • τ) := fun a b => by
  rw [← mul_one τ, ← H.sum, mul_sum, smul_sum, Matrix.sum_apply]
  refine sum_mem fun k m => ?_
  obtain ⟨l, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ((c₀ * c : ℕ) : ℤ) + s * k by
    have := mul_le_mul hs (abs_le.2 (mem_Icc.1 m)) (abs_nonneg _) (Int.natCast_nonneg _)
    rw [← abs_mul] at this
    rw [Nat.cast_mul]
    linarith [neg_abs_le (s * k)])
  rw [t, smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ projection_matrix, e, zpow_natCast]
  exact mul_mem (pow_mem (natCast_mem _ q) l) (i k a b)
theorem rank_bound_and_orthogonality (c0 : 0 < c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ ((c₀ : ℤ) * i) • E i) (u : IsUnit τ) (a : parabolic_automorphism_structure L κ) (e : κ' * κ = 1)
    (i : monotone_predicate_le (denominable_element q) κ) (i' : monotone_predicate_le (denominable_element q) κ') (z : τ * κ * E 0 = E 0) :
    (∀ m, 0 < m → ∀ a b, (τ * κ) ^ m *ᵥ a = a → (τ * κ) ^ m *ᵥ b = b → ad L _ a *ᵥ b = 0) ∧
      (τ * κ - 1).rank ≤ (minpoly ℚ_[q] (τ * κ)).natDegree - 1 := by
  have z' : κ * E 0 = E 0 := u.mul_left_cancel (by rw [← mul_assoc, z, t, mul_zero, zpow_zero, one_smul])
  obtain ⟨w, w_is_grade_zero, hw⟩ := H.lift_mul_invariance _ ((a h).trans (by rw [show κ *ᵥ h = h by
    simpa only [← mulVec_mulVec, H.self] using congrArg    (· *ᵥ h) z'])) e i i' z'
  have N : ∀ k : ℤ, ‖w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)‖ = ‖(q : ℚ_[q])‖ ^ ((c₀ : ℤ) * k) := fun k => by
    rw [norm_mul, norm_zpow, show ‖w k‖ = 1 from congrArg NNReal.toReal (hw k).1, one_mul]
  have J := zpow_right_injective₀ (norm_pos_iff.2 (projection_matrix (q := q))) Padic.norm_p_lt_one.ne
  have c1 : (c₀ : ℤ) ≠ 0 := by omega
  refine H.ad_double_root_element (s := fun k => w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)) (fun k => by
    rw [mul_assoc, (hw k).2, mul_smul_comm, t, smul_smul]) (by simp [w_is_grade_zero]) (fun k l e => mul_left_cancel₀ c1
      (J ((N k).symm.trans ((congrArg norm e).trans (N l))))) fun k kappa_injective m m0 e => mul_ne_zero c1 kappa_injective (J ?_)
  have := congrArg norm e
  rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) m0.ne', N] at this
  exact this.trans (zpow_zero _).symm
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p N N' : ℕ} {a b g : sq_matrix D.n (contraction_like_map p)} {𝔱 : nat_le_mul_class D.n} {π : sq_matrix D.n ℚ}
abbrev ev (q : primes_neq_p p) : sq_matrix D.n (contraction_like_map p) →+* sq_matrix D.n ℚ_[q.1.1] := (Pi.evalRingHom _ q).mapMatrix
theorem ev_eq_implies_f_eq_f (h : ∀ q, ev q a = ev q b) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem evaluation_integrality {q : primes_neq_p p} (h : norm_bounded_by_p_adic_valuation_galois_2 q 1 a) : monotone_predicate_le (denominable_element q.1.1) (ev q a) := h
theorem integrality_multiplicative (h : unit_norm_condition_p_adic_valuation_galois_2 N a) (h' : unit_norm_condition_p_adic_valuation_galois_2 N' b) : unit_norm_condition_p_adic_valuation_galois_2 (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  unit_criterion_iff.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (unit_criterion_iff.1 h.2.2.1 q).hasDeriv_mul_eventuallyEq (unit_criterion_iff.1 h'.2.2.1 q), unit_criterion_iff.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (unit_criterion_iff.1 h'.2.2.2 q).hasDeriv_mul_eventuallyEq (unit_criterion_iff.1 h.2.2.2 q)⟩
theorem integrality_inverse_idempotent_eigenvalue_bounds (h : unit_norm_condition_p_adic_valuation_galois_2 N a) : unit_norm_condition_p_adic_valuation_galois_2 N a⁻¹ := ⟨h.1, isUnit_nonsing_inv_iff.2 h.2.1, h.2.2.2, by
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h.2.1)]; exact h.2.2.1⟩
theorem cyclotomic_integrality {θ : sq_matrix D.n ℚ} (h : matrix_degree_bounded.multiplier_structure D D N θ) : unit_norm_condition_p_adic_valuation_galois_2 N (semiconj_map p θ) := by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, B, e'⟩ := K.iff_integral_extension_automorphism.1 h
  exact ⟨h0, .of_mul_eq_one _ (K.det_mul_inv_eq_one h), unit_criterion_iff.2 fun q => by rw [← map_commutes_with_nsmul, ← e]; exact int_reduction_norm_bounded A,
    unit_criterion_iff.2 fun q => by rw [K.det_inv_eq_inv_det h, ← map_commutes_with_nsmul, ← e']; exact int_reduction_norm_bounded B⟩
theorem conjugation_equivalence_idempotent_eigenvalue_bounds (j : good_pair_structure_good_pair_approximation 𝔱 π) (e : a * a⁻¹ = 1) : bounded_growth_subalgebra a 𝔱 g ↔ g * (a⁻¹ * semiconj_map p π * a) = a⁻¹ * semiconj_map p π * a := by
  refine ⟨fun h => ?_, fun h x m => ?_⟩
  · have : a * g * (a⁻¹ * semiconj_map p π) = semiconj_map p π := Matrix.ext fun i k => by
      have := congrFun (h _ (j.1 (Pi.single k 1))) i
      rwa [mulVec_single_one, mulVec_mulVec, ← mul_assoc] at *
    conv_rhs => rw [← this, ← mul_assoc, ← mul_assoc a⁻¹, mul_eq_one_comm.1 e, one_mul, mul_assoc]
  · have := congrArg (a * · * a⁻¹) h
    simp only [← mul_assoc, e, one_mul] at this
    rw [mul_assoc _ a, mul_assoc _ a, e, mul_one, mul_one] at this
    rw [← j.2.1 x m, ← map_smul_compat_p_adic_valuation_galois_2, mulVec_mulVec, mulVec_mulVec, this]
theorem main_inequality_bound_quadratic_form_packing_bounds (s c₁ c₂ : ℕ) : ∃ K : ℕ, ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.p_is_nonunit s).le_add_dup (Le.c a.1 1)).trace_JAJA ((((((Le.c a.1 3).trace_JAJA N).trace_JAJA p).p_is_nonunit c₁).le_add_dup
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
theorem element_integrality_from_set (h3 : 3 < p) (h : a ∈ unit_approximation_set D p 3) : unit_norm_condition_p_adic_valuation_galois_2 1 a := ⟨one_pos, .of_mul_eq_one _ (K.right_inverse_in_units_set h3 h.1),
  unit_criterion_iff.2 fun q => by rw [Nat.cast_one, one_smul]; exact K.modular_set_implies_condition h, by rw [Nat.cast_one, one_smul]; exact h.2.2⟩
theorem delta_i (h3 : 3 < p) {G : Set (sq_matrix D.n (contraction_like_map p))} (G2 : G ⊆ transfer_structure_congruence D p) (property_N : ∀ g ∈ transfer_structure_congruence D p, Lie.is_good_transform D.L g) {c c₀ : ℕ} (c0 : 0 < c₀)
    (q : primes_neq_p p) (dvr_uniformizer_order : ∀ h, uniform_diophantine_structural_data.bounded_representation_data D q.1.1 h → ∃ τ ∈ G, (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : vec_2 D.n ℚ_[q.1.1]) (i : ℤ),
      ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • x)
    (k : a ∈ unit_approximation_set D p 3) (j : good_pair_structure_good_pair_approximation 𝔱 π) (s : weight_data_structure_analytic_structural_axioms D c π q.1.1) : ∃ τ ∈ G, (∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1) ∧ bounded_growth_subalgebra a 𝔱 τ ∧
      unit_norm_condition_p_adic_valuation_galois_2 (q.1.1 ^ (c₀ * c)) τ ∧ ∀ η, ∀ κ ∈ unit_approximation_set D p 3, ev q η = ev q τ * ev q κ → bounded_growth_subalgebra a 𝔱 η → orthogonality_at_prime_q D q η ∧
        ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1 := by
  classical
  obtain ⟨_, h, E, H, e0, residue_field_alg_instance⟩ := s
  have r := K.right_inverse_in_units_set h3 k.1
  have hm := fun g (m : g ∈ transfer_structure_congruence D p) => B.ad_intertwining_map (Pi.evalRingHom _ q) (property_N g m).2
  have l : ∀ g ∈ transfer_structure_congruence D p, ∀ q, ev q g⁻¹ * ev q g = 1 := fun g m q => by rw [← map_mul, K.left_inverse_in_units_set h3 m, map_one]
  have H' := H.conj (g := ev q a⁻¹) (hm _ (K.inverse_in_level_set h3 k).1) (mul_eq_one_comm.1 (l a k.1 q))
  have full_sum_bounds_and_degree_inequality : ∀ i, monotone_predicate_le (denominable_element q.1.1) (ev q a⁻¹ * E i * ev q a) := fun i => ((evaluation_integrality (modular_set_implies_condition k q).2).mul (residue_field_alg_instance i)).mul (evaluation_integrality (modular_set_implies_condition k q).1)
  have e1 : ev q a⁻¹ * E 0 * ev q a = ev q (a⁻¹ * semiconj_map p π * a) := by rw [map_mul, map_mul, e0]; rfl
  obtain ⟨τ, m, t1, t2⟩ := dvr_uniformizer_order _ ⟨_, H'.level_c_preservation⟩
  have t : ∀ i, ev q τ * (ev q a⁻¹ * E i * ev q a) = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • _ := fun i =>
    mulVec_injective (funext fun x => by
      rw [← mulVec_mulVec, smul_mulVec]; exact t2 _ i (by rw [mulVec_mulVec, H'.le, smul_mulVec]))
  have sum_bounded_by_next_growth : ∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1 := fun q' z => ⟨t1 q' z, by
    rw [← l τ (G2 m) q', show ev q' τ = 1 from t1 q' z, mul_one]⟩
  have d : ∀ (g : sq_matrix D.n (contraction_like_map p)) (N : ℕ), (∀ q', q' ≠ q → ev q' g = 1) → monotone_predicate_le (denominable_element q.1.1) ((N : ℚ_[q.1.1]) • ev q g) →
      p_adic_approximation_p_adic_valuation_galois_2 1 ((N : contraction_like_map p) • g) 0 := fun g N o i => unit_criterion_iff.2 fun q' a b => by
    rcases eq_or_ne q' q with rfl | z
    · exact i a b
    · exact (norm_mul_le (N : ℚ_[q'.1.1]) (g a b q')).trans (mul_le_one₀ (nat_le_pow_T q' N) (norm_nonneg _)
        ((congrArg norm (congrFun₂ ((o q' z).trans (map_one (ev q')).symm) a b)).trans_le (rho_identity_quotient_lift_trivial a b)))
  refine ⟨τ, m, sum_bounded_by_next_growth, (conjugation_equivalence_idempotent_eigenvalue_bounds j r).2 (ev_eq_implies_f_eq_f fun q' => ?_), ⟨pow_pos q.1.2.pos _, (property_N τ (G2 m)).1,
    d _ _ t1 (eigenvalue_scaling_bound_idempotent_eigenvalue_bounds H' full_sum_bounds_and_degree_inequality (Nat.abs_cast c₀).le t), d _ _ (fun q' z => (sum_bounded_by_next_growth q' z).2) (eigenvalue_scaling_bound_idempotent_eigenvalue_bounds H' full_sum_bounds_and_degree_inequality (s := -c₀)
      ((abs_neg _).trans (Nat.abs_cast c₀)).le fun i => ?_)⟩, fun η κ k' e ta => ?_⟩
  · rw [map_mul]
    rcases eq_or_ne q' q with rfl | z
    · rw [← e1, t, mul_zero, zpow_zero, one_smul]
    · rw [(sum_bounded_by_next_growth q' z).1, one_mul]
  · rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ projection_matrix), ← mul_smul_comm, ← t, ← mul_assoc, l τ (G2 m), one_mul]
  have := rank_bound_and_orthogonality H' c0 t ((property_N τ (G2 m)).1.map (ev q)) (κ := ev q κ) (hm κ k'.1) (l κ k'.1 q) (evaluation_integrality (modular_set_implies_condition k' q).1)
    (evaluation_integrality (modular_set_implies_condition k' q).2) (by
    rw [← e, e1, ← map_mul, (conjugation_equivalence_idempotent_eigenvalue_bounds j r).1 ta])
  rw [← e] at this
  refine ⟨fun m m0 a b u v => this.1 m m0 a b (map_pow (ev q) η m ▸ u) (map_pow (ev q) η m ▸ v), ?_⟩
  rw [show (η - 1).map (· q) = ev q η - 1 from (map_sub (ev q) η 1).trans (by rw [map_one])]
  exact this.2
omit [Fact p.Prime] in
theorem small (grp : ring_structure_axiom) (property_downward : joint_property_prop) (adic_cover_finite_subcover : telescoping_average_bound) (rat : cross_domain_galois_bound) (wr : central_element_fixed_point) (property_N : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) (f1 : bilinear_form_shift_operator.solve_linear_system) (sc_implies : matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n)
    (gcd_in_span_bound : matrix_quadratic_form_bounds.number_theoretic_transfer.subfield_integral_element) (ch : dedekind_zeta_nonvanishing → E.arc_relation_property) : auxiliary_bound_prop_p_adic_valuation_galois_2 := fun vector_x D C g ite_choice => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g ite_choice
  obtain ⟨c1, -, property_downward⟩ := property_downward D C g ite_choice
  obtain ⟨c2, -, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover D C g ite_choice
  obtain ⟨abs_le_one_cases, -, rat⟩ := rat D C g ite_choice
  obtain ⟨c, c', diagonal_torus_element_root_group_frobenius⟩ := diagonal_torus_element_root_group_frobenius wr property_N f1 sc_implies gcd_in_span_bound (ch vector_x) D
  obtain ⟨K₀, hK⟩ := main_inequality_bound_quadratic_form_packing_bounds (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + abs_le_one_cases + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy omega_bound_hypothesis
    ⟨preserves_mem, ⟨x, mt⟩, tg⟩ i f triangular_action_conditions pair_relation_preserves_integrality bounded_of_succ => ?_⟩
  obtain ⟨h_main_conjunction, G2, ad_cubed_eq_ad, -, dvr_uniformizer_order⟩ := grp p e he (by omega)
  obtain ⟨frobenius_lift_degree_bound_result, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace property_downward := (property_downward p e he (by omega)).2
  replace adic_cover_finite_subcover := adic_cover_finite_subcover p e he (by omega) 3 N γ (semiconj_map p θ)
  subst he
  have h3 : 3 < p := by omega
  have product_sum_eval := lifting_property_sufficient_condition ad_cubed_eq_ad
  have I := (h_main_conjunction e.good_p_adic_elements (.inl (.inr rfl))).2
  obtain ⟨π, pj, diagonal_torus_element_root_group_frobenius⟩ := diagonal_torus_element_root_group_frobenius 𝔱 x δ N₀ j mt i f triangular_action_conditions pair_relation_preserves_integrality bounded_of_succ
  have a0 := log_natCast_nonneg N₀
  have integer_matrix_one : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have total_scale : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have power_p_minus_one_in_closure : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have four_vector_interleave := K₀.cast_nonneg (α := ℝ)
  generalize one_point_weighted_sum_probabilistic_independence_bounds : N * p + log N₀ = Z
  have flattening_exists : 2 ≤ Z := by linarith
  have eigenvalue_condition_pullback := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := cone_module_from_family (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 eigenvalue_condition_pullback diagonal_torus_element_root_group_frobenius (hK Z _ _ N p ⟨flattening_exists, a0, by linarith⟩
    ⟨flattening_exists, log_nonneg eigenvalue_condition_pullback, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨flattening_exists, by linarith, by linarith⟩ ⟨flattening_exists, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, bounded_ideal, hQ⟩ : ∃ Q : _ × _ → primes_neq_p p, Function.Injective Q ∧ ∀ t, weight_data_structure_analytic_structural_axioms D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta bounded_of_succ lc using fun t => delta_i h3 G2 (fun g u => (property_downward g u).1) c0 (Q t) (dvr_uniformizer_order _) preserves_mem pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, h_orthogonal_levels_3, -⟩ := id bs
  have mul_preservation_data : approximable_by_witness P (P.mul_preservation (semiconj_map p θ)) := equiv_transfer good_homomorphism_data.identity_2 (good_homomorphism_data.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.one_in_modular_set) (pair_relation_def.identity_2 ok.1)
  have matrix_conjugate : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.left_inverse_in_units_set h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ h_m_prime_bound h_eta_ne_one choose_property_2 h_eta_4 eta_lt_quarter using fun k => adic_cover_finite_subcover _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.abs_le_one_cases h3⟩
    (by simp) (K.alpha_construction_in_target_set hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨frobenius_lift_degree_bound_result, mul_preservation_data, G2 (m _), by rw [matrix_conjugate _ _ u.1]; exact element_integrality_from_set h3 h_orthogonal_levels_3, by rw [matrix_conjugate _ _ u.2]; exact cyclotomic_integrality hθ⟩
  choose pair_element st using fun k => r2 _ (h_eta_ne_one k) (equiv_symmetric_idempotent_eigenvalue_bounds h3 (eta_lt_quarter k))
  have w := fun k => (r1 _ _ (st k)).2 (choose_property_2 k)
  have family_sets : ∀ g ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, e.I g := fun g h => algebraic_group_decomposition.G_entries_in_A (e.iterate_R_ge_two (by omega)) h
  obtain ⟨F, hF⟩ := e.zmod_char_group_homomorphism e.s.N
  obtain ⟨k₁, k₂, noetherian_implies_factorization_opaque, eval_poly_mv_at⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (pair_element k)) (by simp)
  have h_three_le_two_pow := fun k => integrality_multiplicative (integrality_multiplicative (bounded_of_succ (k, i₁ k)) (element_integrality_from_set h3 (h_m_prime_bound k))) (integrality_inverse_idempotent_eigenvalue_bounds (bounded_of_succ (k, i₂ k)))
  have p_adic_val : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (bounded_ideal.ne (a₁ := (k₂, i₂ k₂)) fun u => noetherian_implies_factorization_opaque (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.right_inverse_in_units_set h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (bounded_ideal.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.p_is_nonunit ⟨flattening_exists, Nat.cast_nonneg _, (hQ t).2⟩ _
  have indicator_vec := integrality_multiplicative (integrality_inverse_idempotent_eigenvalue_bounds (h_three_le_two_pow k₂)) (h_three_le_two_pow k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → sq_matrix D.n (contraction_like_map p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at h_eta_ne_one choose_property_2 h_eta_4 eta_lt_quarter st p_adic_val indicator_vec
  have rel_index_multiplicative_formula := K.left_inverse_in_units_set h3 (G2 (h_eta_ne_one k₂))
  have ir := K.right_inverse_in_units_set h3 (G2 (h_eta_ne_one k₂))
  have g1 := (I _ (h_eta_ne_one k₂)).2.1
  have g2 := (I _ g1).2.2 _ (h_eta_ne_one k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← rel_index_multiplicative_formula, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have bad_reduction_condition := equiv_preserved_under_transform h3 product_sum_eval (eta_lt_quarter k₂) (G2 g2)
  rw [mul_p_adic_valuation_galois_2_5, ← mul_assoc, ir, one_mul] at bad_reduction_condition
  obtain ⟨j', s'⟩ := r2 _ g2 (equiv_transitive_idempotent_eigenvalue_bounds h3 (equiv_symmetric_idempotent_eigenvalue_bounds h3 (eta_lt_quarter k₁)) bad_reduction_condition)
  have e1 : pair_element k₂ * j' = pair_element k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := inverse_in_group e.hH.1 (w k₂).1
  have submatrix_2 := Loc.S.mul (family_sets _ gi.1) (hF _ _ (family_sets _ (w k₁).1) (family_sets _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 eval_poly_mv_at)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at submatrix_2
  have t' := (tg _ g2).1.1 ⟨cm _ choose_property_2, cm _ h_eta_4⟩
  refine ⟨_, j', _, _, ⟨s', cm _ choose_property_2, fun i => ?_⟩, t', indicator_vec, ?_, lc _ _ _ (K.modular_set_mul_closed (K.inverse_in_level_set h3 (h_m_prime_bound k₂)) (h_m_prime_bound k₁)) p_adic_val t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (submatrix_2.i.pow _) submatrix_2 i
  · rw [mul_one, mul_one]
    exact (((L _).trace_JAJA (L _)).trace_JAJA ((L _).trace_JAJA (L _))).up (by omega)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
