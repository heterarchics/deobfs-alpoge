import Proofs.integral_closure_eval
import Proofs.zariski_closure_analytic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.geometric_nullstellensatz_condition
open Matrix MvPolynomial Function Filter Topology
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} [Fintype L]
  {w x x' : Fin s → K} {β : algebraic_element s → L → ℂ} {p : algebraic_element s} {q : K} {n : ℕ}

lemma has_fderiv_at_aeval {σ : Type} [Fintype σ] {u : algebraic_element s → σ → ℂ} {u' : σ → algebraic_element s →L[ℂ] ℂ} (h : ∀ o, HasFDerivAt (u · o) (u' o) p)
    (Q : MvPolynomial σ ℚ) : HasFDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u p) (pderiv o Q) • u' o) p := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const (a : ℂ) p
  | add P Q a b => simpa [add_smul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, Finset.smul_sum, mul_smul, apply_ite (aeval (u p))]
lemma analytic_at_ev (a : AnalyticAt ℂ β p) (q : K) : AnalyticAt ℂ (fun z => ev (β z) q) p :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _
lemma aeval_mem_integral_closure_polynomial_representation_and_determinant_solvers {σ : Type} {u : σ → K} (m : ∀ i, u i ∈ PerfectoidData L) (G : MvPolynomial σ ℚ) : aeval u G ∈ PerfectoidData L := by
  have := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.aeval_eigenvalue_map (PerfectoidData L).val (fun i => ⟨u i, m i⟩) G
  exact (show aeval u G = _ from this) ▸ Subtype.prop _
abbrev abs_ev (y : L → ℂ) (a : K) : ℝ := NormedField.toAbsoluteValue ℂ (ev y a)
variable (δ L₀ n β p) in
def hypothesis_structure_nonzero_weights : Prop := ∀ᶠ z in 𝓝 p, AnalyticAt ℂ β z ∧ triplet_structure (β z) ∧ ∀ q ∈ AuxiliaryDataStructure δ L₀ n, ∀ a,
  fderiv ℂ (fun z => ev (β z) q) z (Pi.single a 1) = ev (β z) (δ a q)

variable (S : good_tuple_structure_polynomial_representation_and_determinant_solvers δ L₀ w) (hL : AuxiliaryDataStructure δ L₀ (n + 1) ⊆ L)
include S hL
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.shift_deriv (analytic : AnalyticAt ℂ β p) (h : ∀ᶠ z in 𝓝 p, triplet_structure (β z) ∧ ∀ a, ev (β z) (w a) = z a) (m : q ∈ AuxiliaryDataStructure δ L₀ n)
    {Q : MvPolynomial (Option (Fin s)) ℚ} (e : aeval (fun o : Option _ => o.elim q w) Q = 0)
    (ne : ev (β p) (aeval (fun o : Option _ => o.elim q w) (pderiv none Q)) ≠ 0) (a : Fin s) :
    fderiv ℂ (fun z => ev (β z) q) p (Pi.single a 1) = ev (β p) (δ a q) := by
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ o : Option (Fin s), o.elim q w ∈ AuxiliaryDataStructure δ L₀ n := Option.rec m (S.mem' n)
  have over_morphism_component_properties := fun o => mem_integral_closure (hL (.inl (max_bound_bounded_arithmetic_instances_3_2 o)))
  have t := h.self_of_nhds.1
  have z0 : ∀ y : L → ℂ, triplet_structure y → ev y 0 = 0 := fun y t => by simpa using t.to_mvpolynomial 0
  have d := (has_fderiv_at_aeval (fun o : Option _ => (analytic_at_ev analytic (o.elim q w)).differentiableAt.hasFDerivAt) Q).unique
    ((hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq (h.mono fun z c => (c.1.comp over_morphism_component_properties Q).symm.trans (by rw [e, z0 _ c.1])))
  have d1 := congrArg (fun T : algebraic_element s →L[ℂ] ℂ => T (Pi.single a 1)) d
  have d2 := congrArg (ev (β p)) (theta_series_lie_algebra.K.derivation_chain_rule_mvpolynomial_derivation_transcendence_2 (δ a) (fun o : Option _ => o.elim q w) Q)
  rw [e, map_zero, z0 _ t, t.dot_product (fun _ => aeval_mem_integral_closure_polynomial_representation_and_determinant_solvers over_morphism_component_properties _) fun o => mem_integral_closure (hL (S.d_in_unit_interval (max_bound_bounded_arithmetic_instances_3_2 o) a))] at d2
  have d3 : ∀ b, fderiv ℂ (fun z => ev (β z) (w b)) p (Pi.single a 1) = ev (β p) (δ a (w b)) := fun b => by
    rw [EventuallyEq.fderiv_eq (h.mono fun z c => c.2 b), (hasFDerivAt_apply b p).fderiv,
      show δ a (w b) = (1 : Matrix _ _ K) a b from congrFun (congrFun S.dual a) b, one_apply]
    split_ifs with c
    · simpa [c] using (t.to_mvpolynomial 1).symm
    · simp [c, z0 _ t]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Fintype.sum_option, Option.elim_none,
    Option.elim_some, ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply, d3, ← t.comp over_morphism_component_properties] at d1 d2
  exact mul_left_cancel₀ ne (add_right_cancel (d1.trans d2))
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.iterated_ev_eq_ev_iterated (G : hypothesis_structure_nonzero_weights δ L₀ β p n) {j : ℕ} (hx : ∀ a, x a ∈ AuxiliaryDataStructure δ L₀ j) (x0 : det_delta_matrix δ x ≠ 0) (hq : q ∈ AuxiliaryDataStructure δ L₀ j) :
    ∀ l : List (Fin s), j + l.length ≤ n → downward_map (fun z b a => ev (β z) (prime_span_is_prime δ x b (w a))) l (fun z => ev (β z) q) =ᶠ[𝓝 p]
      fun z => ev (β z) (nat_poly_bound_growth_bound_predicates δ x l q)
  | [], _ => .rfl
  | b :: l, hl => by
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have m := mono hl' (power_in_span hx hq l)
    filter_upwards [(good_tuple_structure_polynomial_representation_and_determinant_solvers.iterated_ev_eq_ev_iterated G hx x0 hq l hl').fderiv (𝕜 := ℂ), G] with z c d
    refine (congrArg (fun T : algebraic_element s →L[ℂ] ℂ => T fun a => ev (β z) (prime_span_is_prime δ x b (w a))) c).trans ?_
    rw [nat_poly_bound_growth_bound_predicates, S.sum_congruence_posdef x0, d.2.1.dot_product (fun a => mem_integral_closure (hL (det_ratio_in_next_stage (fun a => mono ((Nat.le_add_right _ _).trans hl) (hx a))
      (S.mem' n a) b))) fun a => mem_integral_closure (hL (S.d_in_unit_interval m a)), pi_eq_sum_univ' fun a => ev (β z) (prime_span_is_prime δ x b (w a))]
    simp only [map_sum, map_smul, smul_eq_mul, d.2.2 _ m]
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.bound (G : hypothesis_structure_nonzero_weights δ L₀ β p n) {T C : ℝ} {m i e : ℕ} (spec_condition_a : 0 ≤ T) (C0 : 0 ≤ C)
    (H : ∀ A (x : ℝ), AnalyticAt ℂ A p → 1 ≤ x → (∀ q ∈ L₀, abs_ev (β p) q ≤ 1 → iterated_derivative_norm_bound A i (fun z => ev (β z) q) p x) →
      ‖(of (A p)).det‖ ^ m * T ≤ C * x ^ e) {x₀ : Fin s → K} (t₀ : Top δ L₀ (abs_ev (β p)) 0 x₀) (t' : Top δ L₀ (abs_ev (β p)) n x') :
    ∀ k, k * i ≤ n → ∀ x, Top δ L₀ (abs_ev (β p)) (k * i) x → T ^ k * abs_ev (β p) (det_delta_matrix δ x₀) ^ (3 ^ i * e) ≤
      (C * abs_ev (β p) (det_delta_matrix δ x') ^ m) ^ k * abs_ev (β p) (det_delta_matrix δ x) ^ (3 ^ i * e) := by
  obtain ⟨analytic, pt, -⟩ := G.self_of_nhds
  have V := pt.smul_linear_map (NormedField.toAbsoluteValue ℂ)
  have r : ∀ j ≤ n, ∀ a ∈ AuxiliaryDataStructure δ L₀ (j + 1), a ∈ PerfectoidData L := fun j h a c => mem_integral_closure (hL (mono (Nat.succ_le_succ h) c))
  intro k
  induction k with
  | zero => exact fun _ x t => by simpa using pow_le_pow_left₀ (V.nn _) (t.le fun a => ⟨mono (by simp) (t₀.1 a).1, (t₀.1 a).2⟩) _
  | succ k ih =>
    intro hk x₂ t₂
    rw [Nat.succ_mul] at hk t₂
    have hk' : k * i ≤ n := (Nat.le_add_right _ _).trans hk
    obtain ⟨x, t⟩ := S.top V (r _ hk')
    have p0 := S.to_nat_primrec V t
    have x0 : det_delta_matrix δ x ≠ 0 := fun c => by rw [c, V.zero] at p0; exact p0.false
    have max_bound_bounded_arithmetic_instances_3_2 := fun a => (t.1 a).1
    have o : 1 ≤ abs_ev (β p) (det_delta_matrix δ x₂) / abs_ev (β p) (det_delta_matrix δ x) :=
      (one_le_div p0).2 (t₂.le fun a => ⟨mono (Nat.le_add_right _ _) (max_bound_bounded_arithmetic_instances_3_2 a), (t.1 a).2⟩)
    have b := H (fun z b a => ev (β z) (prime_span_is_prime δ x b (w a))) _ (analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => analytic_at_ev analytic _)
      (one_le_pow₀ (n := 3 ^ i) o) fun q hq q_bracket_bound l hl => by
        rw [(S.iterated_ev_eq_ev_iterated hL G max_bound_bounded_arithmetic_instances_3_2 x0 (mono (Nat.zero_le _) hq) l (by omega)).self_of_nhds]
        exact (S.cons_vector V (r _ hk) t t₂ (mono (Nat.zero_le _) hq) q_bracket_bound l (by omega)).trans
          (pow_le_pow_right₀ o (Nat.pow_le_pow_right three_pos hl))
    have d : _ = (of fun b a => ev (β p) (prime_span_is_prime δ x b (w a))).det := pt.det (M := of fun b a => prime_span_is_prime δ x b (w a)) fun b a => r _ hk' _ (det_ratio_in_next_stage max_bound_bounded_arithmetic_instances_3_2 (S.mem' _ a) b)
    rw [S.inverse_matrix_identity_polynomial_representation_and_determinant_solvers x0, det_nonsing_inv, Ring.inverse_eq_inv] at d
    have d' : ‖(of fun b a => ev (β p) (prime_span_is_prime δ x b (w a))).det‖ = (abs_ev (β p) (det_delta_matrix δ x))⁻¹ :=
      (congrArg norm d.symm).trans (V.action_preserves_membership (r _ hk' _ (S.D_in max_bound_bounded_arithmetic_instances_3_2)) (r _ hk' _ (S.inv' _ _ (S.D_in max_bound_bounded_arithmetic_instances_3_2))))
    rw [d', ← pow_mul, div_pow, inv_pow, inv_mul_le_iff₀ (pow_pos p0 m), ← mul_assoc, ← mul_div_assoc,
      le_div_iff₀ (pow_pos p0 _)] at b
    have c := pow_le_pow_left₀ (V.nn _) (t'.le fun a => ⟨mono hk' (max_bound_bounded_arithmetic_instances_3_2 a), (t.1 a).2⟩) m
    have n1 := V.nn (det_delta_matrix δ x')
    have shift_two := V.nn (det_delta_matrix δ x₂)
    calc _ = T * (T ^ k * abs_ev (β p) (det_delta_matrix δ x₀) ^ (3 ^ i * e)) := by ring
      _ ≤ T * _ := mul_le_mul_of_nonneg_left (ih hk' x t) spec_condition_a
      _ = (C * abs_ev (β p) (det_delta_matrix δ x') ^ m) ^ k * (T * abs_ev (β p) (det_delta_matrix δ x) ^ (3 ^ i * e)) := by ring
      _ ≤ _ * (abs_ev (β p) (det_delta_matrix δ x') ^ m * C * abs_ev (β p) (det_delta_matrix δ x₂) ^ (3 ^ i * e)) :=
        mul_le_mul_of_nonneg_left (b.trans (by gcongr)) (by positivity)
      _ = _ := by ring

end almost_complex_lattice_automorphic.Z.geometric_nullstellensatz_condition
