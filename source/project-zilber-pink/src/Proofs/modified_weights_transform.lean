import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E (integer_valued_function bounded_prime_predicate transformed_process)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple good_element_structure_valuation_integral_closure_convergence)

namespace all_carry_structures_hold

theorem linear_independence_of_shear_images {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : good_element_structure_valuation_integral_closure_convergence top bot) (t : B → K) {v : σ → V}
    (boolean_component_weight : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at boolean_component_weight ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, _root_.smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, _root_.zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := boolean_component_weight g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have kernel_nonzero : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', kernel_nonzero] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem transform_involution {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : good_element_structure_valuation_integral_closure_convergence top bot) (c : B → R) (w : σ → 𝒜 → R) :
    modified_weights top bot (-c) (modified_weights top bot c w) = w := by
  funext α l
  have hb : ∀ β, modified_weights top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [modified_weights, hsep.2 _ β]
  simp only [modified_weights] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem constant_frame_preservation {A : masking_structure} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.e7_structure)
    {top bot : B → σ} (hsep : good_element_structure_valuation_integral_closure_convergence top bot) (c : B → A.main_hypotheses_bundle_automorphic_transfer_framework_2) {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2} (h : cone_relation P w) :
    cone_relation P (modified_weights top bot c w) := by
  unfold cone_relation matrix_factorization_of_submodule at h ⊢
  convert linear_independence_of_shear_images hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, modified_weights, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem transform_iff_condition {A : masking_structure} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.e7_structure) {top bot : B → σ} (hsep : good_element_structure_valuation_integral_closure_convergence top bot) (c : B → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) :
    cone_relation P (modified_weights top bot c w) ↔ cone_relation P w := by
  refine ⟨fun h => ?_, constant_frame_preservation P hsep c⟩
  simpa [transform_involution hsep c w] using constant_frame_preservation P hsep (-c) h

theorem inverse_transform_preserves_offset {𝒜 : Type} {Z : 𝒜 → integer_valued_function} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : exists_renaming_subgroup} {π : ℝ}
    (hoff : bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : bounded_prime_predicate (transformed_process g⁻¹ Z) (primrec_fst_of_tuple ψ Z) π := by
  let e : saturation_set ≃ᵐ saturation_set :=
    { toEquiv := g.1, measurable_toFun := group_action_measurable g, measurable_invFun := group_action_measurable g⁻¹ }
  have hP : e7_structure.map e = e7_structure := measure_invariant_under_group g
  unfold bounded_prime_predicate probabilistic_independence_bounds.probability_x at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, transformed_process g Z α ω ≠ primrec_fst_of_tuple φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have boolean_component_weight : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [transformed_process, primrec_fst_of_tuple, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [boolean_component_weight, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem monotonicity_of_relation {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.e7_structure} {Z : 𝒜 → integer_valued_function} {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.ratfunc_eval_and_deriv_pair P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.ratfunc_eval_and_deriv_pair P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem base_case_zero_indices {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.e7_structure} (hP : P ∈ S.W) (Z : 𝒜 → integer_valued_function) {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hw : cone_relation P w)
    (p : ℝ) : S.ratfunc_eval_and_deriv_pair P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).derivation_orbit_set.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := masking_structure.proj_smul_x P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [normed_smul_metric_space.zero_smul'] at hr hξ
  have existence_special_eigenvector : S.scaled_y0 w 0 P E = 0 := hξ
  rw [hr, existence_special_eigenvector, dist_self]

end all_carry_structures_hold

open all_carry_structures_hold in
theorem opaque_main_result_prop_d : prop_d_sieve_bilinear_intersection_axioms := by
  intro density_zero_filter transfer point move scaled_level_bound_from_approximation step_property_for_components A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := step_property_for_components K hN
  have hM := density_zero_filter K.S
  have hπ : 0 < K.π := hN.normalized_squared_norm.1
  have h_sieve_inequality : K.S.sieve_constant ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.q_lower_bound] : 1 ≤ K.Q))
    nlinarith [hN.sieve_constant.1, hN.sieve_constant.2.1]
  have hμ : 0 ≤ K.μ := hN.sieve_constant.1.trans h_sieve_inequality
  have pred_trace : K.S.transpose_2 ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.q_lower_bound] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, card_fin_m_fintype := ?_, zero := ?_,
      apply_equiv_x := ?_, scaled_level_bound_from_approximation := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => monotonicity_of_relation K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff pullback_pos_def_instance h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff pullback_pos_def_instance
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ pullback_pos_def_instance h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (inverse_transform_preserves_offset hoff hψ) pullback_pos_def_instance
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have h_div_le_self : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.q_lower_bound]) (by norm_num)
    have hlo : K.S.main_arithmetic_geometry_results y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans h_div_le_self))
    have h_log_ratio : K.S.main_arithmetic_geometry_results y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans h_div_le_self))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo h_log_ratio).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact monotonicity_of_relation K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.card_fin_m_fintype y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.ratfunc_eval_and_deriv_pair P Z w 0 0 0 (i * K.π))
      fun P hP => base_case_zero_indices K.S hP Z (hw P) _
    simpa [algebraic_cocycle_data.multiplicative_homomorphism_structure] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : cone_relation P w := (transform_iff_condition P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).apply_equiv_x top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨constant_frame_preservation P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).apply_equiv_x top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (scaled_level_bound_from_approximation K.S Z).rep w a y e _ _ h.2

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
