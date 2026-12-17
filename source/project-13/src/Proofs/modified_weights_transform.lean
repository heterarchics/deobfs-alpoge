import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.ultrafilter_data (canonical_choice separates_points_by_algebra_maps)

namespace witt_relation_holds_for_all

theorem shear_preserves_linear_independence {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : separates_points_by_algebra_maps top bot) (t : B → K) {v : σ → V}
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
    (hsep : separates_points_by_algebra_maps top bot) (c : B → R) (w : σ → 𝒜 → R) :
    extend_weight_by_correction top bot (-c) (extend_weight_by_correction top bot c w) = w := by
  funext α l
  have hb : ∀ β, extend_weight_by_correction top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [extend_weight_by_correction, hsep.2 _ β]
  simp only [extend_weight_by_correction] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem constant_frame_preservation {A : masking_structure} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.pair_type_of_A_F)
    {top bot : B → σ} (hsep : separates_points_by_algebra_maps top bot) (c : B → A.computable_with_exp_bound) {w : σ → 𝒜 → A.computable_with_exp_bound} (h : polynomial_vanishes_on_weight_matrix P w) :
    polynomial_vanishes_on_weight_matrix P (extend_weight_by_correction top bot c w) := by
  unfold polynomial_vanishes_on_weight_matrix matrix_submodule_retraction at h ⊢
  convert shear_preserves_linear_independence hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, extend_weight_by_correction, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem transform_iff_condition {A : masking_structure} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.pair_type_of_A_F) {top bot : B → σ} (hsep : separates_points_by_algebra_maps top bot) (c : B → A.computable_with_exp_bound) (w : σ → 𝒜 → A.computable_with_exp_bound) :
    polynomial_vanishes_on_weight_matrix P (extend_weight_by_correction top bot c w) ↔ polynomial_vanishes_on_weight_matrix P w := by
  refine ⟨fun h => ?_, constant_frame_preservation P hsep c⟩
  simpa [transform_involution hsep c w] using constant_frame_preservation P hsep (-c) h

theorem inverse_transform_preserves_offset {𝒜 : Type} {Z : 𝒜 → integer_valued_function} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : exists_renaming_subgroup} {π : ℝ}
    (hoff : twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : twisted_all_steps_in_complement (transformed_process g⁻¹ Z) (canonical_choice ψ Z) π := by
  let e : product_finite_type ≃ᵐ product_finite_type :=
    { toEquiv := g.1, measurable_toFun := measurable_swap_2 g, measurable_invFun := measurable_swap_2 g⁻¹ }
  have hP : pair_type_of_A_F.map e = pair_type_of_A_F := swap_measure_preserving g
  unfold twisted_all_steps_in_complement probabilistic_independence_bounds.probability_x at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, transformed_process g Z α ω ≠ canonical_choice φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have boolean_component_weight : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [transformed_process, canonical_choice, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [boolean_component_weight, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem monotonicity_of_relation {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.pair_type_of_A_F} {Z : 𝒜 → integer_valued_function} {w : σ → 𝒜 → A.computable_with_exp_bound} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.approximation_property_sieve_approximation_properties_3 P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.approximation_property_sieve_approximation_properties_3 P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem base_case_zero_indices {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.pair_type_of_A_F} (hP : P ∈ S.W) (Z : 𝒜 → integer_valued_function) {w : σ → 𝒜 → A.computable_with_exp_bound} (hw : polynomial_vanishes_on_weight_matrix P w)
    (p : ℝ) : S.approximation_property_sieve_approximation_properties_3 P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).construct_jacket_instance.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := masking_structure.proj_smul_x P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [normed_smul_metric_space.zero_smul'] at hr hξ
  have existence_special_eigenvector : S.scaled_y0 w 0 P E = 0 := hξ
  rw [hr, existence_special_eigenvector, dist_self]

end witt_relation_holds_for_all

open witt_relation_holds_for_all in
theorem main_result_prop_d_main_estimates_and_descent : prop_d_sieve_bilinear_intersection_axioms := by
  intro density_zero_filter transfer point move scaled_level_bound_from_approximation step_property_witness_weighted_valuation A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := step_property_witness_weighted_valuation K hN
  have hM := density_zero_filter K.S
  have hπ : 0 < K.π := hN.normalized_squared_norm.1
  have h_sieve_inequality : K.S.sieve_constant ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.q_lower_bound] : 1 ≤ K.Q))
    nlinarith [hN.sieve_constant.1, hN.sieve_constant.2.1]
  have hμ : 0 ≤ K.μ := hN.sieve_constant.1.trans h_sieve_inequality
  have pred_trace : K.S.sqrt_eight_lambda_eta ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.q_lower_bound] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, card_is_finite := ?_, zero := ?_,
      shear_map := ?_, scaled_level_bound_from_approximation := ?_ }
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
    refine ⟨hL.card_is_finite y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.approximation_property_sieve_approximation_properties_3 P Z w 0 0 0 (i * K.π))
      fun P hP => base_case_zero_indices K.S hP Z (hw P) _
    simpa [algebraic_cocycle_data.multiplicative_homomorphism_structure] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : polynomial_vanishes_on_weight_matrix P w := (transform_iff_condition P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).shear_map top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨constant_frame_preservation P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).shear_map top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (scaled_level_bound_from_approximation K.S Z).rep w a y e _ _ h.2

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

namespace pullback_homogeneity_preservation

private theorem pullback_invariance_is_good_homogeneous {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → integer_valued_function) (p : ℝ) :
    twisted_all_steps_in_complement (transformed_process 1 (Z ∘ Prod.map f id)) (canonical_choice (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, transformed_process 1 (Z ∘ Prod.map f id) x ω ≠ canonical_choice (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [transformed_process, canonical_choice, probabilistic_independence_bounds.rename_fixes_iff_kernel.mpr (one_mem _)]
    rfl
  simp only [twisted_all_steps_in_complement, Nat.cast_zero, zero_mul]
  exact (probabilistic_independence_bounds.independent_family_measure.measure_of_false h).le

end pullback_homogeneity_preservation

theorem opaque_prop_f_holds : prop_f_sieve_bilinear_intersection_axioms := by
  intro embedding_bounds_implies_sieve_2 embedding_exists_alias_2 prop_d_main_chain prop_e_bilinear A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c morphism_evaluation_at_points hf hint hab
    house_zero_eq_zero_house_function_and_theta_polynomials hrep
  have hrows := (prop_e_bilinear K).1 σ
  have hsub : K.circuit_decomposition_def Z (K.prodLift_x σ ∘ f) b y e i c := by
    have h := (prop_d_main_chain K hK (Z ∘ Prod.map f id) (K.prodLift_x τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.prodLift_x σ ∘ f) 1 b y e i 0 c (fun _ => morphism_evaluation_at_points _) (pullback_homogeneity_preservation.pullback_invariance_is_good_homogeneous f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (embedding_bounds_implies_sieve_2 K.S).mono hsub.2 le_rfl fun P hP h_mem_4 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((embedding_exists_alias_2 K.S P (K.prodLift_x σ) E hP (hrows.frame P) hE.1).sub f a b hf hab house_zero_eq_zero_house_function_and_theta_polynomials).2]
  exact h_mem_4.2 E hE

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E.ultrafilter_data (separates_points_by_algebra_maps)
open bounded_height_framework.G (partition_block is_norm_on_R2)

private theorem weight_pairing_existence {ι : Type} {dep : ι → ℕ} :
    separates_points_by_algebra_maps (fun β : partition_block dep => ((β, false) : is_norm_on_R2 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem weight_monotonicity_in_branch {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : partition_block dep → ℝ≥0)
    (ξ : ℝ≥0) (β : partition_block dep) (hst : s β ≤ t β) (l : ℕ) :
    tag_of (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      tag_of (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold tag_of
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem opaque_proposition_implication_main_estimates_and_descent : prop_g_sieve_bilinear_intersection_axioms := by
  intro h_weights_transform _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : module_element_from_integers K dep z' = extend_weight_by_correction (fun β : partition_block dep => ((β, false) : is_norm_on_R2 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.partition_block.fst_2 β)) - K.val (z (G.partition_block.fst_2 β)))
      (module_element_from_integers K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [module_element_from_integers, G.step_update, extend_weight_by_correction]
      simp
      ring
    · simp [module_element_from_integers, G.step_update, extend_weight_by_correction]
  rw [hfr]
  refine ((h_weights_transform K hK F (module_element_from_integers K dep z)).shear_map (fun β : partition_block dep => ((β, false) : is_norm_on_R2 dep))
    (fun β => (β, true)) _ _ y e i m weight_pairing_existence fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (weight_monotonicity_in_branch s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.ultrafilter_data (canonical_choice separates_points_by_algebra_maps)

namespace exponential_pi_parameter_bounds

variable {A : masking_structure} {n : ℕ}

theorem monotone_in_p_exponential_pi_parameter_bounds {S : algebraic_cocycle_data A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → integer_valued_function}
    {p p' : ℝ} (h : S.good_tuple_structure_truncated_gauge_approximation Z p) (hp : p ≤ p') : S.good_tuple_structure_truncated_gauge_approximation Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem nonneg_exponential_pi_parameter_bounds {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ weight_complement x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold weight_complement
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem empty_set_exponential_pi_parameter_bounds {r : ℕ} (x : ℝ) : weight_complement x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [weight_complement]

theorem card_product_sigma_KC (K : growth_data_sorting_network_permutation_bounds A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem exp_bound_upper {K : growth_data_sorting_network_permutation_bounds A n} (h : K.parameter_bounds_structure) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.linear_poly_t - K.growth_rate_param)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.hundred_times_pow_Q_le_pow_Q (i := 60) (j := 80) (by norm_num), h.q_pow_pos 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) * 4 = 8 * c * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by ring
    _ ≤ K.π := h.normalized_squared_norm.2

theorem exp_bound_negative_exponent {K : growth_data_sorting_network_permutation_bounds A n} (h : K.parameter_bounds_structure) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.growth_rate_param) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.linear_poly_t := mul_nonneg (Nat.cast_nonneg n) h.root_in_subfield.2.1
  have he : Real.exp (-K.growth_rate_param) ≤ Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.growth_rate_param)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.hundred_times_pow_Q_le_pow_Q (i := 35) (j := 80) (by norm_num), h.q_pow_pos 35]
  rw [le_div_iff₀ (h.q_pow_pos 20)]
  calc 2 * c * Real.exp (-K.growth_rate_param) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) * (K.Q : ℝ) ^ 20 := by
          have := h.q_pow_pos 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by ring
    _ ≤ K.π := h.normalized_squared_norm.2

theorem pi_over_Q20_le_pi_over_4 {K : growth_data_sorting_network_permutation_bounds A n} (h : K.parameter_bounds_structure) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.normalized_squared_norm.1.le (by norm_num)
    (by linarith [h.hundred_times_pow_Q_le_pow_Q (i := 0) (j := 20) (by norm_num)])

end exponential_pi_parameter_bounds

open exponential_pi_parameter_bounds in
theorem prop_h_holds_main_estimates_and_descent : prop_h_sieve_bilinear_intersection_axioms := by
  intro hB A n K hK
  have weighted_monomial_function : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ) (i : ℕ),
      realizes_L Z z 0 → (∀ α, K.growth_rate_param ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.good_tuple_structure_truncated_gauge_approximation Z (i * K.π) ∧ K.S.good_tuple_structure_truncated_gauge_approximation Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i morphism_evaluation_at_points hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := monotone_in_p_exponential_pi_parameter_bounds ((hB Z z K.growth_rate_param morphism_evaluation_at_points).1 K.S hz) (exp_bound_upper hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨monotone_in_p_exponential_pi_parameter_bounds h4 ?_, h4⟩
    nlinarith [hK.normalized_squared_norm.1]
  refine ⟨weighted_monomial_function, ?_⟩
  intro σ _ _ Z z morphism_evaluation_at_points hσ
  have hx := hK.root_in_subfield.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_product_sigma_KC]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (weighted_monomial_function Z (K.shifted_value z) i morphism_evaluation_at_points (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (nonneg_exponential_pi_parameter_bounds hx l.2))
  · rw [card_product_sigma_KC]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.q_lower_bound]) (by norm_num)))
  · intro α γ u hαγ hu
    have not_indep_x : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.shifted_value z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.shifted_value z l - K.growth_rate_param) := by
      intro v boolean_component_weight l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := boolean_component_weight (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.shifted_value z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.growth_rate_param) * Real.exp (weight_complement K.x l.2 - K.growth_rate_param) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [growth_data_sorting_network_permutation_bounds.shifted_value]; ring
          _ ≤ Real.exp (z α) * Real.exp (weight_complement K.x l.2 - K.growth_rate_param) := by gcongr
          _ = Real.exp (K.shifted_value z l - K.growth_rate_param) := by
              rw [← Real.exp_add]; congr 1; simp only [growth_data_sorting_network_permutation_bounds.shifted_value, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.shifted_value z) K.growth_rate_param morphism_evaluation_at_points).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) not_indep_x house_zero_eq_zero_house_function_and_theta_polynomials homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        compose_phi_with_projection (update_add_multiple_main_estimates_and_descent α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [compose_phi_with_projection, update_add_multiple_main_estimates_and_descent]
      · simp [compose_phi_with_projection, update_add_multiple_main_estimates_and_descent, hl]
    rw [he] at hg
    exact hg.trans (exp_bound_negative_exponent hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have not_indep_x : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.shifted_value z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.shifted_value z l - K.growth_rate_param) := by
      intro v boolean_component_weight l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := boolean_component_weight (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : weight_complement K.x (∅ : K.C) ≤ 2 * K.x * K.r + weight_complement K.x l.2 := by
          rw [empty_set_exponential_pi_parameter_bounds]; linarith [nonneg_exponential_pi_parameter_bounds hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.shifted_value z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.growth_rate_param +
                (weight_complement K.x l.2 - K.growth_rate_param)) := by
              gcongr; simp only [growth_data_sorting_network_permutation_bounds.shifted_value]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.growth_rate_param) *
                Real.exp (weight_complement K.x l.2 - K.growth_rate_param) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (weight_complement K.x l.2 - K.growth_rate_param) := by gcongr
          _ = Real.exp (K.shifted_value z l - K.growth_rate_param) := by
              rw [← Real.exp_add]; congr 1; simp only [growth_data_sorting_network_permutation_bounds.shifted_value, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.shifted_value z) K.growth_rate_param morphism_evaluation_at_points).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) not_indep_x
      (fun v l hl => hnone v l hl) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    exact ⟨g, hg.trans ((exp_bound_negative_exponent hK hcard).trans (pi_over_Q20_le_pi_over_4 hK))⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
