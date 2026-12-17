import Proofs.block_decompose_clm
import Proofs.chart_transition_composition
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.up_map_composition
open product_manifold_block_decomposition
variable {n r : ℕ} {Z Y : compact_riemannian_manifold_data (r * n)} {X : compact_riemannian_manifold_data n} (π : Y.M ≃ₜ (Fin r → X.M)) (ψ : Fin r → Z.M → X.M)

def up (z : Z.M) : Y.M := π.symm fun i => ψ i z
theorem eval_composed_with_w_nonzero (z : Z.M) (i : Fin r) : π (up π ψ z) i = ψ i z := congrFun (π.apply_symm_apply _) i
theorem up_composition_law (c : refined_local_solution_data (r * n) Z.M) (c' : Fin r → refined_local_solution_data n X.M) :
    implies_loc (up π ψ) c (mk π c') = fun y => lift_concat fun i => local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) y :=
  funext fun y => congrArg lift_concat (funext fun i => congrArg (c' i) (eval_composed_with_w_nonzero π ψ (c.symm y) i))
theorem mem_2 {c' : Fin r → refined_local_solution_data n X.M} {z : Z.M} (h : ∀ i, ψ i z ∈ (c' i).source) : up π ψ z ∈ (mk π c').source :=
  (mk_pi_is_pi π c').mem_2.2 fun i => by rw [eval_composed_with_w_nonzero]; exact h i
theorem pointwise_2 {f : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, eventually_differentiable (f i) y) : eventually_differentiable (fun y => lift_concat fun i => f i y) y :=
  (eventually_all.2 h).mono fun z q => (block_assembly_clm ℂ).differentiableAt.comp z (differentiableAt_pi.2 q)

variable {π ψ}
theorem rel (C : extended_hypotheses_spectral_sl2_analytic_3) (hp : product_manifold_structure_spectral_sl2_analytic X Y π) {F : Z.M → ℂ} (o : homogeneous_system_with_derivations (up π ψ) F) {μ : Z.M → E (r * n) →L[ℝ] E (r * n)}
    {ν : X.M → E n →L[ℝ] E n} {ν' : Y.M → E (r * n) →L[ℝ] E (r * n)}
    (h : ∀ (c : Fin r → refined_local_solution_data n X.M) c' (W : Fin r → E n → E n) y, product_chart_compatibility π c c' → (∀ i, schanuel_constants ν (c i) (W i) (π y i)) →
      schanuel_constants ν' c' (fun z => lift_concat fun i => W i (index_var z i)) y) (R : multi_connection_compatibility ψ μ ν) : simultaneous_vanishing_simultaneous_vanishing_lift (up π ψ) μ ν' := by
  obtain ⟨k, w, hw⟩ := R
  refine ⟨fun y => ?_, fun z => lift_concat fun i => w i z, fun z => ?_⟩
  · choose c W q using fun i => k (π y i)
    exact ⟨_, _, h c _ W y (mk_pi_is_pi π c) q⟩
  obtain ⟨c, W, l, q⟩ := hw z
  choose c' W' l' q using q
  have sum_type_cardinality_bound := h c' _ W' (up π ψ z) (mk_pi_is_pi π c') fun i => by rw [eval_composed_with_w_nonzero]; exact l' i
  have p : Pair (up π ψ) c (mk π c') z := ⟨l.1, sum_type_cardinality_bound.1, l.2.1, sum_type_cardinality_bound.2.1⟩
  refine ⟨c, _, W, _, l, sum_type_cardinality_bound, ((inductive_hypothesis.eventually_eq_composition_chart l.2.1 ?_).eventually_nhds.and (pointwise_2 q)).mono fun y e => e.2.congr_of_eventuallyEq e.1⟩
  filter_upwards [inductive_hypothesis.eval_polynomial_at o.1 p] with x a
  have d := ((inductive_hypothesis.triple_span_set C o a).restrictScalars ℝ).hasFDerivAt
  have e1 : ∀ i, local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) = block_projection_clm ℝ i ∘ implies_loc (up π ψ) c (mk π c') := fun i => by
    rw [up_composition_law]; exact funext fun y => (block_decompose_left_inverse (fun i => local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) y) i).symm
  have e2 : ∀ i, fderiv ℝ (local_map_composition_spectral_sl2_analytic (ψ i) c (c' i)) (c x) (W (c x)) = index_var (fderiv ℝ (implies_loc (up π ψ) c (mk π c')) (c x) (W (c x))) i := fun i => by
    rw [e1, ((block_projection_clm ℝ i).hasFDerivAt.comp _ d).fderiv]; rfl
  have phi_preserves_sum_condition : ∀ i, local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) (c x) = c' i (π (up π ψ x) i) := fun i => by
    rw [eval_composed_with_w_nonzero]; exact congrArg (fun x => c' i (ψ i x)) (c.left_inv a.2.2.1)
  have pair_chartAt : ∀ y, is_pi_partial_homeomorph π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := fun y => ⟨(hp.pair_chartAt y).1, (hp.pair_chartAt y).2⟩
  simp only [e2, phi_preserves_sum_condition]
  rw [inductive_hypothesis.chart_map_at_point a.2.2.1, (c_prime_projection_decomposition pair_chartAt (mk_pi_is_pi π c') (fun i => (l' i).1) a.2.2.2).2, block_diagonal_clm_apply]
  simp only [block_decompose_left_inverse, (mk_pi_is_pi π c').at a.2.2.2]
  conv_lhs => rw [← block_decompose_right_inverse (fderiv ℝ (implies_loc (up π ψ) c (mk π c')) (c x) (W (c x)))]
  rfl
end ideal_saturation_main_theorems.spectral_sl2_analytic.up_map_composition

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open up_map_composition derivation_frame_existence.spectral_sl2_analytic in
theorem iterated_connection_norm_bound_implication : extended_hypotheses_spectral_sl2_analytic_3 → transfer_property_spectral_sl2_analytic → exists_product_cover → product_cover_compatibility → jacobian_determinant_factorization_spectral_sl2_analytic → multi_section_norm_bound_under_map → iterated_connection_norm_bound := fun C _ perm_cond_apply pl ideal_O_mul_vec_closed left_right_mul n r m G => by
  obtain ⟨C₀, c1, hC⟩ := left_right_mul (r * n) (Fin m → ℂ) G
  refine ⟨C₀ * ((r * n : ℕ) : ℝ), by positivity, fun Z X K ψ Ω k b j μ ν a fiber_over_set fb h => ?_⟩
  rcases j with _ | j
  · simp
  obtain ⟨Y, π, hp⟩ := perm_cond_apply n r X
  obtain ⟨p1, p2⟩ := pl n r X Y π hp
  choose ν' n1 real_combined_power_bound using p2
  obtain ⟨F, o, rfl⟩ := ideal_O_mul_vec_closed (r * n) Z Y (up π ψ) Ω (π.symm.continuous.comp (continuous_pi fiber_over_set.1)) fun z => by
    obtain ⟨c, c', f, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := fiber_over_set.2 z
    refine ⟨c, product_manifold_block_decomposition.mk π c', f, ⟨a1, ((p1 c').2 _ (product_manifold_block_decomposition.mk_pi_is_pi π c') fun i => (a_le_t_minus_invR_times_J_with_Q i).1).1, a2, mem_2 π ψ fun i => (a_le_t_minus_invR_times_J_with_Q i).2.1⟩, ?_⟩
    rw [up_composition_law]
    exact ⟨pointwise_2 fun i => (a_le_t_minus_invR_times_J_with_Q i).2.2, a3, iterated_double_bound_ackermann_five⟩
  have q := hC Z Y K _ F k b (List.ofFn fun i => (μ i, ν' (ν i))) a o fb (List.forall_mem_ofFn_iff.2 fun i =>
    ⟨up_map_composition.rel C hp o (n1 _) (h i).1, (h i).2.1, real_combined_power_bound _ a (h i).2.2⟩)
  rw [List.map_ofFn, List.length_ofFn] at q
  refine q.trans (mul_le_mul_of_nonneg_right ?_ (by unfold squared_norm_vector; positivity))
  rw [mul_assoc, mul_pow C₀, mul_pow (C₀ ^ _), ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2]
  refine mul_le_mul_of_nonneg_right (le_self_pow₀ c1 (by omega)) ?_
  rw [pow_mul]
  exact sq_nonneg _
end ideal_saturation_main_theorems.spectral_sl2_analytic
