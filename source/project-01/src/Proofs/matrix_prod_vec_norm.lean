import Proofs.local_analytic_factorization
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace matrix_product_vector
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {k : ℕ}

theorem computable_succ_computable_function_closure_5 {j : ℕ} (f : Fin (j + 1) → Matrix (Fin k) (Fin k) ℂ) (x : Fin k → ℂ) :
    (List.ofFn f).prod *ᵥ x = f 0 *ᵥ ((List.ofFn fun i : Fin j => f i.succ).prod *ᵥ x) := by
  rw [List.ofFn_succ, List.prod_cons, mulVec_mulVec]

theorem zero_2 (f : Fin 0 → Matrix (Fin k) (Fin k) ℂ) (x : Fin k → ℂ) : (List.ofFn f).prod *ᵥ x = x := by
  rw [List.ofFn_zero, List.prod_nil, one_mulVec]

theorem gen (θ : B → B →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (x : B → Fin k → ℂ) (s : B) (j : ℕ) (v : Fin j → B) :
    field_data θ (fun _ => {x}) s fun t => (List.ofFn fun i => θ t (v i)).prod *ᵥ x t := by
  induction j with
  | zero =>
    simp only [zero_2]
    exact field_data.base x rfl
  | succ j ih =>
    simp only [computable_succ_computable_function_closure_5]
    exact field_data.field _ (v 0) (ih fun i => v i.succ)

theorem squared_norm_equals_ev_norm_sq (β : Fin k → ℂ) : squared_norm_vector β = ‖ev β‖ ^ 2 := (EuclideanSpace.norm_sq_eq (ev β)).symm

end matrix_product_vector

open matrix_product_vector in
theorem main_conjunction_result_spectral_sl2_analytic : extended_hypothesis_bundle → induction_on_construction fun _ J _ _ _ D => approx_def.nil_list J D.ϑ ∧ approx_def.hensel_derivative_val_one_factorization J D.θ D.ϑ D.ν ∧ approx_def.c_prime_is_valid J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy v => ?_, fun p U G G' P hc y hy j v₀ v => ?_, fun p U G G' P hc y hy => ?_⟩
  all_goals obtain ⟨k, O, θ, x, measurable_option_wrap, hi, h⟩ := o.cardinality_degree_inequality σ J J' D hD p U G G' P hc y hy
  · obtain ⟨-, -, ι, hι⟩ := h y measurable_option_wrap
    have z := hi.nil y measurable_option_wrap (List.ofFn v) (by simp)
    rw [List.map_ofFn] at z
    rw [hι, show (List.ofFn fun i => θ y (v i)).prod = 0 from z, zero_mulVec]
    exact map_zero ι
  · obtain ⟨rk, nm, ι, hι⟩ := h y measurable_option_wrap
    have a := ((o.M0 k).2 (θ y v₀) 0).2.2.2.2.1 ((List.ofFn fun i => θ y (v i)).prod *ᵥ x y)
    rw [squared_norm_equals_ev_norm_sq, squared_norm_equals_ev_norm_sq, ← mul_pow, nm] at a
    rw [hι, hι, computable_succ_computable_function_closure_5, LinearIsometry.norm_map, LinearIsometry.norm_map]
    refine ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 a).trans ?_
    gcongr
    rw [matrix_step_function_data_structure.ν, rk]
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨C, A, Y, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six⟩ := (o.C1 _ _ k O θ _ hi).1.frame y measurable_option_wrap
    have ex : ∀ t, ∃ ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] lp_two_complex, t ∈ O → ∀ (j : ℕ) (v : Fin j → E p),
        iterate_system D.ϑ G' P t v = ι (ev ((List.ofFn fun i => θ t (v i)).prod *ᵥ x t)) := fun t => by
      by_cases ht : t ∈ O
      · exact (h t ht).2.2.imp fun _ h _ => h
      · exact (h y measurable_option_wrap).2.2.imp fun _ _ h => (ht h).elim
    choose ι hι using ex
    have map_inv_three : gauge_frame_existence (σ.r * σ.n) k O θ fun s => {z | s = y ∧ ∃ a, z = fun t => A t *ᵥ a} := by
      refine ⟨hi.isOpen, hi.comm, hi.nil, hi.subring_of_pairs, fun s hs => ?_⟩
      by_cases e : s = y
      · subst e
        refine ⟨C, A, Y, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, ?_⟩
        rintro _ ⟨-, a, rfl⟩
        exact a_le_t_minus_invR_times_J_with_Q.eventually_nhds.mono fun t d => (differentiableAt_const a).congr_of_eventuallyEq
          (d.mono fun t d => by
            dsimp only
            rw [mulVec_mulVec, d.1, one_mulVec])
      · obtain ⟨C, A, Y, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, -⟩ := hi.frame s hs
        exact ⟨C, A, Y, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, fun _ m => (e m.1).elim⟩
    refine ⟨k, fun t => (ι t).toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).symm.toLinearMap ∘ₗ (A t).mulVecLin,
      fun a b => ?_, fun a b e => ?_, fun j v => ⟨_, o.torus_integral_analyticity _ _ _ _ (iterate_ack_four_le_ack_six _ (matrix_product_vector.gen θ x y j v)), ?_⟩⟩
    · exact (((o.C1 _ _ k O θ _ map_inv_three).2 y measurable_option_wrap).2 _ ⟨rfl, a, rfl⟩ _ ⟨rfl, b, rfl⟩).congr
        (.of_forall fun t => ((ι t).inner_map_map _ _).symm)
    · have e' : ev (A y *ᵥ a) = ev (A y *ᵥ b) := (ι y).injective e
      rw [a2, one_mulVec, one_mulVec] at e'
      exact congrArg WithLp.ofLp e'
    · filter_upwards [a_le_t_minus_invR_times_J_with_Q, hi.isOpen.mem_nhds measurable_option_wrap] with t d ht
      refine (hι t ht j v).trans (congrArg (fun u => ι t (ev u)) ?_)
      change _ = A t *ᵥ ((Y t)ᴴ *ᵥ _)
      rw [mulVec_mulVec _ (A t), mul_eq_one_comm.1 d.1, one_mulVec]

end ideal_saturation_main_theorems.spectral_sl2_analytic
