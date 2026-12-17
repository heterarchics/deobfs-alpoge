import Proofs.etale_unramified_props
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.p_adic_quotient_completion
open Matrix Filter MvPowerSeries filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition

theorem weight_component_formula {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ} {A : Type} [CommRing A] (G : hypothesis_structure_nonzero_weights H μ A) {h W : vec_2 n A} (e : h = G.h) {Y : sq_matrix n A}
    (lo : main_arithmetic_geometry_results H μ ⊤ W) (f : strict_weight_vanishing H μ (Y * ex H W)) {a} (w : H.wt a ⬝ᵥ μ = -1) :
    W a = -(∑ b, Y a b * h b + ∑ b, (Y a b - (1 : sq_matrix n A) a b) * W b) := by
  have z : ((Y * ex H W) *ᵥ G.h) a = 0 := Finset.sum_eq_zero (s := Finset.univ) (f := fun b => (Y * ex H W) a b * G.h b)
    fun b _ => by
      by_cases y : G.h b = 0
      · rw [y, mul_zero]
      · exact mul_eq_zero_of_left (f a b (by rw [w, show H.wt b = 0 from G.h_satisfies_weight_zero b y]; simp)) _
  rw [← mulVec_mulVec, G.ex_mul_vec_add_shift lo, mulVec_add, ← e, Pi.add_apply] at z
  show _ = -((Y *ᵥ h) a + ((Y - 1) *ᵥ W) a)
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  linear_combination z

theorem option_eval_selector : weight_bound_on_solution_coefficients := fun D C s K N g d J _ => by
  let ι := {z : ℝ × (g.R →+* ℂ) × (g.R →+* MvPowerSeries (Fin d) ℂ) × vec_2 s.s.N (MvPowerSeries (Fin d) ℂ) // 2 ≤ z.1 ∧
    (∀ a, z.2.1 (g.o a) = (a : K)) ∧ power_series_solution_structure (d := d) s g z.2.1 z.2.2.1 z.2.2.2 ∧
    ∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → bounded_rational_scaling z.1 ((z.2.2.1 (g.f j)).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  suffices h : special_element_data (intertwining_matrix_structure_galois_transfer_and_transition_matrices (Fin d) (symplectic_change_of_basis hX) (J + 1)) fun i => i.1.2.2.2 by
    haveI := (Finsupp.finite_of_degree_le (σ := Fin d) J).to_subtype
    obtain ⟨c, hc⟩ := equiv_extension_preserves_injectivity hX (fun z : Fin s.s.N × {ν : Fin d →₀ ℕ | ν.degree ≤ J} => co z.2.1 fun i => i.1.2.2.2 z.1)
      fun z => h _ _ (Nat.lt_succ_of_le z.2.2)
    exact ⟨c, fun X x ψ W a b e f i ν l => hc (i, ⟨ν, l⟩) ⟨(X, x, ψ, W), a, b, e, f⟩⟩
  obtain ⟨h, h1, h2⟩ := g.eta
  let Ψ : g.R →+* ι → MvPowerSeries (Fin d) ℂ := RingHom.pi fun i => i.1.2.2.1
  have a1 : Set.range g.o ∪ Set.range g.f ⊆ (intertwining_matrix_structure_galois_transfer_and_transition_matrices (Fin d) (symplectic_change_of_basis hX) (J + 1)).comap Ψ := by
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Subring.mem_comap, show Ψ (g.o a) = fun _ => .C ((a : K) : ℂ) from
        funext fun i => (i.2.2.2.1.pt.2 a).trans (congrArg _ (i.2.2.1 a))]
      exact constant_in_bounded_subring (bounded_fn_constant hX (a.isIntegral_coe.map (algebraMap K ℂ).toIntAlgHom).isAlgebraic)
    · exact fun ν e => ⟨1, fun i => by rw [pow_one]; exact i.2.2.2.2 j ν (Nat.le_of_lt_succ e)⟩
  have a2 := etale_preserves_truncated_membership hX h2 (fun i => i.1.2.2.1) (J + 1) fun r => (Subring.closure_le (t := (intertwining_matrix_structure_galois_transfer_and_transition_matrices (Fin d) (symplectic_change_of_basis hX) (J + 1)).comap Ψ)).2 (Set.insert_subset
    (unit_inverse_in_unit_ball hX (a := Ψ h) (b := Ψ h⁻¹.1) (Subring.closure_le.2 a1 h1) (by rw [← map_mul, h.mul_inv, map_one])) a1) r.2
  choose Y eigenvalue_condition_pullback homogeneous_valuation_norm_bounds algebra_tower_analytic_eval using fun i : ι => i.2.2.2.1.ode_submodule_invariance
  have covering_property_fast_growing_bounds_algebraic : ∀ a b, co 0 (fun i => Y i a b) = fun _ => (1 : sq_matrix _ ℂ) a b := fun a b => funext fun i => congrFun₂ (eigenvalue_condition_pullback i) a b
  have hY : ∀ k ≤ J + 1, matrix_entries_in_subalgebra_galois_analytic_approximation (intertwining_matrix_structure_galois_transfer_and_transition_matrices (Fin d) (symplectic_change_of_basis hX) k) Y := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ e => absurd e (Nat.not_lt_zero _)
    | succ k ih =>
      refine fun e a b => pderiv_in_next_level (fun _ => inverse_in_admissible_set hX) (covering_property_fast_growing_bounds_algebraic a b ▸ one_matrix_family_in_set a b) fun j => ?_
      rw [show (fun i => pderiv j (Y i a b)) = _ from funext fun i => congrFun₂ (algebra_tower_analytic_eval i (pderiv j)) a b]
      refine matrix_entries_in_subalgebra_galois_analytic_approximation.mul (special_element_data.ad fun c => ?_) (ih (by omega)) a b
      simp only [Finset.sum_apply]
      exact finite_sum_preserves_set fun l => mul_mem (pderiv_preserves_bounded_subring j (bounded_subring_monotone e (a2 _))) (bounded_subring_monotone (by omega) (a2 _))
  let τ : ℚ →+* MvPowerSeries (Fin d) ℂ := MvPowerSeries.C.comp (algebraMap ℚ ℂ)
  have G := (satisfies_rationality_condition s).map τ
  suffices h : ∀ k ≤ J + 1, special_element_data (intertwining_matrix_structure_galois_transfer_and_transition_matrices (Fin d) (symplectic_change_of_basis hX) k) fun i => i.1.2.2.2 from h _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ _ _ e => absurd e (Nat.not_lt_zero _)
  | succ k ih =>
    intro e a
    by_cases w : s.H.wt a ⬝ᵥ s.μ = -1
    swap
    · rw [show (fun i : ι => i.1.2.2.2 a) = 0 from funext fun i => by_contra fun z => w (i.2.2.2.1.low.1 a z).1]
      exact zero_mem _
    have := neg_mem (add_mem (finite_sum_preserves_set fun b => mul_mem (hY _ e a b) (constant_in_bounded_subring (bounded_fn_constant hX (rational_is_algebraic_over_int ((satisfies_rationality_condition s).h b)))))
      (finite_sum_preserves_set fun b => product_bounded_subring_degree (sub_mem (hY _ e a b) (one_matrix_family_in_set a b)) (by
        rw [map_sub, covering_property_fast_growing_bounds_algebraic, sub_eq_zero]
        exact funext fun i => by simp [co, one_apply, apply_ite]) (ih (by omega) b)))
    rw [show (fun i : ι => i.1.2.2.2 a) = _ from funext fun i => weight_component_formula G ((satisfies_rationality_condition s).h_base_change τ G) i.2.2.2.1.low.1 (homogeneous_valuation_norm_bounds i) w]
    exact this

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.p_adic_quotient_completion
