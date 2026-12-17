import Proofs.manifold_chart_structure
import Proofs.matrix_linear_identities

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem linear_map_algebraic_identities.G_map_linear_combination {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V) (L : complex_structure_axioms) (a : ℂ)
    (X Y : E n →L[ℝ] E n) : G.a_component (a • X + Y) = a • G.a_component X + G.a_component Y := by
  unfold clifford_module_structure.a_component
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : eval_composed_with_w_is_zero j ∘L P_monotone_decreasing (a • X + Y) = a • (eval_composed_with_w_is_zero j ∘L P_monotone_decreasing X) + eval_composed_with_w_is_zero j ∘L P_monotone_decreasing Y := by
    rw [((L n).2.2 a X Y).1]
    exact linear_map_algebraic_identities.proj_comp_distrib j a _ _
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem linear_map_algebraic_identities.property_closed_under_linear_combination_spectral_sl2_analytic (h : extended_hypotheses_spectral_sl2_analytic_3) {n : ℕ} (Z : compact_riemannian_manifold_data n) {μ μ' : Z.M → E n →L[ℝ] E n} (h1 : connection_exists_locally μ) (h2 : connection_exists_locally μ') (a : ℂ) :
    connection_exists_locally (a • μ + μ') := fun x => by
  obtain ⟨c, W, hW⟩ := h1 x
  obtain ⟨c', W', hW'⟩ := h2 x
  obtain ⟨U, l⟩ : ∃ U, schanuel_constants μ' c U x := ⟨_, (h.complex_smooth_fderiv_properties n Z c' c x hW'.1 hW.1 hW'.2.1 hW.2.1).1 μ' W' hW'⟩
  refine ⟨c, a • W + U, hW.1, hW.2.1, ?_⟩
  filter_upwards [hW.2.2, l.2.2, c.open_target.mem_nhds (c.map_source hW.2.1)] with y p q t
  have e1 : pullback_endomorphism (a • μ + μ') c y = a • pullback_endomorphism μ c y + pullback_endomorphism μ' c y :=
    linear_map_algebraic_identities.comp_linear_map_distrib ((h.germ_at_zero n).1 _ (((h.D1 n Z).1 c hW.1).2 y t).2).2.1 a (μ (c.symm y)) (μ' (c.symm y)) (toP c y)
  refine ⟨(linear_map_algebraic_identities.subst_scalar_commute p.1 q.1 a).1, ?_⟩
  rw [e1, (linear_map_algebraic_identities.subst_scalar_commute p.1 q.1 a).2, ((h.germ_at_zero n).2.2 a (pullback_endomorphism μ c y) _).1, ((h.germ_at_zero n).2.2 a (fderiv ℝ W y) _).1, p.2, q.2]

theorem linear_map_norm_bound_main : full_hypotheses → linear_map_norm_bound_spectral_sl2_analytic := fun h n V _ _ _ G Z K r b hb μ μ' h1 h2 => by
  have act : ∀ ν : Z.M → E n →L[ℝ] E n, connection_exists_locally ν → ∀ s x, K.ι (K.a_component ν s) x = G.a_component (ν x) (K.ι s x) :=
    fun ν k => (h.K1 n V G Z K ν k).1
  have lin : ∀ ν ν' : Z.M → E n →L[ℝ] E n, connection_exists_locally ν → connection_exists_locally ν' → ∀ a : ℂ, K.a_component (a • ν + ν') = a • K.a_component ν + K.a_component ν' :=
    fun ν ν' nat_index_eq pair_two_eq_add a => (h.operator_lift_algebra n V G Z K).2.1 _ _ fun s x => by
      have e : G.a_component (a • ν x + ν' x) (K.ι s x) = a • G.a_component (ν x) (K.ι s x) + G.a_component (ν' x) (K.ι s x) :=
        congrArg (fun T : V →L[ℂ] V => T (K.ι s x)) (linear_map_algebraic_identities.G_map_linear_combination G h.germ_at_zero a (ν x) (ν' x))
      show K.ι (a • K.a_component ν s + K.a_component ν' s) x = G.a_component (a • ν x + ν' x) (K.ι s x)
      rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, act ν nat_index_eq, act ν' pair_two_eq_add]
  obtain ⟨-, -, -, -, -, -, -, -, implies_nine_le, nine_le_witness, -⟩ := h.polynomial_structure_invariance K.S K.P ((h.ideal_witness_finite_set_property n V G Z).2 K).1 r b hb
  refine ⟨fun a => ⟨linear_map_algebraic_identities.property_closed_under_linear_combination_spectral_sl2_analytic h.toextended_hypotheses_spectral_sl2_analytic_3 Z h1 h2 a, lin μ μ' h1 h2 a⟩, fun tuple_x => ?_, fun c c0 hc => ?_⟩
  · rw [linear_map_algebraic_identities.triple_span_set] at tuple_x
    have := (nine_le_witness K.P.d_minus (by simp)).2.1 _ ((h.K1 n V G Z K _ (linear_map_algebraic_identities.property_closed_under_linear_combination_spectral_sl2_analytic h.toextended_hypotheses_spectral_sl2_analytic_3 Z h2 h1 (-1))).2.2.2.2.2 tuple_x)
    rw [lin μ' μ h2 h1, map_add, map_smul, neg_one_smul, neg_add_eq_zero] at this
    exact this.symm
  · have n0 : (0 : ℝ) ≤ n * c := mul_nonneg (Nat.cast_nonneg n) c0
    have det_invariant_under_unimodular_left_mult : ‖K.a_component μ‖ ≤ n * c := ContinuousLinearMap.opNorm_le_bound _ n0 fun s =>
      (h.quadratic_form_bounds_and_norm_estimates n V G Z K).2.1 s _ _ n0 fun x => by
        obtain ⟨d0, de, -⟩ := (h.germ_at_zero n).2.1 _ (Z.pos x)
        unfold hermitian_norm
        rw [act μ h1]
        exact linear_map_algebraic_identities.exists_root_extending_independent_tuple d0 de n0 (h.polynomial_bound_lie_element n V G (Z.g x) (μ x) c (Z.pos x) (hc x) (K.ι s x))
    have e := ((h.M0 r).2 (self_matrix_representation b (K.a_component μ)) 1).2.2.2.1
    rw [Matrix.mul_one] at e
    rw [e]
    refine (Finset.sum_le_sum (g := fun _ => ((n : ℝ) * c) ^ 2) fun j _ => (implies_nine_le _ _).trans ?_).trans (by simp)
    have e1 : squared_norm_vector (fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j) = 1 := linear_map_algebraic_identities.mod_index j
    rw [e1, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) det_invariant_under_unimodular_left_mult 2

end ideal_saturation_main_theorems.spectral_sl2_analytic
