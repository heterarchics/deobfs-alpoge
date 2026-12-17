import Proofs.manifold_chart_structure
import Proofs.operator_lift_algebra

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem chain_of_seven_hypotheses_implies_conclusion : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → rep_bundle_conditions → endomorphism_bundle_conditions → smooth_partition_and_extension → regularity_conditions → isometry_and_asymptotics → kaelen_structure_axioms := by
  intro L D1 D2 ring_hom_valuation_descend _ compact_form_uniform_bounds quadratic_form_bounds_and_norm_estimates n V _ _ _ G Z K
  obtain ⟨-, r2, real_inequality_convexity, -⟩ := D2 n V G Z
  obtain ⟨t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, -⟩ := ring_hom_valuation_descend n V G Z
  have hs : ∀ x : Z.M, smooth_chart_with_positive_determinant (chartAt (E n) x) := fun x => ((D1 n Z).1 _ (Z.c_prime_is_valid x)).1
  have sum_is_type_fn : ∀ s, locally_smooth_on_charts (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have one_le_I1 : ∀ a, locally_smooth_on_charts (G.bundle_endomorphism_rep a) → K.commutes_with_family (K.lift_operator a) a := fun a h => by
    obtain ⟨ε, e0, b⟩ := operator_lift_algebra.compact_set_of_matrices (f := fun u : Z.M → V => hermitian_norm G Z fun x => a x (u x)) (g := hermitian_norm G Z) (fun _ _ => Real.sqrt_nonneg _) fun x₀ => by
      obtain ⟨A, m, s, k⟩ := local_compact_nhds (chart_target_mem_nhds (E n) x₀)
      obtain ⟨C, C0, hC⟩ := (compact_form_uniform_bounds n V G Z).2 _ A (hs x₀) k s
      obtain ⟨B, hB⟩ := k.exists_bound_of_continuousOn (f := G.bundle_endomorphism_rep a (chartAt (E n) x₀)) fun y w =>
        (((t2 _ (hs x₀) y (s w)).1 a).1 h).continuousAt.continuousWithinAt
      refine ⟨C * (B * C), ?_⟩
      filter_upwards [chart_source_mem_nhds (E n) x₀, ((chartAt (E n) x₀).continuousAt (mem_chart_source _ x₀)).preimage_mem_nhds m] with x w v u
      have h1 := ((hC _ v).1 fun x => a x (u x)).2
      have h2 := ((hC _ v).1 u).1
      rw [(chartAt (E n) x₀).left_inv w] at h1 h2
      rw [((t2 _ (hs x₀) _ (s v)).1 a).2.1 u] at h1
      rw [mul_assoc, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hB _ v) h2) C0.le)
    exact operator_lift_algebra.exists_implies_lifted_exists (operator_lift_algebra.mk (fun s => r2 _ (operator_lift_algebra.ev (fun c y => G.bundle_endomorphism_rep a c y (G.rep (K.ι s) c y)) hs fun c w y m =>
      ⟨operator_lift_algebra.primrec_fst_of_tuple (((t2 c w y m).1 a).1 h) ((real_inequality_convexity _ (sum_is_type_fn s)).2 c w y m).1, ((t2 c w y m).1 a).2.1 _⟩)) fun s s' e => (quadratic_form_bounds_and_norm_estimates n V G Z K).2.1 s s' ε e0 fun x => by rw [e]; exact b _ x)
  have scaled_partial_sum_probabilistic_independence_bounds_2 := symplectic_action_implies_matrix_en (fun _ => G.N) (by simp)
  have antisymmetric_bilinear_form := symplectic_action_implies_matrix_en (fun x => G.L (Z.g x)) (by simp)
  have h_symplectic_matrix := symplectic_action_implies_matrix_en (fun x => G.Λ (Z.g x)) (by simp)
  have linear_factor_bound_expression_positivity : K.commutes_with_family K.P.N fun _ => G.N := one_le_I1 _ scaled_partial_sum_probabilistic_independence_bounds_2
  have sum_selected_in_T : K.commutes_with_family K.P.T fun x => G.T (Z.g x) := operator_lift_algebra.add linear_factor_bound_expression_positivity (operator_lift_algebra.smul I (operator_lift_algebra.sub_2 (one_le_I1 _ antisymmetric_bilinear_form) (one_le_I1 _ h_symplectic_matrix)))
  have h_gaussian_3 : K.commutes_with_family K.P.σ fun x => G.σ (Z.g x) := operator_lift_algebra.combine_functions sum_selected_in_T
  refine ⟨one_le_I1, fun X a h => operator_lift_algebra.floor_div_unique (operator_lift_algebra.exists_implies_lifted_exists ⟨X, h⟩) h, fun u h => ?_, fun y m => ?_, h_gaussian_3, sum_selected_in_T, fun X a f => operator_lift_algebra.eval_analytic_at f, fun s s' => ?_, fun c s w y m => ?_⟩
  · rw [cone_data_transcendence_cone_existence.eval_2, dif_pos ((K.range u).2 h)]
    exact ((K.range u).2 h).choose_spec
  · induction m using Algebra.adjoin_induction with
    | mem y m =>
      rcases m with rfl | rfl | rfl
      exacts [⟨_, scaled_partial_sum_probabilistic_independence_bounds_2, linear_factor_bound_expression_positivity⟩, ⟨_, antisymmetric_bilinear_form, one_le_I1 _ antisymmetric_bilinear_form⟩, ⟨_, h_symplectic_matrix, one_le_I1 _ h_symplectic_matrix⟩]
    | algebraMap r => exact ⟨_, t1 _ (operator_lift_algebra.ev (fun _ _ => r • 1) hs fun c w y m => ⟨contDiffAt_const, by rw [operator_lift_algebra.gate_eval_scalar_mul, (t2 c w y m).2.1]⟩), operator_lift_algebra.const_nat_is_pred r⟩
    | add x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, box_power, box_scalar_multiple⟩ := v
      exact ⟨_, t1 _ (operator_lift_algebra.ev (fun c y => G.bundle_endomorphism_rep a c y + G.bundle_endomorphism_rep b c y) hs fun c w y m => ⟨(((t2 c w y m).1 a).1 a1).add (((t2 c w y m).1 b).1 box_power), operator_lift_algebra.additive_operator_lift_algebra c y⟩), operator_lift_algebra.add a2 box_scalar_multiple⟩
    | mul x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, box_power, box_scalar_multiple⟩ := v
      exact ⟨_, t1 _ (operator_lift_algebra.ev (fun c y => G.bundle_endomorphism_rep a c y * G.bundle_endomorphism_rep b c y) hs fun c w y m =>
        ⟨operator_lift_algebra.mu_smul (((t2 c w y m).1 a).1 a1) (((t2 c w y m).1 b).1 box_power), ((t2 c w y m).1 a).2.2 b⟩), operator_lift_algebra.mul a2 box_scalar_multiple⟩
  · refine (K.inner s _).trans (congrArg _ (funext fun x => ?_))
    rw [h_gaussian_3 s' x]
    exact congrArg (fun v => G.q (K.ι s x) v / _) (DFunLike.congr_fun ((L.A1 _ n (G.T (Z.g x))).2.2.1 (L.dvr_uniformizer_order n V G _ (Z.pos x)).1).2.2.2.2.1 (K.ι s' x))
  · have w' := ((D1 n Z).1 c w).1
    have d : ∀ t, G.rep (K.ι (K.d t)) c y = G.vec_val_eq_is_prop (G.rep (K.ι t) c) y := fun t => by rw [K.d_eq, ((real_inequality_convexity _ (sum_is_type_fn t)).2 c w' y m).2]
    have e : ∀ t, ∀ z ∈ c.target, G.rep (K.ι (K.P.N t)) c z = G.N (G.rep (K.ι t) c z) := fun t z k => by
      rw [funext (linear_factor_bound_expression_positivity t), ((t2 c w' z k).1 fun _ => G.N).2.1, (bound_on_bind_one_pow_height_bound_parameters c w z k).2.2.1]
    refine operator_lift_algebra.pair_of_fin2 c s y (d s) ?_
    rw [e _ y m, d, d]
    exact operator_lift_algebra.Q_to_B (fun j => ((L.field_torsion_bound n V G).2.2.2.2.2.2.1 j).imp id And.left) (((real_inequality_convexity _ (sum_is_type_fn s)).2 c w' y m).1.differentiableAt (by simp))
      (mem_of_superset (c.open_target.mem_nhds m) (e s))

end ideal_saturation_main_theorems.spectral_sl2_analytic
