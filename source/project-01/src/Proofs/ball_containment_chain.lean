import Proofs.irreducibility_framework
import Proofs.tangent_space_analytic_deriv
import Proofs.analytic_continuity_wronskian
import Proofs.lintegral_norm_bounds
import Proofs.analytic_determinant_homogeneity
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology derivation_frame_existence MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ideal_saturation_main_theorems
open tangent_space_analytic_derivative integral_bounds_and_locally_constant

theorem pi_adic_spanning_module : auxiliary_data_spectral_sl2_analytic → field_generation_and_discriminant_condition → derivation_extension_property_ideal_saturation_main_theorems → triviality_implies_triviality → preconnected_nonvanishing_set → measure_comparison_inequality → bounded_height_number_field_conditions := by
  intro _ pointwise_eq_of_set_family sl co h_char_coeff sum_is_type_fn k E _ _ _ _ p m A₀ τ δ₀ δ₁ y hb hr hδ c
  obtain ⟨B₁, c₁, symmetry_condition, hs⟩ := pointwise_eq_of_set_family k E p m A₀ τ δ₀ δ₁ y hb hr hδ
  obtain ⟨C, hC⟩ := sum_is_type_fn p
  refine ⟨(c₁ + c) * (2 * p) + 2, ?_⟩
  rintro Δ A h δ σ J J' _ _ u u' θ ϑ ν G G' P B₀ delta_ne_zero hA shift_deriv S ⟨B', c', hsup⟩ ⟨M, hM⟩ anticommuting_kernel_product
  refine ⟨(1 + p) * (|C| * M * (B₁ * (1 + |B₀| * 2 ^ c)) ^ (2 * p) * 2 ^ ((c₁ + c) * (2 * p) + 2)), fun φ => ?_⟩
  obtain ⟨R, modular_e6⟩ : ∃ R, R = 1 + ‖fun i => φ (Subalgebra.inclusion h (y i))‖ := ⟨_, rfl⟩
  have good_pair_condition_algebraic_independence_heights_3 : 1 ≤ R := modular_e6 ▸ le_add_of_nonneg_right (norm_nonneg _)
  have sign_stabilization_ackermann_bounds : ∀ i, ‖φ (Subalgebra.inclusion h (y i))‖ ≤ R := fun i => modular_e6 ▸
    (norm_le_pi_norm (fun i => φ (Subalgebra.inclusion h (y i))) i).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨Φ₀, s₀, e₀, n₀⟩ := hs (φ.comp (Subalgebra.inclusion h)) R good_pair_condition_algebraic_independence_heights_3 sign_stabilization_ackermann_bounds
  obtain ⟨un, Φ, s₁, e₁⟩ := (sl k E p m A₀ τ δ₀ δ₁ y hb hr hδ _ Φ₀ s₀).2 Δ A h delta_ne_zero hA
  obtain ⟨poly_f, r1, r2⟩ := nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz (B₀ := B₀) c₁ c symmetry_condition good_pair_condition_algebraic_independence_heights_3
  have d0 : aeval (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) Δ ≠ 0 := (un φ φ).1
  generalize (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) = w₀ at s₀ e₀ n₀ s₁ e₁ d0
  have h_deficiency_eq : ∀ w : Fin p → ℂ, eval w (map (algebraMap k ℂ) Δ) = aeval w Δ := fun w => eval_map _ w Δ
  obtain ⟨V, eval_at_point_derivation_wronskian_galois_invariance⟩ : ∃ V, V = {w ∈ Metric.ball w₀ (B₁ * (1 + |B₀| * 2 ^ c) * R ^ (c₁ + c))⁻¹ |
    eval w (map (algebraMap k ℂ) Δ) ≠ 0} := ⟨_, rfl⟩
  have O_leq_V_subring : IsOpen V := eval_at_point_derivation_wronskian_galois_invariance ▸ Metric.isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have sub : ∀ w ∈ V, w ∈ Metric.ball w₀ (B₁ * R ^ c₁)⁻¹ ∧ aeval w Δ ≠ 0 := fun w a => by
    rw [eval_at_point_derivation_wronskian_galois_invariance] at a
    exact ⟨Metric.ball_subset_ball r1 a.1, h_deficiency_eq w ▸ a.2⟩
  have m₀ : w₀ ∈ V := eval_at_point_derivation_wronskian_galois_invariance ▸ ⟨Metric.mem_ball_self poly_f, (h_deficiency_eq w₀).symm ▸ d0⟩
  have sV : valid_local_branch (fun i => Subalgebra.inclusion h (τ i)) V Φ :=
    ⟨O_leq_V_subring, fun a => (s₁.2.1 a).mono sub, fun w a => s₁.2.2 w (sub w a)⟩
  have h_phi_compat : Φ w₀ = φ := (un _ _).2 ((e₁ w₀ (sub _ m₀).1 d0).trans e₀)
  have lo : ∀ w ∈ V, R / 2 ≤ 1 + ∑ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ^ 2 ∧
      ∀ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ≤ 2 * R := fun w a => modular_e6 ▸ low fun i => by
    have t := n₀ w (sub w a).1 i
    rw [← e₁ w (sub w a).1 (sub w a).2] at t
    exact t
  obtain ⟨embed_real_vector, e'⟩ := analytic_derivative_identity (p := p) co S O_leq_V_subring sV.2.1
  have e : ∀ w ∈ V, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), iterate_system ϑ (fun w => span_2 (Φ w : A →+* ℂ) G')
      (fun w => P.span_2 (Φ w : A →+* ℂ)) w v = iterate_bounded_function_transfer ϑ δ G' P (Φ w) v := fun w a j v =>
    e' δ w j v v fun i x => shift_deriv V Φ sV w a x (v i)
  have h1 := hC (fun w => ‖iterate_bounded_function_transfer ϑ δ G' P (Φ w) ![]‖ ^ 2) w₀ _ _
    (ν (span_2 (Φ w₀ : A →+* ℂ) G') (P.span_2 (Φ w₀ : A →+* ℂ)) * (B' * (2 * R) ^ c') ^ 2) _ poly_f r2 ((h_deficiency_eq w₀).symm ▸ d0) fun w a b => by
      have complement_wrt_subalgebra_sup : w ∈ V := eval_at_point_derivation_wronskian_galois_invariance ▸ ⟨a, b⟩
      have n0 := norm_pos_iff.2 (tangent_space_analytic_derivative.map_ne_zero_2 co S δ (Φ w))
      refine ⟨?_, by positivity, ?_, fun z => ?_⟩
      · obtain ⟨n, T, bound_card_product_function_space, -, c_prime_is_valid⟩ := S.iter.c_prime_is_valid p _ _ _ _ embed_real_vector w complement_wrt_subalgebra_sup
        obtain ⟨η, h_eta, eη⟩ := c_prime_is_valid 0 ![]
        refine ((count_ones bound_card_product_function_space h_eta.continuousAt).pow 2).congr ?_
        filter_upwards [eη, O_leq_V_subring.mem_nhds complement_wrt_subalgebra_sup] with w' a b
        exact congrArg (fun t => ‖t‖ ^ 2) (a.symm.trans (e w' b _ _))
      · rw [← e w complement_wrt_subalgebra_sup, up_composition_law (f := fun w => ν (span_2 (Φ w : A →+* ℂ) G') (P.span_2 (Φ w : A →+* ℂ))) (eval_at_point_derivation_wronskian_galois_invariance ▸ h_char_coeff p w₀ _ _)
          (S.iter.const p _ _ _ _ embed_real_vector) m₀ complement_wrt_subalgebra_sup]
        refine S.iter.sup p _ _ _ _ embed_real_vector w complement_wrt_subalgebra_sup _ fun x max_valuation β h0 t ht => ?_
        have o := (gen_specialization_iff G' _ x).2 max_valuation
        have k_nonneg_2 : eval₂ (Φ w : A →+* ℂ) x (P.h β) ≠ 0 := eval_map (Φ w : A →+* ℂ) x (P.h β) ▸ h0
        simp only [eval_compose_ring_hom_id_eq_eval] at ht
        have q := hsup (Φ w) (2 * R) (by linarith) (lo w complement_wrt_subalgebra_sup).2 x o β k_nonneg_2 t fun i =>
          ⟨fun a => (gen_comp_subset (((S.patch.matrix_factorization_consequence ℂ _ x o).2 β k_nonneg_2).1 i) _).1 ((ht i).1 a), (ht i).2⟩
        simpa only [algebraic_patch_data.span_2, eval_map] using q
      · have phi_preserves_sum_condition : ∀ᶠ s : ℂ in 𝓝 0, w + s • z ∈ V :=
          (by fun_prop : ContinuousAt (fun s : ℂ => w + s • z) 0).eventually_mem (O_leq_V_subring.mem_nhds (by simpa using complement_wrt_subalgebra_sup))
        refine integral_bounds_and_locally_constant.sup_2 (S.iter.first p _ _ _ _ embed_real_vector w complement_wrt_subalgebra_sup (e w complement_wrt_subalgebra_sup _ _ ▸ tangent_space_analytic_derivative.map_ne_zero_2 co S δ (Φ w)) z)
          (phi_preserves_sum_condition.mono fun s a => by rw [e _ a]) (neg_le_neg ?_)
        rw [e w complement_wrt_subalgebra_sup, e w complement_wrt_subalgebra_sup, div_le_iff₀ (by positivity), ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (anticommuting_kernel_product (Φ w) (2 * R) z (by linarith) (lo w complement_wrt_subalgebra_sup).2) 2
  rw [← eval_at_point_derivation_wronskian_galois_invariance, h_phi_compat] at h1
  refine le_of_le_default (sq_nonneg _) (by positivity) good_pair_condition_algebraic_independence_heights_3 h1 ?_ ?_
  · obtain ⟨D, x, β, hD, hm⟩ := S.iter.mass p _ _ _ _ embed_real_vector ((S.ne φ).elim fun _ h => h.elim fun β _ => ⟨β⟩)
    refine le_trans ?_ (hM V Φ D x β sV fun i => ⟨(hD i).1, fun z a => ?_⟩)
    swap
    · obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := (hD i).2 z a
      exact ⟨a1, a2, eval_map (Φ z.1 : A →+* ℂ) (x i z) (P.h (β i)) ▸ a3, a_le_t_minus_invR_times_J_with_Q.mono fun _ b => (gen_specialization_iff G' _ _).2 b, iterated_double_bound_ackermann_five⟩
    have t := lintegral_sum_tsum_interchange D (fun i z => ‖(P.span_2 (Φ z.1 : A →+* ℂ)).eval_2 (RingHom.id ℂ) (β i) (x i z)
      fun a => fderiv ℂ (x i) z (0, Pi.single a 1)‖ₑ ^ 2) (fun i => (hD i).1) fun i z a => by
        obtain ⟨a1, a2, a3, -⟩ := (hD i).2 z a
        have b := (((ideal_saturation_main_theorems.spectral_sl2_analytic.analytic_homogeneity_implies_opaque_condition σ J J' p _ _ _ _ embed_real_vector z.1 a1 (x i z) (β i)).2.2 a3).2
          fun a => fderiv ℂ (x i) z (0, Pi.single a 1)).continuousAt
        have b' : ContinuousAt (fun z => ((x i z, z.1), fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) z :=
          (a2.continuousAt.prodMk continuousAt_fst).prodMk (continuousAt_pi.2 fun a =>
            a2.fderiv.continuousAt.clm_apply continuousAt_const)
        exact ((ENNReal.continuous_pow 2).continuousAt.comp (ContinuousAt.comp (f := fun z => ((x i z, z.1),
          fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) b b').enorm).continuousWithinAt
    refine (mul_le_mul_left (((setLIntegral_mono' O_leq_V_subring.measurableSet fun w a => e w a _ _ ▸ hm w a).trans
      (setLIntegral_le_lintegral _ _)).trans_eq t) _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hD i).1 fun z a => ?_
    rw [comp_gen_ring_hom_compatibility_3]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (lo _ ((hD i).2 z a).1).1 _)) _
  · have t : ∑ i, ‖φ (Subalgebra.inclusion h (τ i))‖ ^ 2 ≤ ∑ _i : Fin p, R ^ 2 := Finset.sum_le_sum fun i _ => by
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      rw [← (Subtype.ext hl : y l = τ i)]
      exact pow_le_pow_left₀ (norm_nonneg _) (sign_stabilization_ackermann_bounds l) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
    nlinarith [one_le_pow₀ (n := 2) good_pair_condition_algebraic_independence_heights_3]

end ideal_saturation_main_theorems
