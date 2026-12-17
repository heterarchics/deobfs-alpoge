import Mathlib
import Proofs.abc_approximation_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_derivative_continuity

open Metric Filter Topology
open scoped Pointwise

noncomputable section

def iterated_derivative_linear_combination_abc_derivative_continuity {N : ℕ} (g : Fin N → ℂ → ℂ) (l : ℕ) (p : ℂ × (Fin N → ℂ)) : ℂ :=
  ∑ j, p.2 j * complex_adjoint_map l (g j) p.1

def partial_sum_of_derivative_norms {N : ℕ} (g : Fin N → ℂ → ℂ) (μ : ℕ) (p : ℂ × (Fin N → ℂ)) : ℝ :=
  ∑ l ∈ Finset.range (μ + 1), ‖iterated_derivative_linear_combination_abc_derivative_continuity g l p‖

theorem linear_combination_differentiable {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (v : Fin N → ℂ) :
    DifferentiableOn ℂ (fun u => ∑ j, v j * g j u) Ω :=
  DifferentiableOn.fun_sum (fun j _ => (hg j).const_mul (v j))

theorem iterated_derivative_linear {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (sym_implies : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (v : Fin N → ℂ) {ζ : ℂ} (hζ : ζ ∈ Ω) :
    complex_adjoint_map l (fun u => ∑ j, v j * g j u) ζ = ∑ j, v j * complex_adjoint_map l (g j) ζ := by
  have hc : ∀ j, ContDiffAt ℂ l (g j) ζ := fun j =>
    ((hg j).contDiffOn sym_implies).contDiffAt (sym_implies.mem_nhds hζ)
  unfold complex_adjoint_map
  rw [iteratedDeriv_fun_sum (fun j _ => contDiffAt_const.mul (hc j))]
  simp only [iteratedDeriv_const_mul (v _) (hc _), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem iterated_derivative_continuous {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (sym_implies : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (j : Fin N) :
    ContinuousOn (fun ζ => complex_adjoint_map l (g j) ζ) Ω := by
  have h := ((hg j).analyticOnNhd sym_implies).iterated_deriv l
  simp only [complex_adjoint_map, iteratedDeriv_eq_iterate, smul_eq_mul]
  exact continuousOn_const.mul h.continuousOn

theorem derivative_combination_continuous {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (sym_implies : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) :
    ContinuousOn (iterated_derivative_linear_combination_abc_derivative_continuity g l) (Ω ×ˢ Set.univ) := by
  unfold iterated_derivative_linear_combination_abc_derivative_continuity
  apply continuousOn_finsetSum
  intro j _
  refine ((continuous_apply j).comp continuous_snd).continuousOn.mul ?_
  exact (iterated_derivative_continuous g Ω sym_implies hg l j).comp continuousOn_fst (fun p hp => hp.1)

theorem continuity_of_derivative_tuple {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (sym_implies : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (μ : ℕ) :
    ContinuousOn (partial_sum_of_derivative_norms g μ) (Ω ×ˢ Set.univ) := by
  unfold partial_sum_of_derivative_norms
  apply continuousOn_finsetSum
  intro l _
  exact (derivative_combination_continuous g Ω sym_implies hg l).norm

theorem nonvanishing_derivative_exists {f : ℂ → ℂ} {Ω : Set ℂ} (sym_implies : IsOpen Ω) (hc : IsConnected Ω)
    (hf : DifferentiableOn ℂ f Ω) (kernel_nonzero : ∃ u ∈ Ω, f u ≠ 0) {ζ : ℂ} {r : ℝ}
    (hb : ball ζ r ⊆ Ω) (hr : 0 < r) : ∃ l, complex_adjoint_map l f ζ ≠ 0 := by
  by_contra h
  push_neg at h
  have hd : ∀ n, iteratedDeriv n f ζ = 0 := by
    intro n
    have h1 := h n
    unfold complex_adjoint_map at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)))
    · exact h2
  have hz : ∀ z ∈ ball ζ r, f z = 0 := by
    intro z hz
    rw [← Complex.taylorSeries_eq_on_ball' hz (hf.mono hb)]
    simp [hd]
  have aeval_homogeneous_scaling_independence_valuation : f =ᶠ[𝓝 ζ] 0 := by
    filter_upwards [ball_mem_nhds ζ hr] with z hz' using hz z hz'
  have h0 := (hf.analyticOnNhd sym_implies).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc.isPreconnected (hb (mem_ball_self hr)) aeval_homogeneous_scaling_independence_valuation
  obtain ⟨u, hu, hfu⟩ := kernel_nonzero
  exact hfu (h0 hu)

theorem index_type_constructor {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (sym_implies : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (S : Set (Fin N → ℂ)) (hS : IsCompact S)
    (hSn : ∀ v ∈ S, ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) :
    ∃ (μ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ ζ ∈ K, ∀ v ∈ S, ∃ l ≤ μ, δ ≤ ‖iterated_derivative_linear_combination_abc_derivative_continuity g l (ζ, v)‖ := by
  have tsupport_subset_x : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let O : ℕ → Set (ℂ × (Fin N → ℂ)) := fun μ => (Ω ×ˢ Set.univ) ∩ partial_sum_of_derivative_norms g μ ⁻¹' Set.Ioi 0
  have hO : ∀ μ, IsOpen (O μ) := fun μ =>
    (continuity_of_derivative_tuple g Ω sym_implies hg μ).isOpen_inter_preimage (sym_implies.prod isOpen_univ) isOpen_Ioi
  have hmono : Monotone O := by
    intro a b hab p hp
    refine ⟨hp.1, ?_⟩
    have h1 : partial_sum_of_derivative_norms g a p ≤ partial_sum_of_derivative_norms g b p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun _ _ _ => norm_nonneg _)
    exact lt_of_lt_of_le hp.2 h1
  have hcov : K ×ˢ S ⊆ ⋃ μ, O μ := by
    rintro ⟨ζ, v⟩ ⟨hζ, ratio_le_sum_cross⟩
    obtain ⟨l, hl⟩ := nonvanishing_derivative_exists sym_implies hc (linear_combination_differentiable g Ω hg v) (hSn v ratio_le_sum_cross) (hb ζ hζ)
      (by linarith)
    rw [iterated_derivative_linear g Ω sym_implies hg l v (tsupport_subset_x hζ)] at hl
    refine Set.mem_iUnion.2 ⟨l, ⟨tsupport_subset_x hζ, trivial⟩, ?_⟩
    show 0 < partial_sum_of_derivative_norms g l (ζ, v)
    have h2 : 0 < ‖iterated_derivative_linear_combination_abc_derivative_continuity g l (ζ, v)‖ := norm_pos_iff.2 hl
    exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun l' => ‖iterated_derivative_linear_combination_abc_derivative_continuity g l' (ζ, v)‖)
      (fun _ _ => norm_nonneg _) (Finset.self_mem_range_succ l))
  obtain ⟨μ, hμ⟩ := (hK.prod hS).elim_directed_cover O hO hcov hmono.directed_le
  rcases (K ×ˢ S).eq_empty_or_nonempty with he | kernel_nonzero
  · refine ⟨μ, 1, one_pos, fun ζ hζ v ratio_le_sum_cross => ?_⟩
    have h3 : (ζ, v) ∈ K ×ˢ S := Set.mk_mem_prod hζ ratio_le_sum_cross
    rw [he] at h3
    exact absurd h3 (Set.notMem_empty _)
  obtain ⟨p0, hp0, exists_orthogonal_nilpotent_element⟩ := (hK.prod hS).exists_isMinOn kernel_nonzero
    ((continuity_of_derivative_tuple g Ω sym_implies hg μ).mono (Set.prod_mono tsupport_subset_x (Set.subset_univ _)))
  have hpos : 0 < partial_sum_of_derivative_norms g μ p0 := (hμ hp0).2
  refine ⟨μ, partial_sum_of_derivative_norms g μ p0 / (μ + 1), by positivity, fun ζ hζ v ratio_le_sum_cross => ?_⟩
  by_contra hcon
  push_neg at hcon
  have h1 : partial_sum_of_derivative_norms g μ (ζ, v) < partial_sum_of_derivative_norms g μ p0 := by
    calc partial_sum_of_derivative_norms g μ (ζ, v) = ∑ l ∈ Finset.range (μ + 1), ‖iterated_derivative_linear_combination_abc_derivative_continuity g l (ζ, v)‖ := rfl
      _ < ∑ _l ∈ Finset.range (μ + 1), partial_sum_of_derivative_norms g μ p0 / (μ + 1) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩
            (fun l hl => hcon l (by simp at hl; omega))
      _ = partial_sum_of_derivative_norms g μ p0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
  exact absurd (isMinOn_iff.1 exists_orthogonal_nilpotent_element _ (Set.mk_mem_prod hζ ratio_le_sum_cross)) (not_le.2 h1)

theorem derivative_tuple_upper_bound {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ ∈ K, ∀ t ∈ closedBall ζ ρ, ∀ v : Fin N → ℂ,
      ‖∑ j, v j * g j t‖ ≤ ‖v‖ * B := by
  have hK' : IsCompact (K + closedBall (0 : ℂ) ρ) := hK.add (isCompact_closedBall 0 ρ)
  have closed_ball_subset_omega : K + closedBall (0 : ℂ) ρ ⊆ Ω := by
    rintro _ ⟨ζ, hζ, w, hw, rfl⟩
    apply hb ζ hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [mem_closedBall, dist_zero_right] at hw
    linarith
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (f := fun x => ∑ j, ‖g j x‖)
    (continuousOn_finsetSum _ (fun j _ => ((hg j).continuousOn.mono closed_ball_subset_omega).norm))
  refine ⟨max C 0, le_max_right _ _, fun ζ hζ t ht v => ?_⟩
  have weighted_sum_bound_sieve_approximation_implications : t ∈ K + closedBall (0 : ℂ) ρ := by
    refine ⟨ζ, hζ, t - ζ, ?_, by ring⟩
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact ht
  have h1 := hC t weighted_sum_bound_sieve_approximation_implications
  rw [Real.norm_eq_abs] at h1
  calc ‖∑ j, v j * g j t‖ ≤ ∑ j, ‖v j * g j t‖ := norm_sum_le _ _
    _ = ∑ j, ‖v j‖ * ‖g j t‖ := by simp only [norm_mul]
    _ ≤ ∑ j, ‖v‖ * ‖g j t‖ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (norm_nonneg _))
    _ = ‖v‖ * ∑ j, ‖g j t‖ := by rw [Finset.mul_sum]
    _ ≤ ‖v‖ * max C 0 := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (h1.trans (le_max_left _ _))) (norm_nonneg _)

theorem submodule_derivative_comparison {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (sym_implies : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (rho_cont_diff : ρ ≤ 1) (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (C : Submodule ℂ (Fin N → ℂ))
    (hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0) :
    ∃ (μ : ℕ) (κ : ℝ), 1 ≤ κ ∧ ∀ c ∈ C, c ≠ 0 → ∀ ζ ∈ K, ∃ l ≤ μ,
      complex_adjoint_map l (fun u => ∑ j, c j * g j u) ζ ≠ 0 ∧
      (∀ t ∈ closedBall ζ ρ,
        ‖∑ j, c j * g j t‖ ≤ κ * ‖complex_adjoint_map l (fun u => ∑ j, c j * g j u) ζ‖ * ρ ^ l) ∧
      ‖c‖ ≤ κ * ‖complex_adjoint_map l (fun u => ∑ j, c j * g j u) ζ‖ := by
  have tsupport_subset_x : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  have hS : IsCompact (sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ))) :=
    (isCompact_sphere 0 1).inter_right C.closed_of_finiteDimensional
  have hSn : ∀ v ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)),
      ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0 := by
    rintro v ⟨hv1, global_presentation_existence_conjecture_trivial⟩
    refine hC v global_presentation_existence_conjecture_trivial ?_
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨μ, δ, hδ, hμ⟩ := index_type_constructor g Ω K ρ sym_implies hc hg hK hρ hb _ hS hSn
  obtain ⟨B, hB0, hB⟩ := derivative_tuple_upper_bound g Ω K ρ hg hK hρ hb
  have h_rho_pow_pos : 0 < ρ ^ μ := pow_pos hρ μ
  have from_membership : 0 ≤ 1 / δ := by positivity
  have transfer_prop_a : 0 ≤ B / (δ * ρ ^ μ) := by positivity
  refine ⟨μ, 1 + 1 / δ + B / (δ * ρ ^ μ), by linarith, ?_⟩
  intro c h_witness_99 hc0 ζ hζ
  have is_homogeneous_5 : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have h_norm_ne_zero_4 : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast is_homogeneous_5.ne'
  obtain ⟨c', hc'⟩ : ∃ c' : Fin N → ℂ, c' = ((‖c‖ : ℝ) : ℂ)⁻¹ • c := ⟨_, rfl⟩
  have h_c_prime_in_sphere : c' ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)) := by
    refine ⟨?_, hc' ▸ C.smul_mem _ h_witness_99⟩
    rw [mem_sphere_zero_iff_norm, hc', norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos is_homogeneous_5]
    field_simp
  have h_sum_bound_19 : c = ((‖c‖ : ℝ) : ℂ) • c' := by rw [hc', smul_inv_smul₀ h_norm_ne_zero_4]
  obtain ⟨l, twelve_sum_le_mu, hl⟩ := hμ ζ hζ c' h_c_prime_in_sphere
  have intertwining_structured_decomposition_partition_2 : complex_adjoint_map l (fun u => ∑ j, c j * g j u) ζ =
      ((‖c‖ : ℝ) : ℂ) * ∑ j, c' j * complex_adjoint_map l (g j) ζ := by
    rw [iterated_derivative_linear g Ω sym_implies hg l c (tsupport_subset_x hζ)]
    conv_lhs => rw [h_sum_bound_19]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hnorm : ‖complex_adjoint_map l (fun u => ∑ j, c j * g j u) ζ‖ = ‖c‖ * ‖iterated_derivative_linear_combination_abc_derivative_continuity g l (ζ, c')‖ := by
    rw [intertwining_structured_decomposition_partition_2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos is_homogeneous_5]
    rfl
  have ha : 0 < ‖iterated_derivative_linear_combination_abc_derivative_continuity g l (ζ, c')‖ := lt_of_lt_of_le hδ hl
  refine ⟨l, twelve_sum_le_mu, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hnorm
    have : 0 < ‖c‖ * ‖iterated_derivative_linear_combination_abc_derivative_continuity g l (ζ, c')‖ := mul_pos is_homogeneous_5 ha
    linarith
  · intro t ht
    have h1 := hB ζ hζ t ht c
    rw [hnorm]
    have rho_witness : ρ ^ μ ≤ ρ ^ l := pow_le_pow_of_le_one hρ.le rho_cont_diff twelve_sum_le_mu
    have h_orthogonal_7 : B / (δ * ρ ^ μ) ≤ 1 + 1 / δ + B / (δ * ρ ^ μ) := by linarith
    have h2 : B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ = ‖c‖ * B := by
      field_simp
    calc ‖∑ j, c j * g j t‖ ≤ ‖c‖ * B := h1
      _ = B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ := h2.symm
      _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * (‖c‖ * ‖iterated_derivative_linear_combination_abc_derivative_continuity g l (ζ, c')‖) * ρ ^ l := by
          apply mul_le_mul _ rho_witness h_rho_pow_pos.le (by positivity)
          exact mul_le_mul h_orthogonal_7 (mul_le_mul_of_nonneg_left hl is_homogeneous_5.le) (by positivity)
            (by linarith)
  · rw [hnorm]
    have h3 : 1 ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖iterated_derivative_linear_combination_abc_derivative_continuity g l (ζ, c')‖ := by
      calc (1 : ℝ) = 1 / δ * δ := by field_simp
        _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖iterated_derivative_linear_combination_abc_derivative_continuity g l (ζ, c')‖ :=
            mul_le_mul (by linarith) hl hδ.le (by linarith)
    nlinarith

end

end abc_analytic_foundation.A.abc_derivative_continuity

namespace abc_analytic_foundation.A

open Metric Filter Topology

theorem uniform_nonvanishing_bound_abc_approximation_bounds_3 : uniform_nonvanishing_bound_abc_approximation_bounds_2 := by
  intro N g Ω K ρ sym_implies hc hg hK hρ rho_cont_diff hb
  have tsupport_subset_x : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let T : (Fin N → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun v u => ∑ j, v j * g j u
      map_add' := fun v w => by
        funext u
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  obtain ⟨C, h_lex_group_def⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  have hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c h_witness_99 hc0
    by_contra h
    push_neg at h
    have existence_of_differentiable_determinant_function : c ∈ LinearMap.ker T := LinearMap.mem_ker.2 (funext fun u => h u.1 u.2)
    have h5 : c ∈ LinearMap.ker T ⊓ C := ⟨existence_of_differentiable_determinant_function, h_witness_99⟩
    rw [h_lex_group_def.inf_eq_bot, Submodule.mem_bot] at h5
    exact hc0 h5
  obtain ⟨μ, κ, hκ, log_bound⟩ := abc_derivative_continuity.submodule_derivative_comparison g Ω K ρ sym_implies hc hg hK hρ rho_cont_diff hb C hC
  refine ⟨μ, κ, fun v ratio_le_sum_cross ζ hζ => ?_⟩
  obtain ⟨w, hw, c, h_witness_99, hwc⟩ : ∃ w ∈ LinearMap.ker T, ∃ c ∈ C, w + c = v :=
    Submodule.mem_sup.1 (by rw [h_lex_group_def.sup_eq_top]; exact Submodule.mem_top)
  have hfw : ∀ u ∈ Ω, ∑ j, w j * g j u = 0 := fun u hu =>
    congrFun (LinearMap.mem_ker.1 hw) ⟨u, hu⟩
  have heq : ∀ u ∈ Ω, ∑ j, v j * g j u = ∑ j, c j * g j u := by
    intro u hu
    rw [← hwc]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hfw u hu, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu, kernel_nonzero⟩ := ratio_le_sum_cross
    apply kernel_nonzero
    rw [heq u hu]
    simp
  obtain ⟨l, twelve_sum_le_mu, kernel_nonzero, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, -⟩ := log_bound c h_witness_99 hc0 ζ hζ
  have aeval_homogeneous_scaling_independence_valuation : (fun u => ∑ j, v j * g j u) =ᶠ[𝓝 ζ] (fun u => ∑ j, c j * g j u) := by
    filter_upwards [sym_implies.mem_nhds (tsupport_subset_x hζ)] with u hu using heq u hu
  have h_a_eq_theta_plus_one : complex_adjoint_map l (fun u => ∑ j, v j * g j u) ζ = complex_adjoint_map l (fun u => ∑ j, c j * g j u) ζ := by
    unfold complex_adjoint_map
    rw [aeval_homogeneous_scaling_independence_valuation.iteratedDeriv_eq l]
  refine ⟨hκ, (abc_derivative_continuity.linear_combination_differentiable g Ω hg v).mono (hb ζ hζ), l, twelve_sum_le_mu, h_a_eq_theta_plus_one ▸ kernel_nonzero, fun t ht => ?_⟩
  show ‖∑ j, v j * g j t‖ ≤ _
  rw [h_a_eq_theta_plus_one, heq t (hb ζ hζ (closedBall_subset_ball (by linarith) ht))]
  exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure t ht

theorem linear_independent_coefficient_bound_corollary : linear_map_preserves_structures := by
  intro N g Ω K ρ sym_implies hc hg hK hρ rho_cont_diff hb hli
  have hC : ∀ c ∈ (⊤ : Submodule ℂ (Fin N → ℂ)), c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c _ hc0
    by_contra h
    push_neg at h
    apply hc0
    have reduction_coordinate_height_dichotomy := Fintype.linearIndependent_iff.1 hli c (by
      funext u
      rw [Finset.sum_apply]
      simpa using h u u.2)
    funext j
    exact reduction_coordinate_height_dichotomy j
  obtain ⟨μ, κ, hκ, log_bound⟩ := abc_derivative_continuity.submodule_derivative_comparison g Ω K ρ sym_implies hc hg hK hρ rho_cont_diff hb ⊤ hC
  refine ⟨μ, κ, fun v ζ hζ => ?_⟩
  by_cases ratio_le_sum_cross : v = 0
  · refine ⟨fun h => absurd ratio_le_sum_cross h, 0, Nat.zero_le _, ?_⟩
    rw [ratio_le_sum_cross, norm_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  · obtain ⟨l, twelve_sum_le_mu, kernel_nonzero, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hn⟩ := log_bound v Submodule.mem_top ratio_le_sum_cross ζ hζ
    exact ⟨fun _ => ⟨hκ, (abc_derivative_continuity.linear_combination_differentiable g Ω hg v).mono (hb ζ hζ), l, twelve_sum_le_mu, kernel_nonzero, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩,
      l, twelve_sum_le_mu, hn⟩

end abc_analytic_foundation.A
