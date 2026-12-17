module
public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem matrix_eval_scale_invariance {M N : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : derivation_rank_kernel_structure g M) (c' : derivation_rank_kernel_structure g N)
    (h1 : ∀ j, ((c'.1 j : ℕ) : ℂ) / N = ((c.1 j : ℕ) : ℂ) / M)
    (h2 : ∀ j, ((c'.2 j : ℕ) : ℂ) / N = ((c.2 j : ℕ) : ℂ) / M) :
    theta_series_zero_linear_term N τ c' = theta_series_zero_linear_term M τ c := by
  unfold theta_series_zero_linear_term theta_series_with_shift_gaussian_theta_transformations_3
  simp only [h1, h2]

private theorem exists_even_scale_embedding (g M : ℕ) : ∃ N, 2 ∣ N ∧ 0 < N ∧
    ∃ ι : derivation_rank_kernel_structure g M → derivation_rank_kernel_structure g N, Function.Injective ι ∧
      ∀ τ c, theta_series_zero_linear_term N τ (ι c) = theta_series_zero_linear_term M τ c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨2, dvd_refl 2, two_pos, fun c => (fun j => (c.1 j).elim0, fun j => (c.1 j).elim0),
      fun c c' _ => Prod.ext (funext fun j => (c.1 j).elim0) (funext fun j => (c.1 j).elim0),
      fun τ c => matrix_eval_scale_invariance τ c _ (fun j => (c.1 j).elim0) (fun j => (c.1 j).elim0)⟩
  · refine ⟨2 * M, dvd_mul_right 2 M, by omega,
      fun c => (fun j => ⟨2 * c.1 j, by have := (c.1 j).isLt; omega⟩,
        fun j => ⟨2 * c.2 j, by have := (c.2 j).isLt; omega⟩), ?_, ?_⟩
    · intro c c' h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
      · have := congrArg Fin.val (congrFun h.1 j); simp only at this; omega
      · have := congrArg Fin.val (congrFun h.2 j); simp only at this; omega
    · intro τ c
      have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      refine matrix_eval_scale_invariance τ c _ (fun j => ?_) (fun j => ?_) <;>
      · simp only
        push_cast
        field_simp

private theorem weight_map_domain_formula {σ τ : Type} (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ)
    (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  | single i k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

private theorem rename_preserves_weighted_homogeneity_graded_kernel_cone_2 {σ τ : Type} {w : σ → ℕ} {w' : τ → ℕ}
    (f : σ → τ) (hw : ∀ i, w' (f i) = w i) {φ : MvPolynomial σ ℂ} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weight_map_domain_formula w w' f hw, hφ (mem_support_iff.1 hd)]

private theorem frame_eval_scale_invariance {M N : ℕ} (ι : derivation_rank_kernel_structure g M → derivation_rank_kernel_structure g N)
    (hι : ∀ τ c, theta_series_zero_linear_term N τ (ι c) = theta_series_zero_linear_term M τ c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) :
    extended_frame_determinant N τ (ι ∘ f) = extended_frame_determinant M τ f := by
  unfold extended_frame_determinant theta_derivative_in_modular_direction
  simp only [Function.comp_apply, hι]

private def substitution_endomorphism_gaussian_theta_transformations {N : ℕ} (σ : derivation_rank_kernel_structure g N ≃ derivation_rank_kernel_structure g N)
    (ζ : derivation_rank_kernel_structure g N → ℂ) :
    MvPolynomial (derivation_rank_kernel_structure g N ⊕ Frame g N) ℂ →ₐ[ℂ]
      MvPolynomial (derivation_rank_kernel_structure g N ⊕ Frame g N) ℂ :=
  bind₁ (Sum.elim (fun c => C (ζ c) * X (Sum.inl (σ c)))
    (fun f => C (∏ s, ζ (f s)) * X (Sum.inr (fun s => σ (f s)))))

private theorem aeval_substitution_commutes_gaussian_theta_transformations {N : ℕ} (σ : derivation_rank_kernel_structure g N ≃ derivation_rank_kernel_structure g N)
    (ζ : derivation_rank_kernel_structure g N → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (derivation_rank_kernel_structure g N ⊕ Frame g N) ℂ) :
    aeval (combined_theta_on_sum_type N τ) (substitution_endomorphism_gaussian_theta_transformations σ ζ G) =
      aeval (Sum.elim (fun c => ζ c * theta_series_zero_linear_term N τ (σ c))
        (fun f => (∏ s, ζ (f s)) * extended_frame_determinant N τ (fun s => σ (f s)))) G := by
  unfold substitution_endomorphism_gaussian_theta_transformations
  rw [aeval_bind₁]
  refine congrArg (fun v => aeval v G) (funext fun x => ?_)
  rcases x with c | f <;> simp [combined_theta_on_sum_type]

private theorem linear_independence_degree_bound (hF : fourier_approximation_existence_gaussian_theta_transformations_3) (hC : psd_matrix_counting_bound)
    (hV : vanishing_via_approximation_with_frames) (g N : ℕ) (hN2 : 2 ∣ N) (hN : 0 < N) :
    ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ {ι : Type} [Fintype ι]
      (G : ι → MvPolynomial (derivation_rank_kernel_structure g N ⊕ Frame g N) ℂ),
      (∀ i, (G i).IsWeightedHomogeneous (multiplicity_on_sum_type g N) k) →
      LinearIndependent ℂ (fun i (τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_imag τ}) =>
        aeval (combined_theta_on_sum_type N τ.1) (G i)) →
      (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  obtain ⟨L, hL, Φ, h_phi_prop_2, h_second_comp, -, -⟩ := hF g N hN
  obtain ⟨ρ, hρ⟩ := hV g N hN2 hN L hL
  obtain ⟨integral_valuation_lift, h_divisibility_3⟩ := hC g
  have : NeZero (8 * N ^ 2) := ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ hN.ne')⟩
  have : Fintype (rootsOfUnity (8 * N ^ 2) ℂ) := Fintype.ofFinite _
  let Y : ℝ := max 0 ρ
  have hY : 0 ≤ Y := le_max_left _ _
  let R : ℝ := Fintype.card (Equiv.Perm (derivation_rank_kernel_structure g N) ×
    (derivation_rank_kernel_structure g N → rootsOfUnity (8 * N ^ 2) ℂ))
  refine ⟨R * (|integral_valuation_lift| * Y + 1) ^ (g * (g + 1) / 2), ?_⟩
  intro k hk ι _ G hG hli
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨S, hS, h_encard_le_card⟩ := h_divisibility_3 (k * Y) (by positivity)
  let sub : (Equiv.Perm (derivation_rank_kernel_structure g N) ×
      (derivation_rank_kernel_structure g N → rootsOfUnity (8 * N ^ 2) ℂ)) →
      MvPolynomial (derivation_rank_kernel_structure g N ⊕ Frame g N) ℂ →ₐ[ℂ]
        MvPolynomial (derivation_rank_kernel_structure g N ⊕ Frame g N) ℂ :=
    fun q => substitution_endomorphism_gaussian_theta_transformations q.1 (fun c => ((q.2 c : ℂˣ) : ℂ))
  let Λ : (ι → ℂ) →ₗ[ℂ] ((Equiv.Perm (derivation_rank_kernel_structure g N) ×
      (derivation_rank_kernel_structure g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S → ℂ) :=
    LinearMap.pi fun r => LinearMap.proj r.2.1 ∘ₗ Φ ∘ₗ (sub r.1).toLinearMap ∘ₗ
      Fintype.linearCombination ℂ G
  by_contra hlt
  push Not at hlt
  have hcard : Fintype.card ((Equiv.Perm (derivation_rank_kernel_structure g N) ×
      (derivation_rank_kernel_structure g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) < Fintype.card ι := by
    have h1 : |integral_valuation_lift * (k * Y) + 1| ≤ (|integral_valuation_lift| * Y + 1) * k := by
      calc |integral_valuation_lift * (k * Y) + 1| ≤ |integral_valuation_lift * (k * Y)| + |1| := abs_add_le _ _
        _ = |integral_valuation_lift| * Y * k + 1 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k * Y), abs_one]; ring
        _ ≤ (|integral_valuation_lift| * Y + 1) * k := by nlinarith [abs_nonneg integral_valuation_lift]
    have h2 : (S.card : ℝ) ≤
        (|integral_valuation_lift| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by
      calc (S.card : ℝ) ≤ (integral_valuation_lift * (k * Y) + 1) ^ (g * (g + 1) / 2) := h_encard_le_card
        _ ≤ |integral_valuation_lift * (k * Y) + 1| ^ (g * (g + 1) / 2) := by
          rw [← abs_pow]; exact le_abs_self _
        _ ≤ ((|integral_valuation_lift| * Y + 1) * k) ^ (g * (g + 1) / 2) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
        _ = _ := mul_pow _ _ _
    have h3 : ((Fintype.card ((Equiv.Perm (derivation_rank_kernel_structure g N) ×
        (derivation_rank_kernel_structure g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) : ℕ) : ℝ) <
        Fintype.card ι := by
      rw [Fintype.card_prod, Fintype.card_coe]
      push_cast
      calc R * (S.card : ℝ) ≤ R * ((|integral_valuation_lift| * Y + 1) ^ (g * (g + 1) / 2) *
            (k : ℝ) ^ (g * (g + 1) / 2)) := by gcongr
        _ = R * (|integral_valuation_lift| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by ring
        _ < _ := hlt
    exact_mod_cast h3
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) (by simpa using hcard))
  rw [LinearMap.mem_ker] at hc
  set quaternion_complex_linear_matrix := Fintype.linearCombination ℂ G c with h_complex_linear_matrix
  have h_min_spec : quaternion_complex_linear_matrix.IsWeightedHomogeneous (multiplicity_on_sum_type g N) k := by
    rw [h_complex_linear_matrix, Fintype.linearCombination_apply, ← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (hG i))
  have existence_of_differentiable_determinant_function : ∀ q T (hT : T ∈ S), Φ (sub q quaternion_complex_linear_matrix) T = 0 := fun q T hT => by
    simpa [Λ] using congrFun hc (q, ⟨T, hT⟩)
  have h_homogeneous_in_set := hρ k quaternion_complex_linear_matrix hk h_min_spec (fun σ ζ hζ => by
    let q : Equiv.Perm (derivation_rank_kernel_structure g N) ×
        (derivation_rank_kernel_structure g N → rootsOfUnity (8 * N ^ 2) ℂ) :=
      (σ, fun c => rootsOfUnity.mkOfPowEq (ζ c) (hζ c))
    have hq : (fun c => ((q.2 c : ℂˣ) : ℂ)) = ζ :=
      funext fun c => rootsOfUnity.coe_mkOfPowEq _
    refine ⟨Φ (sub q quaternion_complex_linear_matrix), fun T hT => ⟨h_phi_prop_2 _ _ hT, ?_⟩, fun τ hτ => ?_⟩
    · by_contra pred_trace
      push Not at pred_trace
      refine hT (existence_of_differentiable_determinant_function q T (hS T (h_phi_prop_2 _ _ hT) ?_))
      calc (diagonal_sum_gaussian_theta_transformations_2 T : ℝ) ≤ ρ * k := pred_trace.le
        _ ≤ k * Y := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_max_right 0 ρ) (by positivity)
    · have := h_second_comp (sub q quaternion_complex_linear_matrix) τ hτ
      simp only [sub, aeval_substitution_commutes_gaussian_theta_transformations, hq] at this
      exact this)
  rw [Fintype.linearIndependent_iff] at hli
  refine c0 (funext fun i => hli c (funext fun τ => ?_) i)
  have h := h_homogeneous_in_set τ.1 τ.2
  rw [h_complex_linear_matrix, Fintype.linearCombination_apply, map_sum] at h
  simpa [map_smul] using h

public theorem main_theorem_gaussian_theta_transformations_11 : conjecture_A_fourier_approximation_chain := by
  intro hF hC hV g M
  obtain ⟨N, hN2, hN, ι, hι, hθ⟩ := exists_even_scale_embedding g M
  obtain ⟨K, hK⟩ := linear_independence_degree_bound hF hC hV g N hN2 hN
  refine ⟨K, fun k hk s hs hli => ?_⟩
  let e : derivation_rank_kernel_structure g M ⊕ Frame g M → derivation_rank_kernel_structure g N ⊕ Frame g N :=
    Sum.map ι (fun f => ι ∘ f)
  have complex_sign_to_zmod2 : ∀ τ, combined_theta_on_sum_type N τ ∘ e = combined_theta_on_sum_type M τ := fun τ => by
    funext x
    rcases x with c | f
    · simp [e, combined_theta_on_sum_type, hθ]
    · simp [e, combined_theta_on_sum_type, frame_eval_scale_invariance ι hθ]
  have hw : ∀ x, multiplicity_on_sum_type g N (e x) = multiplicity_on_sum_type g M x := fun x => by
    rcases x with c | f <;> rfl
  have h := hK k hk (ι := s) (fun G => rename e G.1)
    (fun G => rename_preserves_weighted_homogeneity_graded_kernel_cone_2 e hw (hs G.1 G.2)) (by
      convert hli using 1
      funext G τ
      rw [aeval_rename, complex_sign_to_zmod2])
  simpa [Fintype.card_coe] using h

end bounded_height_framework.gaussian_theta_transformations
