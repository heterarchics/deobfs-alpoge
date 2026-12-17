module

public import Proofs.theta_modular_convergence
public import Proofs.theta_quasi_periodicity
public import Proofs.symplectic_spinning_action

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex Filter Topology

variable {g : ℕ}

private def theta_factor (M : ℕ) (a : Fin g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * a j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ w))

private theorem theta_shift_by_lattice_gaussian_theta_transformations_3 {M : ℕ} (hM : M ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ) (a b : Fin g → ℤ)
    (c : derivation_rank_kernel_structure g M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ (w + (M : ℂ) • shift_vector τ a b) c =
      theta_factor M a τ w * theta_series_with_shift_gaussian_theta_transformations_3 M τ w c := by
  have hcast : ∀ v : Fin g → ℤ, (fun j => (((M • v) j : ℤ) : ℂ)) = fun j => (M : ℂ) * v j := by
    intro v
    ext j
    simp
  have hl : (M : ℂ) • shift_vector τ a b = shift_vector τ (M • a) (M • b) := by
    simp only [shift_vector, hcast]
    ext j
    simp [mulVec, dotProduct]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hl, theta_quasi_periodicity_main g M τ w _ _ c hτ, theta_factor, hcast a, hcast b]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (((c.1 j : ℕ) : ℤ) * b j - a j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [dotProduct]
  push_cast
  rw [Finset.sum_mul, ← sub_eq_zero]
  have e₁ : ∑ j, (M : ℂ) * a j * (w j + ((c.2 j : ℕ) : ℂ) / M) =
      ∑ j, (M : ℂ) * a j * w j + ∑ j, (a j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₂ : ∑ j, ((c.1 j : ℕ) : ℂ) / M * ((M : ℂ) * b j) = ∑ j, ((c.1 j : ℕ) : ℂ) * b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e₁, e₂]
  simp only [Finset.sum_sub_distrib, sub_mul]
  have s₁ : ∑ x, (Real.pi : ℂ) * I * ((c.1 x : ℕ) : ℂ) * (b x : ℂ) * 2 =
      (Real.pi * I * ∑ x, ((c.1 x : ℕ) : ℂ) * (b x : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have s₂ : ∑ x, (Real.pi : ℂ) * I * (a x : ℂ) * ((c.2 x : ℕ) : ℂ) * 2 =
      (Real.pi * I * ∑ x, (a x : ℂ) * ((c.2 x : ℕ) : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ring_nf
  ring_nf at s₁ s₂
  linear_combination -s₁ + s₂

private theorem symplectic_action_continuous_at_gaussian_theta_transformations_3 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    ContinuousAt (numerator_block γ) τ := by
  have hden : Continuous (denominator_block γ) :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt Inv.inv (denominator_block γ τ) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (spinning_well_defined_on_symplectic_instance g γ τ hγ hτ).1
  show ContinuousAt (fun σ => ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ +
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (denominator_block γ σ)⁻¹) τ
  exact ((continuous_const.matrix_mul continuous_id).add continuous_const).continuousAt.mul
    (hinv.comp hden.continuousAt)

private theorem theta_factor_continuous (M : ℕ) (a : Fin g → ℤ) :
    Continuous fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      theta_factor M a x.1 x.2 := by
  unfold theta_factor
  exact continuous_exp.comp ((continuous_const.mul (continuous_const.dotProduct
    (continuous_fst.matrix_mulVec continuous_const))).neg.sub
    (continuous_const.mul (continuous_const.dotProduct continuous_snd)))

theorem main_implication_chain_placeholder : theta_modular_implication_chain := by
  intro hB hE h_inj_result h_applied_result h_periodic_affine hInj left_kernel_of_one_minus_eps hX hC g
  obtain ⟨K, hK, strong_kernel_prop⟩ := symplectic_reduction_modular_existence hB hE h_inj_result h_applied_result h_periodic_affine hInj left_kernel_of_one_minus_eps g
  obtain ⟨K₂, hK₂, hT⟩ := hX g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM log_height_division_bound τ z₀ hτ hz₀ p hp hfp ε hε => ?_⟩
  obtain ⟨mat_seq, root_in_subfield, s, r⟩ := p
  change symmetric_positive_definite_imag mat_seq at hp
  have two_dvd_m : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ log_height_division_bound
  have hKM : 2 * K ∣ M := dvd_trans ⟨K₂, rfl⟩ log_height_division_bound
  have k2_dvd_m : K₂ ∣ M := dvd_trans ⟨2 * K, by ring⟩ log_height_division_bound
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM two_dvd_m
  have omega1_relation : M ≠ 0 := hM.ne'
  have first_map_eq : ∀ c, s * theta_series_with_shift_gaussian_theta_transformations_3 M mat_seq 0 c = theta_series_with_shift_gaussian_theta_transformations_3 M τ 0 c := fun c => by
    have := congrFun hfp (Sum.inl c)
    simpa [sum_elim_linear_map_gaussian_theta_transformations_3, theta_function_gaussian_theta_transformations_2, eval_tau_at_c, theta_series_zero_linear_term] using this
  have h_second_in_k0 : ∀ c, r * theta_series_with_shift_gaussian_theta_transformations_3 M mat_seq root_in_subfield c = theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c := fun c => by
    have := congrFun hfp (Sum.inr c)
    simpa [sum_elim_linear_map_gaussian_theta_transformations_3, theta_function_gaussian_theta_transformations_2] using this
  let c₀ : derivation_rank_kernel_structure g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨c₁, -, hc₁⟩ := hC g 2 M τ c₀ le_rfl hM two_dvd_m hτ
  have hs : s ≠ 0 := by
    rintro rfl
    apply hc₁
    simp only [theta_series_zero_linear_term]
    rw [← first_map_eq c₁, zero_mul]
  obtain ⟨c₂, hc₂⟩ := hz₀
  have hr : r ≠ 0 := by
    rintro rfl
    apply hc₂
    rw [← h_second_in_k0 c₂, zero_mul]
  obtain ⟨γ, hγ, hcong, congruence_bound_3⟩ := strong_kernel_prop M hM hKM mat_seq τ hp hτ
    ⟨s, hs, funext fun c => by
      simp only [Pi.smul_apply, smul_eq_mul, theta_series_zero_linear_term]
      rw [first_map_eq c]⟩
  obtain ⟨h_t_decomposition, A, h, h_epsilon_bound_2, hA, hh, hθ⟩ := hT M hM k2_dvd_m two_dvd_m γ hγ hcong
  have h_nonvanishing_10 : ∀ τ', symmetric_positive_definite_imag τ' → ∀ z, h (τ', z) ≠ 0 := fun τ' h' z => (hθ τ' h' z).1
  obtain ⟨e, he⟩ : ∃ e, e = s / h (mat_seq, 0) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := he ▸ div_ne_zero hs (h_nonvanishing_10 mat_seq hp 0)
  have key : ∀ c, h_t_decomposition c = e := by
    intro c
    obtain ⟨c', h_c_prime, kernel_nonzero⟩ := hC g 2 M mat_seq c le_rfl hM two_dvd_m hp
    rw [h_epsilon_bound_2 c c' h_c_prime, he, eq_div_iff (h_nonvanishing_10 mat_seq hp 0)]
    simp only [theta_series_zero_linear_term] at kernel_nonzero
    apply mul_right_cancel₀ kernel_nonzero
    have := (hθ mat_seq hp 0).2 c'
    rw [mulVec_zero, ← congruence_bound_3] at this
    rw [first_map_eq c', this]
    ring
  have hθs : ∀ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ (A mat_seq *ᵥ root_in_subfield) c =
      h (mat_seq, root_in_subfield) * e / r * theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c := by
    intro c
    have := (hθ mat_seq hp root_in_subfield).2 c
    rw [← congruence_bound_3, key c] at this
    rw [this, ← h_second_in_k0 c]
    field_simp
  obtain ⟨a, b, hab⟩ := hInj g M τ z₀ (A mat_seq *ᵥ root_in_subfield) hM2 hτ
    ⟨h (mat_seq, root_in_subfield) * e / r, div_ne_zero (mul_ne_zero (h_nonvanishing_10 mat_seq hp root_in_subfield) he0) hr,
      funext fun c => by
        simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul]
        exact hθs c⟩
  have eval_depth_eq : theta_factor M a τ z₀ = h (mat_seq, root_in_subfield) * e / r := by
    have h₁ := hθs c₂
    rw [hab, theta_shift_by_lattice_gaussian_theta_transformations_3 omega1_relation hτ.1] at h₁
    exact mul_right_cancel₀ hc₂ h₁
  obtain ⟨h_exists_12, hfτ⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ →
      Matrix (Fin g) (Fin g) ℂ, f = fun q => numerator_block γ q.1 := ⟨_, rfl⟩
  obtain ⟨cubic_polynomial_log_height_main_inequality, hfz⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      f = fun q => A q.1 *ᵥ q.2.1 - (M : ℂ) • shift_vector (h_exists_12 q) a b := ⟨_, rfl⟩
  obtain ⟨fs, bilinear_form_sub_left⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.1 / (h (q.1, 0) * e) := ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.2 * theta_factor M a (h_exists_12 q) (cubic_polynomial_log_height_main_inequality q) / (h (q.1, q.2.1) * e) :=
    ⟨_, rfl⟩
  set S : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) := {q | symmetric_positive_definite_imag q.1} with h_s_def_3
  have hpS : (mat_seq, root_in_subfield, s, r) ∈ S := hp
  have tau_eq_image : h_exists_12 (mat_seq, root_in_subfield, s, r) = τ := by rw [hfτ, congruence_bound_3]
  have embed_residue_class : cubic_polynomial_log_height_main_inequality (mat_seq, root_in_subfield, s, r) = z₀ := by
    rw [hfz]
    simp only
    rw [hfτ]
    simp only
    rw [← congruence_bound_3, hab, add_sub_cancel_right]
  have perm_from_sum_and_group : fs (mat_seq, root_in_subfield, s, r) = 1 := by
    rw [bilinear_form_sub_left]
    simp only
    rw [he]
    field_simp [h_nonvanishing_10 mat_seq hp 0]
  have vr : fr (mat_seq, root_in_subfield, s, r) = 1 := by
    rw [hfr]
    simp only
    rw [tau_eq_image, embed_residue_class, eval_depth_eq]
    field_simp [h_nonvanishing_10 mat_seq hp root_in_subfield]
  have card_complement_singleton_eq_d : ContinuousWithinAt h_exists_12 S (mat_seq, root_in_subfield, s, r) := by
    rw [hfτ]
    exact (ContinuousAt.comp (f := Prod.fst) (x := (mat_seq, root_in_subfield, s, r)) (symplectic_action_continuous_at_gaussian_theta_transformations_3 hγ hp)
      continuous_fst.continuousAt).continuousWithinAt
  have combined_param : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      A q.1) S (mat_seq, root_in_subfield, s, r) :=
    (hA mat_seq hp).comp continuous_fst.continuousWithinAt fun q hq => hq
  have char_zero_extension : ContinuousWithinAt cubic_polynomial_log_height_main_inequality S (mat_seq, root_in_subfield, s, r) := by
    rw [hfz]
    have hmul : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
        A q.1 *ᵥ q.2.1) S (mat_seq, root_in_subfield, s, r) :=
      (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp_continuousWithinAt
        (combined_param.prodMk continuous_snd.fst.continuousWithinAt)
    have h_det_bound : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ => shift_vector σ a b :=
      (continuous_id.matrix_mulVec continuous_const).add continuous_const
    have h_cont_within_2 : ContinuousWithinAt (fun q => shift_vector (h_exists_12 q) a b) S (mat_seq, root_in_subfield, s, r) :=
      h_det_bound.continuousAt.comp_continuousWithinAt card_complement_singleton_eq_d
    exact hmul.sub (h_cont_within_2.const_smul (M : ℂ))
  have ch : ∀ w : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      ContinuousWithinAt w S (mat_seq, root_in_subfield, s, r) →
      ContinuousWithinAt (fun q => h (q.1, w q)) S (mat_seq, root_in_subfield, s, r) := fun w hw =>
    ContinuousWithinAt.comp
      (f := fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (q.1, w q))
      (x := (mat_seq, root_in_subfield, s, r))
      (hh (mat_seq, w (mat_seq, root_in_subfield, s, r)) hp) (continuous_fst.continuousWithinAt.prodMk hw) fun q hq => hq
  have cs : ContinuousWithinAt fs S (mat_seq, root_in_subfield, s, r) := by
    rw [bilinear_form_sub_left]
    exact continuous_snd.snd.fst.continuousWithinAt.div
      ((ch (fun _ => 0) continuousWithinAt_const).mul continuousWithinAt_const)
      (mul_ne_zero (h_nonvanishing_10 mat_seq hp 0) he0)
  have cr : ContinuousWithinAt fr S (mat_seq, root_in_subfield, s, r) := by
    rw [hfr]
    exact (continuous_snd.snd.snd.continuousWithinAt.mul
      ((theta_factor_continuous M a).continuousAt.comp_continuousWithinAt
        (card_complement_singleton_eq_d.prodMk char_zero_extension))).div
      ((ch (fun q => q.2.1) continuous_snd.fst.continuousWithinAt).mul continuousWithinAt_const)
      (mul_ne_zero (h_nonvanishing_10 mat_seq hp root_in_subfield) he0)
  have hball : ∀ {x y : ℂ} {f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ},
      Tendsto f (𝓝[S] (mat_seq, root_in_subfield, s, r)) (𝓝 y) → y = x →
      ∀ᶠ q in 𝓝[S] (mat_seq, root_in_subfield, s, r), ‖f q - x‖ < ε := by
    intro x y f hf hy
    subst hy
    exact (hf.eventually (Metric.ball_mem_nhds _ hε)).mono fun q hq => by
      rwa [dist_eq_norm] at hq
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ q in 𝓝[S] (mat_seq, root_in_subfield, s, r), (∀ i j, ‖h_exists_12 q i j - τ i j‖ < ε) ∧
      (∀ j, ‖cubic_polynomial_log_height_main_inequality q j - z₀ j‖ < ε) ∧ ‖fs q - 1‖ < ε ∧ ‖fr q - 1‖ < ε := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      ((eventually_all.2 fun j => ?_).and ((hball cs perm_from_sum_and_group).and (hball cr vr)))
    · have t₁ : Tendsto h_exists_12 (𝓝[S] (mat_seq, root_in_subfield, s, r)) (𝓝 τ) := tau_eq_image ▸ card_complement_singleton_eq_d.tendsto
      exact hball (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t₁ i) j) rfl
    · exact hball ((continuous_apply j).continuousAt.tendsto.comp char_zero_extension) (by rw [embed_residue_class])
  rw [eventually_nhdsWithin_iff] at homogeneous_form_eval_diophantine_approximation_main_2
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with q hq q_in_set
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hq q_in_set
  have hsq := spinning_well_defined_on_symplectic_instance g γ q.1 hγ q_in_set
  have h_eq_num : h_exists_12 q = numerator_block γ q.1 := by rw [hfτ]
  refine ⟨h_exists_12 q, cubic_polynomial_log_height_main_inequality q, fs q, fr q, h_eq_num ▸ hsq.2, ?_, h₁, h₂, h₃, h₄⟩
  funext x
  rcases x with c | c
  · have hc := (hθ q.1 q_in_set 0).2 c
    rw [mulVec_zero, key c] at hc
    simp only [sum_elim_linear_map_gaussian_theta_transformations_3, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, eval_tau_at_c,
      theta_series_zero_linear_term]
    rw [h_eq_num, hc, bilinear_form_sub_left]
    field_simp [h_nonvanishing_10 q.1 q_in_set 0]
  · have hc := (hθ q.1 q_in_set q.2.1).2 c
    rw [key c] at hc
    have hshift : A q.1 *ᵥ q.2.1 = cubic_polynomial_log_height_main_inequality q + (M : ℂ) • shift_vector (h_exists_12 q) a b := by
      rw [hfz]
      simp only
      rw [sub_add_cancel]
    rw [hshift, ← h_eq_num, theta_shift_by_lattice_gaussian_theta_transformations_3 omega1_relation (h_eq_num ▸ hsq.2).1] at hc
    simp only [sum_elim_linear_map_gaussian_theta_transformations_3, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    calc fr q * theta_series_with_shift_gaussian_theta_transformations_3 M (h_exists_12 q) (cubic_polynomial_log_height_main_inequality q) c
        = q.2.2.2 / (h (q.1, q.2.1) * e) *
            (theta_factor M a (h_exists_12 q) (cubic_polynomial_log_height_main_inequality q) * theta_series_with_shift_gaussian_theta_transformations_3 M (h_exists_12 q) (cubic_polynomial_log_height_main_inequality q) c) := by
          rw [hfr]
          ring
      _ = q.2.2.2 / (h (q.1, q.2.1) * e) * (h (q.1, q.2.1) * e * theta_series_with_shift_gaussian_theta_transformations_3 M q.1 q.2.1 c) :=
          by rw [hc]
      _ = q.2.2.2 * theta_series_with_shift_gaussian_theta_transformations_3 M q.1 q.2.1 c := by
          field_simp [h_nonvanishing_10 q.1 q_in_set q.2.1]

end bounded_height_framework.gaussian_theta_transformations

