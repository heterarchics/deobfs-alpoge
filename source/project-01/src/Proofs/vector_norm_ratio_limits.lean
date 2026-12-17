import Proofs.viscosity_solution_equiv
import Proofs.vitali_convergence
import Proofs.norm_sq_analytic_aux
import Proofs.schwarz_lemma_extension
import Proofs.differentiable_cone_section

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework_2.main_multivariable_approximation

private lemma divergence_invariance (hG : weight_bound_properties) {N : ℕ} {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) (V : complex_vector_main_multivariable_approximation N) {c : ℂ}
    (hc : c ≠ 0) (a : ℂ) : normalized_schur_complement (c • y) (c • V + a • y) = normalized_schur_complement y V :=
  (((hG N 0).2 y hy).2 V).2.2.2 c a hc

private lemma norm_squared_upper_bound_norm_integral_bounds_2 {N : ℕ} (v : complex_vector_main_multivariable_approximation N) (i : Fin N) : ‖v i‖ ^ 2 ≤ squared_norm_vector v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private lemma norm_bounded_by_sum_sq {N : ℕ} {v : complex_vector_main_multivariable_approximation N} {b : ℝ} (h : squared_norm_vector v ≤ b) : ‖v‖ ≤ Real.sqrt b :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt ((norm_squared_upper_bound_norm_integral_bounds_2 v i).trans h))

private lemma norm_sq_smul_norm_sq_properties_and_scaling {N : ℕ} (c : ℂ) (v : complex_vector_main_multivariable_approximation N) : squared_norm_vector (c • v) = ‖c‖ ^ 2 * squared_norm_vector v := by
  simp [squared_norm_vector, Finset.mul_sum, mul_pow]

private lemma continuous_opaque_function {N : ℕ} : Continuous (squared_norm_vector : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_vector; fun_prop

private lemma sum_sq_zero {N : ℕ} : squared_norm_vector (0 : complex_vector_main_multivariable_approximation N) = 0 := by simp [squared_norm_vector]

private lemma norm_pos_on_sphere {N : ℕ} {v : complex_vector_main_multivariable_approximation N} (ratio_le_sum_cross : v ≠ 0) : 0 < squared_norm_vector v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact ratio_le_sum_cross (funext h)
  exact (by positivity : 0 < ‖v i‖ ^ 2).trans_le (norm_squared_upper_bound_norm_integral_bounds_2 v i)

private lemma ratio_tendsto {N : ℕ} {y V : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) {Y_sum_component define_val_composition : ℕ → complex_vector_main_multivariable_approximation N}
    (h1 : Tendsto Y_sum_component atTop (𝓝 y)) (h2 : Tendsto define_val_composition atTop (𝓝 V)) :
    Tendsto (fun k => normalized_schur_complement (Y_sum_component k) (define_val_composition k)) atTop (𝓝 (normalized_schur_complement y V)) := by
  have kernel_nonzero : squared_norm_vector y ^ 2 ≠ 0 := (pow_pos (norm_pos_on_sphere hy) 2).ne'
  have hn : Continuous (squared_norm_vector : complex_vector_main_multivariable_approximation N → ℝ) := continuous_opaque_function
  have psi_single_dot_v_eq_psi_v : Continuous (fun p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => star p.1 ⬝ᵥ p.2) :=
    (continuous_fst.star).dotProduct continuous_snd
  have hnum : Continuous (fun p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => squared_norm_vector p.1 * squared_norm_vector p.2 - ‖star p.1 ⬝ᵥ p.2‖ ^ 2) :=
    ((hn.comp continuous_fst).mul (hn.comp continuous_snd)).sub ((continuous_norm.comp psi_single_dot_v_eq_psi_v).pow 2)
  have hden : Continuous (fun p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => squared_norm_vector p.1 ^ 2) := (hn.comp continuous_fst).pow 2
  have hd : ContinuousAt (fun p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => normalized_schur_complement p.1 p.2) (y, V) :=
    hnum.continuousAt.div hden.continuousAt kernel_nonzero
  have h3 : Tendsto (fun k => (Y_sum_component k, define_val_composition k)) atTop (𝓝 (y, V)) := Filter.Tendsto.prodMk_nhds h1 h2
  have h4 := Filter.Tendsto.comp (ContinuousAt.tendsto hd) h3
  exact h4

private lemma ratio_zero_when_proportional {N : ℕ} (hG : weight_bound_properties) {y V : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0)
    (h : ∀ i j, V i * y j = V j * y i) : normalized_schur_complement y V = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h'; push Not at h'; exact hy (funext h')
  have hV : V = (V i / y i) • y := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h j i
  have h1 := divergence_invariance hG hy 0 one_ne_zero (V i / y i)
  simp only [one_smul, smul_zero, zero_add] at h1
  rw [hV, h1]
  simp [normalized_schur_complement, dotProduct, squared_norm_vector]

private lemma disjoint_balls_exist : ∃ center_submodule : ℕ → ℂ, ∀ m m' : ℕ, ∀ z,
    z ∈ ball (center_submodule m) ((m : ℝ) + 1) → z ∈ ball (center_submodule m') ((m' : ℝ) + 1) → m = m' := by
  refine ⟨fun m => ((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ), ?_⟩
  have key : ∀ m m' : ℕ, m < m' → ∀ z, z ∈ ball (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m : ℝ) + 1) →
      z ∉ ball (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m' : ℝ) + 1) := by
    intro m m' hmm z h1 h2
    rw [mem_ball] at h1 h2
    have h3 := dist_triangle_left (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) z
    rw [dist_eq_norm (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h3
    have hm : ((m : ℝ) + 1) ≤ (m' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_of_nonpos (by nlinarith)] at h3
    nlinarith
  intro m m' z h1 h2
  rcases lt_trichotomy m m' with h | h | h
  · exact absurd h2 (key m m' h z h1)
  · exact h
  · exact absurd h1 (key m' m h z h2)

theorem hypothesis_chain_proposition : prop_hypothesis_chain_p_implication := by
  intro hL hH hG h_finrank_le_s N S hS is_open_n
  obtain ⟨hS0, hSc, h_inv_submult⟩ := hS
  by_contra hcon
  push Not at hcon
  have lifting_existence : ∀ k : ℕ, ∃ g : ℂ → complex_vector_main_multivariable_approximation N, DifferentiableOn ℂ g (ball 0 ((k : ℝ) + 1)) ∧
      (∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), g z ∈ S) ∧ normalized_schur_complement (g 0) (deriv g 0) = 1 ∧
      ∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), normalized_schur_complement (g z) (deriv g z) ≤ 16 := by
    intro k
    obtain ⟨X, hX, h_step_cond, h_witness_94⟩ := hcon (64 * ((k : ℝ) + 1) ^ 2)
    exact schwarz_lemma_extension.schwarz_lemma_type_extension hS0 hX h_step_cond (by positivity) h_witness_94.le
  choose g hgd h_bound_instance hg0 h_choose_result using lifting_existence
  have hN : (1 : ℝ) ≤ N := by
    have h0 : g 0 0 ≠ 0 := fun h => hS0 (h ▸ h_bound_instance 0 0 (mem_ball_self (by positivity)))
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact absurd (Subsingleton.elim _ _) h0
    · exact_mod_cast hN
  have hlift : ∀ m k : ℕ, m < k → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 ((m : ℝ) + 1)) ∧
      (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
        Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ squared_norm_vector (exp (h z) • g k z) ∧
        squared_norm_vector (exp (h z) • g k z) ≤ N := by
    intro m k main_conjunction_third_group_holds
    have : (m : ℝ) + 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ main_conjunction_third_group_holds
    exact norm_sq_and_quadratic_defect_auxiliary.auxiliary_main_theorem hL hG h_finrank_le_s hS0 (by positivity) this (by norm_num)
      (hgd k) (h_bound_instance k) (h_choose_result k)
  choose! h h_div_case height_bound_with_discriminant_height_and_lattice_definitions h_bounded_poly using hlift
  set G : ℕ → ℕ → ℂ → complex_vector_main_multivariable_approximation N := fun m k z => exp (h m k z) • g k z with h_zero
  set ψ : ℕ → ℕ → ℂ → ℂ := fun m k z => h (m + 1) k z - h m k z with h_cod_restrict
  have g_succ_eq_exp_smul : ∀ m k z, G (m + 1) k z = exp (ψ m k z) • G m k z := by
    intro m k z
    simp only [h_zero, h_cod_restrict, smul_smul, ← Complex.exp_add, sub_add_cancel]
  have h_log_height_bound_17 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (G m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k main_conjunction_third_group_holds
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ main_conjunction_third_group_holds.le))
    exact (h_div_case m k main_conjunction_third_group_holds).cexp.smul ((hgd k).mono hsub)
  have h_log_height_7 : ∀ m k : ℕ, m < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), G m k z ∈ S := by
    intro m k main_conjunction_third_group_holds z hz
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ main_conjunction_third_group_holds.le))
    exact h_inv_submult _ (h_bound_instance k z (hsub hz)) _ (Complex.exp_ne_zero _)
  have h_diff_on_ball_3 : ∀ m k : ℕ, m + 1 < k → DifferentiableOn ℂ (ψ m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k main_conjunction_third_group_holds
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 (((m + 1 : ℕ) : ℝ) + 1) :=
      ball_subset_ball (by push_cast; linarith)
    exact ((h_div_case (m + 1) k main_conjunction_third_group_holds).mono hsub).sub (h_div_case m k (by omega))
  set A : ℕ → ℝ := fun m => Real.log N + 17 * ((m : ℝ) + 2) ^ 2 + 1 with ha_def_2
  have log_bound_3 : 0 ≤ Real.log N := Real.log_nonneg hN
  have h_num_ne_zero : ∀ m, 0 < A m := fun m => by simp only [ha_def_2]; positivity
  have h_re_bound : ∀ m k : ℕ, m + 1 < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), |(ψ m k z).re| ≤ A m := by
    intro m k main_conjunction_third_group_holds z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    obtain ⟨l1, u1⟩ := h_bounded_poly m k (by omega) z hz
    obtain ⟨sum_type_cardinality_bound, primrec_snd_unpair⟩ := h_bounded_poly (m + 1) k main_conjunction_third_group_holds z hz'
    change _ ≤ squared_norm_vector (G m k z) at l1
    change squared_norm_vector (G m k z) ≤ _ at u1
    change _ ≤ squared_norm_vector (G (m + 1) k z) at sum_type_cardinality_bound
    change squared_norm_vector (G (m + 1) k z) ≤ _ at primrec_snd_unpair
    set x := (ψ m k z).re
    have hrel : squared_norm_vector (G (m + 1) k z) = Real.exp (2 * x) * squared_norm_vector (G m k z) := by
      rw [g_succ_eq_exp_smul, norm_sq_smul_norm_sq_properties_and_scaling, Complex.norm_exp, sq, ← Real.exp_add, two_mul]
    set a := squared_norm_vector (G m k z)
    have h_pos_n : (0 : ℝ) < N := by linarith
    have hN' : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log h_pos_n).symm
    push_cast at sum_type_cardinality_bound
    have up : Real.exp (2 * x + (-(16 + 1) * ((m : ℝ) + 1) ^ 2)) ≤ Real.exp (Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (2 * x) * Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ Real.exp (2 * x) * a :=
            mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le
        _ ≤ N := hrel ▸ primrec_snd_unpair
    have lo : Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x + Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x) * a := hrel ▸ sum_type_cardinality_bound
        _ ≤ Real.exp (2 * x) * N := mul_le_mul_of_nonneg_left u1 (Real.exp_pos _).le
    rw [Real.exp_le_exp] at up lo
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_le]; simp only [ha_def_2]; constructor <;> nlinarith
  obtain ⟨center_submodule, hdisj⟩ := disjoint_balls_exist
  obtain ⟨idx, hidx⟩ : ∃ idx : ℂ → ℕ, ∀ m : ℕ, ∀ z ∈ ball (center_submodule m) ((m : ℝ) + 1), idx z = m := by
    classical
    refine ⟨fun z => if hz : ∃ m : ℕ, z ∈ ball (center_submodule m) ((m : ℝ) + 1) then hz.choose else 0, ?_⟩
    intro m z hz
    have hex : ∃ m : ℕ, z ∈ ball (center_submodule m) ((m : ℝ) + 1) := ⟨m, hz⟩
    simp only [hex, dite_true]
    exact hdisj _ _ _ hex.choose_spec hz
  set Ω : Set ℂ := ⋃ m : ℕ, ball (center_submodule m) ((m : ℝ) + 1) with h_omega_4
  have sym_implies : IsOpen Ω := isOpen_iUnion fun _ => isOpen_ball
  have ball_membership_shift : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), z + center_submodule m ∈ ball (center_submodule m) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; rwa [mem_ball_zero_iff] at hz
  have hshift : ∀ m : ℕ, ∀ z ∈ ball (center_submodule m) ((m : ℝ) + 1), z - center_submodule m ∈ ball (0 : ℂ) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz
  set H : ℕ → ℂ → complex_vector_main_multivariable_approximation N := fun k z => G (idx z) k (z - center_submodule (idx z)) with h_height_def
  have kernel_ball_eq : ∀ m k, ∀ z ∈ ball (center_submodule m) ((m : ℝ) + 1), H k z = G m k (z - center_submodule m) := by
    intro m k z hz; simp only [h_height_def, hidx m z hz]
  have h_ball_covering : ∀ y ∈ Ω, ∃ m : ℕ, ∃ s > 0, ∃ r < (m : ℝ) + 1, ball y s ⊆ ball (center_submodule m) ((m : ℝ) + 1) ∧
      ∀ z ∈ ball y s, ‖z - center_submodule m‖ ≤ r := by
    intro y hy
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    have hd := mem_ball.1 hm
    refine ⟨m, ((m : ℝ) + 1 - dist y (center_submodule m)) / 2, by linarith, dist y (center_submodule m) + ((m : ℝ) + 1 - dist y (center_submodule m)) / 2,
      by linarith, ball_subset_ball' (by linarith), fun z hz => ?_⟩
    rw [← dist_eq_norm]
    linarith [dist_triangle z y (center_submodule m), mem_ball.1 hz]
  have h_diff_on_ball_6 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (H k) (ball (center_submodule m) ((m : ℝ) + 1)) := by
    intro m k main_conjunction_third_group_holds
    refine DifferentiableOn.congr ?_ (fun z hz => kernel_ball_eq m k z hz)
    exact (h_log_height_bound_17 m k main_conjunction_third_group_holds).comp (differentiableOn_id.sub_const _) (fun z hz => hshift m z hz)
  obtain ⟨algebra_intertwining_matrix, σ1, hσ1, h_vitali_component, l_le_l_plus_kq⟩ := vitali_convergence.vitali_convergence_vector_valued hH sym_implies H (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, -⟩ := h_ball_covering y hy
    refine ⟨s, hs, Real.sqrt N, ?_⟩
    filter_upwards [eventually_gt_atTop m] with k hk
    refine ⟨(h_diff_on_ball_6 m k hk).mono hsub, fun z hz => ?_⟩
    rw [kernel_ball_eq m k z (hsub hz)]
    exact norm_bounded_by_sum_sq (h_bounded_poly m k hk _ (hshift m z (hsub hz))).2)
  set Ψ : ℕ → ℂ → ℂ := fun k z => ψ (idx z) (σ1 k) (z - center_submodule (idx z)) with h_psi_def_2
  have h_eventually_f : ∀ m k, ∀ z ∈ ball (center_submodule m) ((m : ℝ) + 1), Ψ k z = ψ m (σ1 k) (z - center_submodule m) := by
    intro m k z hz; simp only [h_psi_def_2, hidx m z hz]
  obtain ⟨h_vitali_convergence, σ2, hσ2, h_vitali_conv, h_vitali⟩ := vitali_convergence.vitali_convergence_complex hH sym_implies Ψ (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, hnorm⟩ := h_ball_covering y hy
    have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hrR : 0 < (m : ℝ) + 1 - r := by linarith
    refine ⟨s, hs, 2 * A m * ((m : ℝ) + 1) / ((m : ℝ) + 1 - r) + A m * (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1 - r),
      ?_⟩
    filter_upwards [(hσ1.tendsto_atTop).eventually (eventually_gt_atTop (m + 1))] with k hk
    have hdm : DifferentiableOn ℂ (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) := h_diff_on_ball_3 m (σ1 k) hk
    refine ⟨DifferentiableOn.congr (hdm.comp (differentiableOn_id.sub_const _)
      (fun z hz => hshift m z (hsub hz))) (fun z hz => h_eventually_f m k z (hsub hz)), fun z hz => ?_⟩
    rw [h_eventually_f m k z (hsub hz)]
    set w := z - center_submodule m
    have hw : w ∈ ball (0 : ℂ) ((m : ℝ) + 1) := hshift m z (hsub hz)
    have hwr : ‖w‖ ≤ r := hnorm z hz
    have hmaps : MapsTo (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) {z | z.re ≤ A m} :=
      fun x hx => (abs_le.1 (h_re_bound m (σ1 k) hk x hx)).2
    have hBC := Complex.borelCaratheodory (h_num_ne_zero m) hdm hmaps hR hw
    have h_val_bound_12 : ‖ψ m (σ1 k) 0‖ ≤ A m := by
      have hasFDeriv_im_of_hasDerivAt : (ψ m (σ1 k) 0).im = 0 := by
        simp only [h_cod_restrict, Complex.sub_im, height_bound_with_discriminant_height_and_lattice_definitions (m + 1) (σ1 k) hk, height_bound_with_discriminant_height_and_lattice_definitions m (σ1 k) (by omega), sub_zero]
      rw [← Complex.re_add_im (ψ m (σ1 k) 0), hasFDeriv_im_of_hasDerivAt]
      simpa using h_re_bound m (σ1 k) hk 0 (mem_ball_self hR)
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
    have h_key_result := h_num_ne_zero m
    calc ‖ψ m (σ1 k) w‖ ≤ 2 * A m * ‖w‖ / ((m : ℝ) + 1 - ‖w‖) + ‖ψ m (σ1 k) 0‖ * ((m : ℝ) + 1 + ‖w‖) /
          ((m : ℝ) + 1 - ‖w‖) := hBC
      _ ≤ _ := by gcongr <;> linarith)
  set σ : ℕ → ℕ := fun k => σ1 (σ2 k) with sigma_def
  have hσ : StrictMono σ := hσ1.comp hσ2
  have tendsto_intertwines : TendstoLocallyUniformlyOn (fun k => H (σ k)) algebra_intertwining_matrix atTop Ω := fun u hu x hx => by
    obtain ⟨t, ht, aeval_homogeneous_scaling_independence_valuation⟩ := l_le_l_plus_kq u hu x hx
    exact ⟨t, ht, hσ2.tendsto_atTop.eventually aeval_homogeneous_scaling_independence_valuation⟩
  set L : ℕ → ℂ → complex_vector_main_multivariable_approximation N := fun m z => algebra_intertwining_matrix (z + center_submodule m) with hessian_def
  set Φ : ℕ → ℂ → ℂ := fun m z => h_vitali_convergence (z + center_submodule m) with mobius_periodicity_diff
  have ball_bound : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => G m (σ k) z) atTop (𝓝 (L m z)) := by
    intro m z hz
    have := tendsto_intertwines.tendsto_at (mem_iUnion.2 ⟨m, ball_membership_shift m z hz⟩)
    refine this.congr fun k => ?_
    rw [kernel_ball_eq m _ _ (ball_membership_shift m z hz), add_sub_cancel_right]
  have h_ball_membership : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => ψ m (σ k) z) atTop (𝓝 (Φ m z)) := by
    intro m z hz
    have := h_vitali.tendsto_at (mem_iUnion.2 ⟨m, ball_membership_shift m z hz⟩)
    refine this.congr fun k => ?_
    rw [h_eventually_f m _ _ (ball_membership_shift m z hz), add_sub_cancel_right]
  have h_theta_6 : ∀ m : ℕ, DifferentiableOn ℂ (L m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    h_vitali_component.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, ball_membership_shift m z hz⟩)
  have h_nat_degree_le : ∀ m : ℕ, DifferentiableOn ℂ (Φ m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    h_vitali_conv.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, ball_membership_shift m z hz⟩)
  have l_nonzero_on_ball : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ≠ 0 := by
    intro m z hz h0
    have hlim := (continuous_opaque_function.tendsto _).comp (ball_bound m z hz)
    have independent_on_Z : Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ squared_norm_vector (L m z) :=
      ge_of_tendsto hlim ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => (h_bounded_poly m (σ k) hk z hz).1)
    rw [h0, sum_sq_zero] at independent_on_Z
    exact absurd independent_on_Z (not_le.2 (Real.exp_pos _))
  have h_finrank_le_s : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ∈ S := by
    intro m z hz
    have hmem : L m z ∈ insert 0 S := hSc.mem_of_tendsto (ball_bound m z hz)
      ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => Set.mem_insert_of_mem _ (h_log_height_7 m (σ k) hk z hz))
    exact (Set.mem_insert_iff.1 hmem).resolve_left (l_nonzero_on_ball m z hz)
  have hrel : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L (m + 1) z = exp (Φ m z) • L m z := by
    intro m z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    refine tendsto_nhds_unique (ball_bound (m + 1) z hz') ?_
    simp only [g_succ_eq_exp_smul]
    exact ((Complex.continuous_exp.tendsto _).comp (h_ball_membership m z hz)).smul (ball_bound m z hz)
  obtain ⟨f, hfd, bilinear_form_action_on_f_i, c, a, hc, rational_in_zmultiples_implies_zero, hfd0⟩ :=
    entire_approximation_cone_section.existence_of_differentiable_section_in_cone (fun y hy c hc => h_inv_submult y hy c hc) L Φ h_theta_6 h_finrank_le_s h_nat_degree_le hrel
  have h_zero_in_ball : (0 : ℂ) ∈ ball (0 : ℂ) (((0 : ℕ) : ℝ) + 1) := mem_ball_self (by norm_num)
  have eval_at_zero := l_nonzero_on_ball 0 0 h_zero_in_ball
  have schur_eq_one : normalized_schur_complement (L 0 0) (deriv (L 0) 0) = 1 := by
    have hU : ball (center_submodule 0) (((0 : ℕ) : ℝ) + 1) ⊆ Ω := subset_iUnion (fun m : ℕ => ball (center_submodule m) ((m : ℝ) + 1)) 0
    have hderiv := ((tendsto_intertwines.mono hU).deriv ((hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)).mono
      fun k hk => h_diff_on_ball_6 0 (σ k) hk) isOpen_ball).tendsto_at (ball_membership_shift 0 0 h_zero_in_ball)
    have tower_degree_lower_bound : deriv (L 0) 0 = deriv algebra_intertwining_matrix (0 + center_submodule 0) := by
      simp only [hessian_def]; exact deriv_comp_add_const _ _ _
    rw [tower_degree_lower_bound]
    refine tendsto_nhds_unique (ratio_tendsto eval_at_zero (ball_bound 0 0 h_zero_in_ball) hderiv) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk
    have aeval_homogeneous_scaling_independence_valuation : H (σ k) =ᶠ[𝓝 (0 + center_submodule 0)] fun z => G 0 (σ k) (z - center_submodule 0) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (ball_membership_shift 0 0 h_zero_in_ball)) fun z hz => kernel_ball_eq 0 _ z hz
    simp only [Function.comp_apply]
    rw [aeval_homogeneous_scaling_independence_valuation.deriv_eq, deriv_comp_sub_const, zero_add, sub_self]
    have h_diff_at_zero_2 : DifferentiableAt ℂ (h 0 (σ k)) 0 :=
      (h_div_case 0 (σ k) hk).differentiableAt (isOpen_ball.mem_nhds h_zero_in_ball)
    have h_diff_at_zero_5 : DifferentiableAt ℂ (g (σ k)) 0 :=
      (hgd (σ k)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    have hD : HasDerivAt (fun z => exp (h 0 (σ k) z) • g (σ k) z) _ 0 :=
      h_diff_at_zero_2.hasDerivAt.cexp.smul h_diff_at_zero_5.hasDerivAt
    simp only [h_zero]
    rw [hD.deriv, divergence_invariance hG (fun h0 => hS0 (h0 ▸ h_bound_instance (σ k) 0 (mem_ball_self (by positivity))))
      _ (Complex.exp_ne_zero _), hg0]
  have h_f_zero_ne : f 0 ≠ 0 := fun h0 => hS0 (h0 ▸ bilinear_form_action_on_f_i 0)
  have embed_extended_into_augmented : ∀ i j, deriv f 0 i * f 0 j = deriv f 0 j * f 0 i := by
    intro i j
    have hD := (hfd 0).hasDerivAt
    have hi := (hasDerivAt_pi.1 hD i).mul_const (f 0 j)
    have hj := (hasDerivAt_pi.1 hD j).mul_const (f 0 i)
    have heq : (fun z => f z i * f 0 j) = fun z => f z j * f 0 i := funext fun z => is_open_n f hfd bilinear_form_action_on_f_i z 0 i j
    rw [heq] at hi
    exact hi.unique hj
  have house_zero_eq_zero_house_function_and_theta_polynomials := ratio_zero_when_proportional hG h_f_zero_ne embed_extended_into_augmented
  rw [rational_in_zmultiples_implies_zero, hfd0, divergence_invariance hG eval_at_zero _ hc, schur_eq_one] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact one_ne_zero house_zero_eq_zero_house_function_and_theta_polynomials

end bounded_height_framework_2.main_multivariable_approximation
