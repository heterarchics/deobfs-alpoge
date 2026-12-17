import Mathlib
import Proofs.smoothness_perturbation_envelope

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K.smoothness_algebra

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ X] in
theorem condition_monotone_in_alpha {C : auxiliary_sequence_data X} {α α' : ℕ} {ξ : X → X →L[ℝ] X} (h : frame_structure_lift_frame_transfer C α ξ) (hα : α ≤ α') :
    frame_structure_lift_frame_transfer C α' ξ := by
  obtain ⟨ρ, h1, h2⟩ := h.D_orthogonal_to_basis
  exact ⟨h.smooth, h.bij, fun g hg e => .mono hα (h.frame g hg e), ⟨ρ, .mono hα h1, h2⟩, h.sep⟩

theorem curve_decomposition_on_zero_set (h1 : threshold_at_least_one_diophantine_approximation) (h_abs_bound_3 : zero_bound_transfer) (h2b : implicit_function_bound) (c_lt_two_pow : frame_transfer_lift_frame_transfer) (inv_k_sq_cancel : local_diffeomorphism_consequences) (h5 : analytic_prop_bundle) (C : auxiliary_sequence_data X)
    (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F' : X → V) (E : Finset X)
    (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2) (hb : Monotone b)
    (h_uniform_zero_bound : uniform_zero_bound C b) (hN : frame_structure_lift_frame_transfer C α ξ) (hFI : complex_factorization C α ξ K c) (hF : weakly_constructible C α F')
    (hdim : finrank ℝ V + 1 = finrank ℝ X) (power_bound_property : Set X) (hKc : IsCompact power_bound_property) (hKU : power_bound_property ⊆ C.U)
    (z_in_closed_ball : ∀ x ∈ C.U, F' x = 0 → x ∈ power_bound_property)
    (hinj : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ F' x ζ = 0 → fderiv ℝ c x ζ = 0 → ζ = 0)
    (hE : ∀ x ∈ E, x ∈ C.U ∧ F' x = 0 ∧ Function.Surjective (fderiv ℝ F' x)) :
    ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b (M ^ 9) ∧
      (∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x) ∧
      ∀ j, ContinuousOn (σ j) (Icc (a j) (a' j)) ∧
        (∀ t ∈ Icc (a j) (a' j), σ j t ∈ C.U ∧ F' (σ j t) = 0) ∧
        ∃ (κ' type_var : ℝ → ℂ) (Φ Φ' : ℝ → ℝ), ∀ t ∈ Ioo (a j) (a' j),
          HasDerivAt (fun s => c (σ j s)) (κ' t) t ∧ HasDerivAt κ' (type_var t) t ∧ κ' t ≠ 0 ∧
          HasDerivAt Φ (Φ' t) t ∧ |(type_var t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ α * K + 3 := by
  classical
  obtain ⟨μ, A, k, g, hk, h_mu_prop_2, hμ, hA, hg, h_homogeneous_2⟩ := hFI.ex
  have hS := hN.smooth
  obtain ⟨t, ht, h_intro_46⟩ := ((h1 X C).2.2.1 V (α + α) (fun x => (fderiv ℝ F' x).comp (ξ x))
    (fun e => deriv_composition_smoothness h1 hN hF e)).2 hdim
  obtain ⟨N, card_def_2⟩ : ∃ N, N = M ^ 3 := ⟨_, rfl⟩
  have alpha_le_n : 2 * α ≤ N := by rw [card_def_2]; nlinarith
  have h_pow_bound_2 : weakly_constructible C (6 * N) t := vector_smoothness_degree_monotone ht (by
    calc finrank ℝ X * (α + α) ≤ M * (3 * M ^ 2 + 3 * M ^ 2) := by gcongr
      _ = 6 * N := by rw [card_def_2]; ring)
  set T : X → X := fun x => ξ x (t x) with hT
  have valuation_subring_integral : ∀ x, fderiv ℝ F' x (T x) = 0 := fun x => (h_intro_46 x).1
  have h_30 : ∀ x ∈ E, T x ≠ 0 := by
    intro x hx h0
    obtain ⟨hU, -, hs⟩ := hE x hx
    have : t x ≠ 0 := (h_intro_46 x).2.1 (hs.comp (hN.bij x hU).2)
    exact this ((hN.bij x hU).1 (by rw [map_zero]; exact h0))
  have h_transpose_eq : ∀ x ∈ E, A x (T x) ≠ 0 := fun x hx h0 =>
    h_30 x hx (hinj x (hE x hx).1 _ (valuation_subring_integral x) (by rw [(hμ x (hE x hx).1).2, h0, mul_zero]))
  obtain ⟨u, hu, u_exists_x⟩ := nonvanishing_derivative_existence_smoothness_algebra h1 hN T E fun x hx => ⟨(hE x hx).1, h_30 x hx⟩
  obtain ⟨l, -, -, hl⟩ := exists_close_index E (fun x => (A x (T x)).re) (fun x => -(A x (T x)).im)
    (fun x hx => by
      by_contra hc
      push Not at hc
      exact h_transpose_eq x hx (Complex.ext hc.1 (by simpa using hc.2))) 1 one_pos
  set w : ℂ := 1 + l * Complex.I with hw
  have hw0 : w ≠ 0 := fun h => by simpa [hw] using congrArg Complex.re h
  set a : X → ℂ := fun x => w * A x (T x) with ha
  have h_root_set : ∀ x ∈ E, (a x).re ≠ 0 := fun x hx => by
    have := hl x hx
    simpa [ha, hw, sub_eq_add_neg] using this
  have h_in_annihilator : weakly_constructible C (7 * N) a := by
    have e1 : weakly_constructible C (α + 6 * N) (fun x => A x (T x)) :=
      (h1 X C).2.2.2.2.2.1 ℂ α (6 * N) (fun x => (A x).comp (ξ x)) t hA h_pow_bound_2
    exact vector_smoothness_degree_monotone ((h1 X C).2.2.2.2.2.2 0 _ (fun _ => w) _ (fun l => .const _) e1) (by omega)
  set integrality_condition_galois_lattice_torsion : X → ℝ := fun x => fderiv ℝ u x (T x) with h_dual_deriv_2
  set transcendence_basis_witness : X → ℂ := fun x => fderiv ℝ a x (T x) with algebra_map_prod
  set Dg : Fin k → X → ℝ := fun i x => fderiv ℝ (g i) x (T x) with h_valuation_bound_5
  have hR := (h1 X C).2.2.2.2.1
  have hC := (h1 X C).2.2.2.1
  have hermitian_mono : hermitian_complex_structure C (8 * N) integrality_condition_galois_lattice_torsion := .mono (by omega) ((hR _ _).1 (deriv_composition_smoothness_general h1 hN (scalar_smooth_implies_vector_smooth h1 hu) h_pow_bound_2))
  have hermitian_struct : ∀ i, hermitian_complex_structure C (8 * N) (Dg i) := fun i =>
    .mono (by omega) ((hR _ _).1 (deriv_composition_smoothness_general h1 hN (scalar_smooth_implies_vector_smooth h1 (hg i).1) h_pow_bound_2))
  have h_weakly_constructible : weakly_constructible C (14 * N) transcendence_basis_witness := vector_smoothness_degree_monotone (deriv_composition_smoothness_general h1 hN h_in_annihilator h_pow_bound_2) (by omega)
  obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := (hC _ _).1 h_in_annihilator
  obtain ⟨moller_column_decomposition, modular_difference_expression_derivative⟩ := (hC _ _).1 h_weakly_constructible
  obtain ⟨transcendence_valuation_approximation, h_bounded_6⟩ := hKc.exists_bound_of_continuousOn (f := u)
    ((((h1 X C).1 hS ℝ 1 u (scalar_smooth_implies_vector_smooth h1 hu)).continuousOn).mono hKU)
  set ψ : X → ℝ := fun x => (a x).re * (transcendence_basis_witness x).im + (-1) * ((a x).im * (transcendence_basis_witness x).re) with hψ
  set χ : X → ℝ := fun x => ((a x).re * (a x).re + (a x).im * (a x).im) * integrality_condition_galois_lattice_torsion x with hχ
  have hns : ∀ x, (a x).re ≠ 0 → (a x).re * (a x).re + (a x).im * (a x).im ≠ 0 := fun x hx => by
    have := mul_self_pos.2 hx
    have := mul_self_nonneg (a x).im
    linarith
  obtain ⟨η, h_cc_nonzero, eta_le_one_2, hη⟩ := exists_close_index (E ×ˢ (Finset.univ : Finset (Option (Fin k))))
    (fun y => y.2.elim (ψ y.1) fun i => Dg i y.1) (fun y => y.2.elim (-χ y.1) fun _ => -integrality_condition_galois_lattice_torsion y.1)
    (fun y hy => by
      have hy1 := (Finset.mem_product.1 hy).1
      right
      rcases y with ⟨x, _ | i⟩
      · exact neg_ne_zero.2 (mul_ne_zero (hns x (h_root_set x hy1)) (u_exists_x x hy1))
      · exact neg_ne_zero.2 (u_exists_x x hy1))
    (1 / (2 * (|transcendence_valuation_approximation| + 1) * (k + 1))) (by positivity)
  have valuation_approx_bound_2 : 2 * η * |transcendence_valuation_approximation| * (k + 1) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at eta_le_one_2
    have : (0 : ℝ) ≤ η * (k + 1) := by positivity
    nlinarith
  set P : X → ℝ := fun x => integrality_condition_galois_lattice_torsion x * (a x).re * (ψ x + (-η) * χ x) * ∏ i, (Dg i x + (-η) * integrality_condition_galois_lattice_torsion x) with hP
  have h_closed_ball_prop : hermitian_complex_structure C (M ^ 7) P := by
    have p1 : hermitian_complex_structure C (22 * N) ψ := .mono (by omega) (linear_combination_preserves_smoothness (.mul imaginary_part_inequality modular_difference_expression_derivative) (.mul main_implication_one_holds_number_theoretic_transfer moller_column_decomposition) (-1))
    have p2 : hermitian_complex_structure C (22 * N) χ := .mono (by omega) (.mul (.add (.mul imaginary_part_inequality imaginary_part_inequality) (.mul main_implication_one_holds_number_theoretic_transfer main_implication_one_holds_number_theoretic_transfer)) hermitian_mono)
    refine .mono ?_ (.mul (.mul (.mul hermitian_mono imaginary_part_inequality) (linear_combination_preserves_smoothness p1 p2 (-η)))
      (product_preserves_smoothness fun i => linear_combination_preserves_smoothness (hermitian_struct i) hermitian_mono (-η)))
    have lam_ge_hundred : 100 ≤ M ^ 2 := by nlinarith
    calc 8 * N + 7 * N + 22 * N + k * (8 * N) = (37 + 8 * k) * N := by ring
      _ ≤ (M ^ 2 * M ^ 2) * N := Nat.mul_le_mul_right _ (by nlinarith)
      _ = M ^ 7 := by rw [card_def_2]; ring
  have h_one_le_prod : ∀ x ∈ E, P x ≠ 0 := fun x hx => by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (u_exists_x x hx) (h_root_set x hx)) ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    · have := hη (x, none) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
    · have := hη (x, some i) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
  have poly_bound : 3 * M ^ 2 + 3 ≤ M ^ 7 := by
    have : M ^ 7 = M ^ 5 * M ^ 2 := by ring
    have h5 : 10 ≤ M ^ 5 := le_trans hM (Nat.le_self_pow (by norm_num) M)
    nlinarith
  have pow_inequality : 10 * M ^ 7 ≤ M ^ 8 := by rw [pow_succ' M 7]; exact Nat.mul_le_mul_right _ hM
  have h_height_bound_36 : 10 * M ^ 8 ≤ M ^ 9 := by rw [pow_succ' M 8]; exact Nat.mul_le_mul_right _ hM
  have hN2 : frame_structure_lift_frame_transfer (C.implies_loc P) (M ^ 8) ξ :=
    condition_monotone_in_alpha ((c_lt_two_pow X X C α ξ hα2 hN).1 _ P h_closed_ball_prop).1 (by omega)
  have nat_le_mul_bound : bounded_zero_count (C.implies_loc P) (M ^ 8) (b (M ^ 8 + M ^ 7 + 3)) :=
    (h_abs_bound_3 X X (C.implies_loc P) (C.implies_loc P) _).2.2.1 hN2.smooth ((h2b X C b _ hS).2.1 P h_closed_ball_prop h_uniform_zero_bound) (M ^ 8)
      (le_trans hX (Nat.le_self_pow (by norm_num) M))
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F' y, u y)) x ζ = (fderiv ℝ F' x ζ, fderiv ℝ u x ζ) := by
    intro x hx ζ
    rw [(smooth_implies_differentiable_smoothness_algebra h1 hS hF hx).fderiv_prodMk (smooth_implies_differentiable_smoothness_algebra h1 hS (scalar_smooth_implies_vector_smooth h1 hu) hx)]; rfl
  have hPx : ∀ x, P x ≠ 0 → integrality_condition_galois_lattice_torsion x ≠ 0 ∧ (a x).re ≠ 0 ∧ ψ x + (-η) * χ x ≠ 0 ∧
      ∀ i, Dg i x + (-η) * integrality_condition_galois_lattice_torsion x ≠ 0 := fun x hx =>
    ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hx),
      fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (Finset.mem_univ _)⟩
  have h_local_analytic_frac : local_diffeomorphism (C.implies_loc P).U (fun x => (F' x, u x)) := by
    refine ⟨hN2.smooth.1, ((h1 X C).1 hS _ α _ (pair_vector_smoothness hF
      (vector_smoothness_degree_monotone (scalar_smooth_implies_vector_smooth h1 hu) (by omega)))).mono fun x hx => hx.1, fun x hx => ?_⟩
    have hD := (hPx x hx.2).1
    have height_of_finite_family_nonneg : t x ≠ 0 := fun h => hD (by simp [h_dual_deriv_2, hT, h])
    have hs : Function.Surjective (fderiv ℝ F' x) :=
      Function.Surjective.of_comp (g := ξ x) ((h_intro_46 x).2.2 height_of_finite_family_nonneg)
    have hsur : Function.Surjective (fderiv ℝ (fun y => (F' y, u y)) x) := by
      rintro ⟨v, r⟩
      obtain ⟨ζ, hζ⟩ := hs v
      refine ⟨ζ + ((r - fderiv ℝ u x ζ) / integrality_condition_galois_lattice_torsion x) • T x, ?_⟩
      rw [hfd x hx.1, map_add, map_add, map_smul, map_smul, valuation_subring_integral, hζ, smul_zero, add_zero]
      congr 1
      show fderiv ℝ u x ζ + (r - fderiv ℝ u x ζ) / integrality_condition_galois_lattice_torsion x * integrality_condition_galois_lattice_torsion x = r
      field_simp
      ring
    refine ⟨?_, hsur⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun y => (F' y, u y)) x).toLinearMap)
      (by rw [finrank_prod, finrank_self, hdim])).2 hsur
  obtain ⟨n, a0, a1, σ, hn, hσ, hcov⟩ := h5 X V (C.implies_loc P) (M ^ 8) _ ξ F' u E hN2 nat_le_mul_bound
    (fun l => scalar_mult_preserves_smoothness P (.mono (by omega) (hF l))) h_local_analytic_frac fun x hx =>
      ⟨⟨(hE x hx).1, h_one_le_prod x hx⟩, (hE x hx).2.1⟩
  refine ⟨n, a0, a1, σ, hn.trans (hb (by omega)), hcov, fun j => ?_⟩
  have existence_special_eigenvector : ∀ s ∈ Icc (a0 j) (a1 j), σ j s ∈ C.U ∧ P (σ j s) ≠ 0 ∧ F' (σ j s) = 0 ∧ u (σ j s) = s := by
    intro s hs
    obtain ⟨e1, e2⟩ := (hσ j).2 s hs
    exact ⟨e1.1, e1.2, by simpa using congrArg Prod.fst e2, by simpa using congrArg Prod.snd e2⟩
  refine ⟨(hσ j).1, fun s hs => ⟨(existence_special_eigenvector s hs).1, (existence_special_eigenvector s hs).2.2.1⟩, ?_⟩
  set ζ : ℝ → X := fun s => (integrality_condition_galois_lattice_torsion (σ j s))⁻¹ • T (σ j s) with hζ
  have fderiv_of_smooth_map_differentiable : ∀ s ∈ Ioo (a0 j) (a1 j), HasDerivAt (σ j) (ζ s) s := by
    intro s hs
    obtain ⟨z, coordinate_satisfies_H, hz2⟩ := (inv_k_sq_cancel X _ _ _ h_local_analytic_frac).2.1 _ _ _ _ _ (hσ j) s hs
    obtain ⟨e1, e2, -, -⟩ := existence_special_eigenvector s (Ioo_subset_Icc_self hs)
    have : z = ζ s := (h_local_analytic_frac.2.2 _ ⟨e1, e2⟩).1 (by
      rw [hz2, hfd _ e1, hζ]
      simp only [map_smul, valuation_subring_integral, smul_zero]
      congr 1
      exact (inv_mul_cancel₀ (hPx _ e2).1).symm)
    exact this ▸ coordinate_satisfies_H
  obtain ⟨type_var, Φ, Φ', h_smoothness_bound⟩ := complex_product_smoothness_bound (a0 j) (a1 j) K |transcendence_valuation_approximation| η k (fun s => μ (σ j s))
    (fun s => fderiv ℝ μ (σ j s) (ζ s)) (fun s => a (σ j s)) (fun s => fderiv ℝ a (σ j s) (ζ s))
    (fun s => integrality_condition_galois_lattice_torsion (σ j s)) (fun s => fderiv ℝ integrality_condition_galois_lattice_torsion (σ j s) (ζ s)) w⁻¹ (fun i s => g i (σ j s))
    (fun i s => fderiv ℝ (g i) (σ j s) (ζ s)) h_cc_nonzero.le (inv_ne_zero hw0) valuation_approx_bound_2 fun s hs => by
      obtain ⟨e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := existence_special_eigenvector s (Ioo_subset_Icc_self hs)
      obtain ⟨p1, p2, main_composite_result_height_bounds, primrec2_pair_fst⟩ := hPx _ e2
      refine ⟨(h_mu_prop_2.differentiableAt (hS.1.mem_nhds e1)).hasFDerivAt.comp_hasDerivAt s (fderiv_of_smooth_map_differentiable s hs),
        (smooth_implies_differentiable_smoothness_algebra h1 hS h_in_annihilator e1).hasFDerivAt.comp_hasDerivAt s (fderiv_of_smooth_map_differentiable s hs),
        (smooth_implies_differentiable_smoothness_algebra h1 hS (scalar_smooth_implies_vector_smooth h1 hermitian_mono) e1).hasFDerivAt.comp_hasDerivAt s (fderiv_of_smooth_map_differentiable s hs),
        (hμ _ e1).1, p2, p1, h_homogeneous_2 _ e1 _, ?_, ?_, fun i => ⟨(smooth_implies_differentiable_smoothness_algebra h1 hS (scalar_smooth_implies_vector_smooth h1 (hg i).1)
          e1).hasFDerivAt.comp_hasDerivAt s (fderiv_of_smooth_map_differentiable s hs), ?_, (hg i).2 _ e1⟩⟩
      · intro h
        apply main_composite_result_height_bounds
        have hn := hns _ p2
        have e : fderiv ℝ a (σ j s) (ζ s) = (integrality_condition_galois_lattice_torsion (σ j s))⁻¹ • transcendence_basis_witness (σ j s) := map_smul _ _ _
        simp only [e, Complex.div_im, Complex.normSq_apply, Complex.smul_im, Complex.smul_re,
          smul_eq_mul] at h
        simp only [hψ, hχ]
        rw [← h]
        generalize (a (σ j s)).re * (a (σ j s)).re + (a (σ j s)).im * (a (σ j s)).im = n0 at hn ⊢
        field_simp
        ring
      · have := h_bounded_6 _ (z_in_closed_ball _ e1 phi_preserves_sum_condition)
        rw [bounded_rational_projection_from_linear_map, Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      · intro h
        apply primrec2_pair_fst i
        have e : fderiv ℝ (g i) (σ j s) (ζ s) = (integrality_condition_galois_lattice_torsion (σ j s))⁻¹ * Dg i (σ j s) := map_smul _ _ _
        simp only [e] at h
        rw [← h]
        field_simp
        ring
  refine ⟨fun s => w⁻¹ * μ (σ j s) * a (σ j s) / (integrality_condition_galois_lattice_torsion (σ j s) : ℂ), type_var, Φ, Φ', fun s hs => ?_⟩
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi, field_extension_rational_function_closure⟩ := h_smoothness_bound s hs
  obtain ⟨e1, e2, -, -⟩ := existence_special_eigenvector s (Ioo_subset_Icc_self hs)
  refine ⟨?_, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi, field_extension_rational_function_closure.trans ?_⟩
  · have hc : DifferentiableAt ℝ c (σ j s) :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds e1)
    refine (hc.hasFDerivAt.comp_hasDerivAt s (fderiv_of_smooth_map_differentiable s hs)).congr_deriv ?_
    rw [(hμ _ e1).2, hζ]
    have hq : (integrality_condition_galois_lattice_torsion (σ j s) : ℂ) ≠ 0 := by exact_mod_cast (hPx _ e2).1
    simp only [map_smul, ha, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  · have : (k : ℝ) ≤ α := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) K)
    linarith

end bounded_height_finiteness.K.smoothness_algebra
