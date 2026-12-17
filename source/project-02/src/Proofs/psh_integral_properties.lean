import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X X' : Type} {n : ℕ}

private lemma integral_monotone_in_g (U : structure_with_polynomial_data X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.top_val g ≤ U.top_val g' := by
  unfold structure_with_polynomial_data.top_val
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma log_norm_sq_is_plurisubharmonic {U : structure_with_polynomial_data X n} {f : X → ℂ} (hf : U.polynomial_growth_holomorphic f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.admissible_data_condition_linear_recurrence_and_polynomial_bounds fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : bounded_height_framework.height_bound_conjectures_2.max_abs_value (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma psh_sum_of_finite_family (l : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (B i)) : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, bound_add_diophantine_approximation_bounds_7, -⟩ := l.weakly_differentiable_of_norm_bounded n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bound_add_diophantine_approximation_bounds_7 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma psh_scalar_multiple (l : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {B : X → ℝ} (h : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B)
    (k : ℕ) : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds ((k : ℝ) • B) := by
  have := psh_sum_of_finite_family l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma psh_implies_quasi_psh (l : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {B : X → ℝ} (h : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) :
    U.is_difference_of_basis_elements B :=
  ⟨B, 0, h, (l.weakly_differentiable_of_norm_bounded n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma quasi_psh_sum (l : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {φ ψ : X → ℝ} (hφ : U.is_difference_of_basis_elements φ)
    (hψ : U.is_difference_of_basis_elements ψ) : U.is_difference_of_basis_elements (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ := l.weakly_differentiable_of_norm_bounded n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', bound_add_diophantine_approximation_bounds_7 _ _ hB hC, bound_add_diophantine_approximation_bounds_7 _ _ hB' hC', by abel⟩

private lemma quasi_psh_difference (l : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {φ ψ : X → ℝ} (hφ : U.is_difference_of_basis_elements φ)
    (hψ : U.is_difference_of_basis_elements ψ) : U.is_difference_of_basis_elements (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ := l.weakly_differentiable_of_norm_bounded n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, bound_add_diophantine_approximation_bounds_7 _ _ hB hC', bound_add_diophantine_approximation_bounds_7 _ _ hB' hC, by abel⟩

private lemma implies_valuation_dimension_and_covering_bounds {U : structure_with_polynomial_data X n} {φ : X → ℝ} (h : U.is_difference_of_basis_elements φ) : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma quasi_psh_transfer_between_domains {n' : ℕ} {U : structure_with_polynomial_data X n} {U' : structure_with_polynomial_data X n'} (h_generic : ∀ B, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → U'.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) {φ : X → ℝ}
    (h : U.is_difference_of_basis_elements φ) : U'.is_difference_of_basis_elements φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', h_generic B hB, h_generic B' hB', rfl⟩

private lemma bounded_on_subdomain {U U' : structure_with_polynomial_data X n} (sym_implies : U'.Ω ⊆ U.Ω) (infimum_related_value : ∀ f, U.polynomial_growth_holomorphic f → U'.polynomial_growth_holomorphic f)
    {B : X → ℝ} (h : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) : U'.admissible_data_condition_linear_recurrence_and_polynomial_bounds B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => infimum_related_value _ (hW i), fun x hx => hpos x (sym_implies hx)⟩

private lemma exists_bounded_approximation_valuation_dimension_and_covering_bounds (l : entropy_admissibility) {d m : ℕ} (W : structure_with_polynomial_data X' n) (hW : W.valid_branch_chart)
    (z : X' → lifting_data_valuation_ring_axioms (d + 2)) (hz : ∀ x, Function.Injective (z x) ∧ z x 0 = 0 ∧ z x 1 = 1) (hm : 0 < m)
    (hr : mth_root_existence W z m) : ∃ θ' : X' → ℝ, W.is_difference_of_basis_elements θ' ∧ ∃ K : ℝ, ∀ x ∈ W.Ω,
      root_element z x / m ≤ θ' x ∧ θ' x ≤ root_element z x / m + K := by
  classical
  choose! r h_root_witness neg_pow_three_inv using hr
  have h_abs_m_eq : (0 : ℝ) < m := by exact_mod_cast hm
  have kernel_nonzero : ∀ i j, i ≠ j → ∀ x ∈ W.Ω, r i j x ≠ 0 := by
    intro i j hij x hx h0
    have h := neg_pow_three_inv i j hij x hx
    rw [h0, zero_pow hm.ne'] at h
    exact hij ((hz x).1 (sub_eq_zero.1 h.symm))
  have hQ : ∀ i j, i ≠ j → ∀ x ∈ W.Ω,
      Real.log (‖r i j x‖ ^ 2) = Real.log (‖z x i - z x j‖ ^ 2) / m := by
    intro i j hij x hx
    have h : ‖z x i - z x j‖ ^ 2 = (‖r i j x‖ ^ 2) ^ m := by
      rw [← neg_pow_three_inv i j hij x hx, norm_pow]
      ring
    rw [h, Real.log_pow (‖r i j x‖ ^ 2) m]
    field_simp
  set a : Fin (d + 1) → X' → ℂ := fun k => r k.succ 0 with ha
  have poly_growth : ∀ k, W.polynomial_growth_holomorphic (a k) := fun k => h_root_witness _ _ (Fin.succ_ne_zero k)
  have analytic_at_squared_norm : ∀ x ∈ W.Ω, squared_norm_sum_main_multivariable_approximation (z x) = ∑ k, (‖a k x‖ ^ 2) ^ m := by
    intro x hx
    have hA : ∀ k : Fin (d + 1), ‖z x k.succ‖ ^ 2 = (‖a k x‖ ^ 2) ^ m := by
      intro k
      have h := neg_pow_three_inv k.succ 0 (Fin.succ_ne_zero k) x hx
      rw [(hz x).2.1, sub_zero] at h
      rw [← h, norm_pow]
      ring
    unfold squared_norm_sum_main_multivariable_approximation
    rw [Fin.sum_univ_succ, (hz x).2.1, norm_zero]
    simp [hA]
  have h_u_pos : ∀ x ∈ W.Ω, 0 < bounded_height_framework.height_bound_conjectures_2.max_abs_value a x := by
    intro x hx
    have h0 : a 0 x ≠ 0 := kernel_nonzero _ _ (Fin.succ_ne_zero 0) x hx
    unfold bounded_height_framework.height_bound_conjectures_2.max_abs_value squared_norm_sum_main_multivariable_approximation
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h0) 2)
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖a k x‖) (Finset.mem_univ 0))
  have hP : ∀ x ∈ W.Ω, eval_at_gen_hom z x / m ≤ Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) ∧
      Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) ≤ eval_at_gen_hom z x / m + Real.log (d + 1) := by
    intro x hx
    have hS := h_u_pos x hx
    have h_finite_support_7 : bounded_height_framework.height_bound_conjectures_2.max_abs_value a x = ∑ k, ‖a k x‖ ^ 2 := rfl
    have h_poly_coeff_nonneg : ∀ k, 0 ≤ ‖a k x‖ ^ 2 := fun k => sq_nonneg _
    have analytic_bound : ∀ k, ‖a k x‖ ^ 2 ≤ bounded_height_framework.height_bound_conjectures_2.max_abs_value a x := fun k => by
      rw [h_finite_support_7]; exact Finset.single_le_sum (fun j _ => h_poly_coeff_nonneg j) (Finset.mem_univ k)
    have energy_approx_eq : eval_at_gen_hom z x = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by rw [eval_at_gen_hom, analytic_at_squared_norm x hx]
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hT : 0 < ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h0 : a 0 x ≠ 0 := kernel_nonzero _ _ (Fin.succ_ne_zero 0) x hx
      exact lt_of_lt_of_le (pow_pos (pow_pos (norm_pos_iff.2 h0) 2) m)
        (Finset.single_le_sum (fun k _ => pow_nonneg (h_poly_coeff_nonneg k) m) (Finset.mem_univ 0))
    have ideal_restriction_norm_bound : ∑ k, (‖a k x‖ ^ 2) ^ m ≤ bounded_height_framework.height_bound_conjectures_2.max_abs_value a x ^ m := by
      rw [hm']
      calc ∑ k, (‖a k x‖ ^ 2) ^ (m' + 1) = ∑ k, (‖a k x‖ ^ 2) ^ m' * ‖a k x‖ ^ 2 := by
            simp only [pow_succ]
        _ ≤ ∑ k, bounded_height_framework.height_bound_conjectures_2.max_abs_value a x ^ m' * ‖a k x‖ ^ 2 := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h_poly_coeff_nonneg k) (analytic_bound k) m') (h_poly_coeff_nonneg k)
        _ = bounded_height_framework.height_bound_conjectures_2.max_abs_value a x ^ (m' + 1) := by rw [← Finset.mul_sum, ← h_finite_support_7, pow_succ]
    have bound_monotone_exponent : bounded_height_framework.height_bound_conjectures_2.max_abs_value a x ^ m / ((d : ℝ) + 1) ^ m' ≤ ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun k => ‖a k x‖ ^ 2)
        (fun k _ => h_poly_coeff_nonneg k) m'
      rw [Finset.card_univ, Fintype.card_fin, ← h_finite_support_7] at h
      rw [hm']
      push_cast at h
      exact h
    have hd : (0 : ℝ) < d + 1 := by positivity
    have hL : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have h1 : Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) ≤ m * Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hT ideal_restriction_norm_bound
    have h2 : m * Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) - m' * Real.log ((d : ℝ) + 1) ≤
        Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by
      have h := Real.log_le_log (by positivity) bound_monotone_exponent
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
      exact h
    have hmm : (m' : ℝ) ≤ m := by rw [hm']; push_cast; linarith
    rw [energy_approx_eq]
    constructor
    · rw [div_le_iff₀ h_abs_m_eq]
      linarith
    · have h3 : m * Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) ≤
          Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1) := by nlinarith
      calc Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) = m * Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) / m := by
            field_simp
        _ ≤ (Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1)) / m := by gcongr
        _ = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) / m + Real.log ((d : ℝ) + 1) := by field_simp
  have admissible_log_height : W.admissible_data_condition_linear_recurrence_and_polynomial_bounds fun x => Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) :=
    ⟨d + 1, a, poly_growth, fun x hx => ⟨h_u_pos x hx, rfl⟩⟩
  refine ⟨fun x => ∑ i, ∑ j ∈ Finset.univ.erase i,
      (Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) - Real.log (‖r i j x‖ ^ 2)), ?_,
    ∑ _i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase _i, Real.log ((d : ℝ) + 1), ?_⟩
  · refine ⟨∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, fun x => Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x),
      ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, fun x => Real.log (‖r i j x‖ ^ 2), ?_, ?_, ?_⟩
    · exact psh_sum_of_finite_family l hW _ fun i _ => psh_sum_of_finite_family l hW _ fun j _ => admissible_log_height
    · exact psh_sum_of_finite_family l hW _ fun i _ => psh_sum_of_finite_family l hW _ fun j hj =>
        log_norm_sq_is_plurisubharmonic (h_root_witness i j (Finset.ne_of_mem_erase hj).symm) (kernel_nonzero i j (Finset.ne_of_mem_erase hj).symm)
    · funext x
      simp [Finset.sum_apply, Finset.sum_sub_distrib]
  · intro x hx
    dsimp only
    have fiber_product_construction : (∑ i, ∑ j ∈ Finset.univ.erase i,
        (Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) - Real.log (‖r i j x‖ ^ 2))) = root_element z x / m +
        ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, (Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) - eval_at_gen_hom z x / m) := by
      rw [root_element, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hQ i j (Finset.ne_of_mem_erase hj).symm x hx]
      ring
    rw [fiber_product_construction]
    constructor
    · have h := Finset.sum_nonneg fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j
        (_ : j ∈ Finset.univ.erase i) => sub_nonneg.2 (hP x hx).1
      linarith
    · have h := Finset.sum_le_sum fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j
        (_ : j ∈ Finset.univ.erase i) => (by linarith [(hP x hx).2] :
          Real.log (bounded_height_framework.height_bound_conjectures_2.max_abs_value a x) - eval_at_gen_hom z x / m ≤ Real.log ((d : ℝ) + 1))
      linarith

private lemma pullback_finite_integral_bound (l : entropy_admissibility) {e : ℕ} {U V : structure_with_polynomial_data X n} {J : X → ℂ} {π : X' → X}
    (hU : U.connected_branch_chart) (hUV : U.graded_automorphism V J) (hπ : U.degree_d_covering π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (top_val_eq : U.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (h_theta_2 : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).top_val (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, h_cover_23, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, h_cover_10, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [h_cover_23 _ hg]
  calc (U.pull π).top_val (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).top_val (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine integral_monotone_in_g _ fun z hz => ?_
        by_cases left_kernel_of_one_minus_eps : J (π z) = 0
        · simp [left_kernel_of_one_minus_eps]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 left_kernel_of_one_minus_eps) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [h_theta_2 z hz])
    _ = U.top_val (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := h_cover_10 _
    _ ≤ U.top_val (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine integral_monotone_in_g _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold structure_with_polynomial_data.top_val
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) top_val_eq

theorem prop_d_main_implication : prop_d_hypothesis_chain := by
  intro l c zero_set_degree_bound_degree_bounds_and_linear_dependence indexed_family_indep n d m e X X' _ _ U V J y κ π hU hy hκ top_val_eq hUV hπ hm hroots
  have hUs : U.valid_branch_chart := hU.1
  have hVs : V.valid_branch_chart := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, sym_implies, -⟩ := hUV.2.2.1
    rw [sym_implies]
    exact fun x hx => hx.1
  have holomorphic_growth : V.polynomial_growth_holomorphic J := hUV.2.2.2.2.1
  have j_squared_eq_neg_one : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨-, -, left_kernel_prop, hcov⟩ := l.change (n + 1) X U V J hU hUV
  obtain ⟨h_covering_9, -, cov_bound, -, -⟩ := hcov X' π e hπ
  obtain ⟨cover_witness, -, -, -, h_cover_property, -, -, -, -, -⟩ := l.cover (n + 1) X X' U π e hUs hπ
  obtain ⟨hWs, -, -, h_cover_result_3, -, -, -, -, -, -⟩ := l.cover (n + 1) X X' V π e hVs h_covering_9
  obtain ⟨-, h_y_prop_2, h_theta_le, -, -, -⟩ := indexed_family_indep (n + 1) d X U y hUs hy
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  obtain ⟨θ', bounded_approx_theta, K, h_theta_2⟩ := exists_bounded_approximation_valuation_dimension_and_covering_bounds l (U.pull π) cover_witness (y ∘ π)
    (fun x => hy.2.1 (π x)) hm hroots
  have h_basis_diff : (V.pull π).is_difference_of_basis_elements θ' :=
    quasi_psh_transfer_between_domains (fun B hB => bounded_on_subdomain hWU cov_bound hB) bounded_approx_theta
  have h_pull_is_diff_2 : (V.pull π).is_difference_of_basis_elements (κ ∘ π) := by
    obtain ⟨B, B', hB, hB', h_witness_145⟩ := hκ
    refine ⟨B ∘ π, B' ∘ π, bounded_on_subdomain hWU cov_bound (h_cover_property B hB),
      bounded_on_subdomain hWU cov_bound (h_cover_property B' hB'), ?_⟩
    rw [h_witness_145]
    rfl
  have anti_commute : (V.pull π).admissible_data_condition_linear_recurrence_and_polynomial_bounds fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    log_norm_sq_is_plurisubharmonic (h_cover_result_3 J holomorphic_growth) fun z hz => j_squared_eq_neg_one _ hz
  have h_alg_hom_2 : (V.pull π).is_difference_of_basis_elements fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z :=
    quasi_psh_difference l hWs (quasi_psh_difference l hWs h_pull_is_diff_2 (psh_implies_quasi_psh l hWs anti_commute)) h_basis_diff
  have h_continuous_7 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (V.pull π).Ω :=
    ((l.weakly_differentiable_of_norm_bounded (n + 1) X' (V.pull π) hWs).2.2.2.2.2.2.2.2 _ (implies_valuation_dimension_and_covering_bounds h_alg_hom_2)).1
  have finite_integral_bound := pullback_finite_integral_bound l hU hUV hπ (top_val_eq (1 / m) (by positivity)) (θ' := θ')
    (fun z hz => by
      have h : root_element y (π z) / m ≤ θ' z := (h_theta_2 z hz).1
      calc 1 / (m : ℝ) * root_element y (π z) = root_element y (π z) / m := by ring
        _ ≤ θ' z := h) h_continuous_7
  have hv_mem : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation κ := left_kernel_prop κ (implies_valuation_dimension_and_covering_bounds hκ)
  have h_kernel_nonzero_5 : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (root_element y) := left_kernel_prop _ (implies_valuation_dimension_and_covering_bounds h_y_prop_2)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 X' (V.pull π) hWs,
    ((zero_set_degree_bound_degree_bounds_and_linear_dependence n X V hVs).1 κ hv_mem).1, ((zero_set_degree_bound_degree_bounds_and_linear_dependence n X V hVs).1 _ h_kernel_nonzero_5).1,
    c.cond_implication_g_2 n X' (V.pull π) _ hWs h_continuous_7 finite_integral_bound] with L h_lv_zero three_div_sqrt_t moller_char_formula h_log_bound_29 h_extend_scalars_2
  obtain ⟨h_obtained_17, h_second_component_20, -, -, -, h_32, -, -⟩ := h_lv_zero
  obtain ⟨hCs, -, -, h_cs_bound, h_sqrt_bound_3, -, -, -⟩ := three_div_sqrt_t
  have hC : (V.pull π).line_chart L = (V.line_chart L).pull π := rfl
  have covering_structure : (V.line_chart L).degree_d_covering π e := ⟨fun x hx => h_covering_9.1 x hx.1, fun x hx => h_covering_9.2 x hx.1⟩
  obtain ⟨-, h_homomorphism_result, -, -, -, h_cover_4, -, -, -, -⟩ := l.cover 1 X X' (V.line_chart L) π e h_obtained_17 covering_structure
  obtain ⟨-, -, -, -, h_degree_bound_22⟩ := l.degree X (V.line_chart L) h_obtained_17
  obtain ⟨-, degree_property_2, h_degree_4, -, h_degree_result_2⟩ := l.degree X' ((V.pull π).line_chart L) hCs
  obtain ⟨-, -, -, -, -, -, h_diff_witness, -, -⟩ := l.weakly_differentiable_of_norm_bounded 1 X' ((V.pull π).line_chart L) hCs
  set C := (V.pull π).line_chart L with h_c_def_3
  have eval2_hom_comp : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (κ ∘ π) := by rw [hC]; exact h_cover_4 κ (h_32 κ hv_mem)
  have h_card_bound_40 : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (root_element y ∘ π) := by rw [hC]; exact h_cover_4 _ (h_32 _ h_kernel_nonzero_5)
  have is_diff_of_basis : C.is_difference_of_basis_elements θ' := quasi_psh_transfer_between_domains h_sqrt_bound_3 h_basis_diff
  have hJC : C.admissible_data_condition_linear_recurrence_and_polynomial_bounds fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := h_sqrt_bound_3 _ anti_commute
  have h_is_diff_basis : C.is_difference_of_basis_elements fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    quasi_psh_sum l hCs (quasi_psh_difference l hCs (quasi_psh_transfer_between_domains h_sqrt_bound_3 h_pull_is_diff_2)
      (psh_implies_quasi_psh l hCs hJC)) (psh_implies_quasi_psh l hCs (psh_scalar_multiple l hCs h_diff_witness n))
  have adjoin_finite_rank_eq : C.frame_degree (κ ∘ π) = e * V.limit_valuation κ := by
    rw [hC, (h_degree_bound_22 κ (h_32 κ hv_mem)).2.2.2 X' π e covering_structure, moller_char_formula]
  have h_theta_prop_4 : C.frame_degree (root_element y ∘ π) = e * V.limit_valuation (root_element y) := by
    rw [hC, (h_degree_bound_22 _ (h_32 _ h_kernel_nonzero_5)).2.2.2 X' π e covering_structure, h_log_bound_29]
  have h_degree_bound_56 : C.frame_degree (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    h_degree_4 (J ∘ π) (h_cs_bound _ (h_cover_result_3 J holomorphic_growth)) fun z hz => j_squared_eq_neg_one _ hz.1
  have h_seventh_component : C.frame_degree C.α = e * V.degree_2 := by
    rw [degree_property_2, hC, h_homomorphism_result, h_second_component_20]
    push_cast
    ring
  have hJt : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := implies_valuation_dimension_and_covering_bounds (psh_implies_quasi_psh l hCs hJC)
  have hαt : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((n : ℝ) • C.α) :=
    implies_valuation_dimension_and_covering_bounds (psh_implies_quasi_psh l hCs (psh_scalar_multiple l hCs h_diff_witness n))
  have h_adjoin_rank : C.frame_degree (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.limit_valuation κ + e * n * V.degree_2 := by
    have h1 := ((h_degree_result_2 _ (Submodule.sub_mem _ eval2_hom_comp hJt)).2.2.1 _ hJt).1
    have h2 := ((h_degree_result_2 _ (Submodule.sub_mem _ eval2_hom_comp hJt)).2.2.1 _ hαt).1
    have h3 := (h_degree_result_2 _ (implies_valuation_dimension_and_covering_bounds (psh_implies_quasi_psh l hCs h_diff_witness))).2.1 n
    rw [sub_add_cancel, adjoin_finite_rank_eq, h_degree_bound_56] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, h_seventh_component]
    linarith
  have h_measure_bound_4 : C.Le θ' ((1 / (m : ℝ)) • (root_element y ∘ π)) := ⟨K, fun z hz => by
    have h : θ' z ≤ root_element y (π z) / m + K := (h_theta_2 z (hWU hz.1)).2
    calc θ' z ≤ root_element y (π z) / m + K := h
      _ = ((1 / (m : ℝ)) • (root_element y ∘ π)) z + K := by simp [div_eq_inv_mul]⟩
  have h_adjoin_rank_bound : C.frame_degree θ' ≤ e * V.limit_valuation (root_element y) / m := by
    have h1 := ((h_degree_result_2 _ (implies_valuation_dimension_and_covering_bounds is_diff_of_basis)).2.2.1 _ (Submodule.smul_mem _ (1 / (m : ℝ)) h_card_bound_40)).2 h_measure_bound_4
    rw [(h_degree_result_2 _ h_card_bound_40).2.1, h_theta_prop_4] at h1
    calc C.frame_degree θ' ≤ 1 / (m : ℝ) * (e * V.limit_valuation (root_element y)) := h1
      _ = e * V.limit_valuation (root_element y) / m := by ring
  have c_le_theta : C.Le 0 θ' := by
    obtain ⟨K₀, hK₀⟩ := h_theta_le
    refine ⟨K₀ / m, fun z hz => ?_⟩
    have h1 : root_element y (π z) / m ≤ θ' z := (h_theta_2 z (hWU hz.1)).1
    have h2 : 0 ≤ (root_element y (π z) + K₀) / m := div_nonneg (hK₀ _ (hVU hz.1)) (Nat.cast_nonneg m)
    rw [add_div] at h2
    show (0 : ℝ) ≤ θ' z + K₀ / m
    linarith
  have top_val_exp_bound_2 : C.top_val (fun z => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) z - 1 * θ' z))) < ⊤ := by
    convert h_extend_scalars_2 using 4 with z
    ring_nf
  have hadj := c.adjunction X' C _ θ' 1 hCs h_is_diff_basis is_diff_of_basis c_le_theta zero_le_one top_val_exp_bound_2
  rw [h_adjoin_rank] at hadj
  have key : (e : ℝ) * (n * V.degree_2 + (V.limit_valuation κ - 2 * V.limit_valuation (root_element y) / m)) =
      e * V.limit_valuation κ + e * n * V.degree_2 - 2 * (e * V.limit_valuation (root_element y) / m) := by ring
  rw [key]
  linarith

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
