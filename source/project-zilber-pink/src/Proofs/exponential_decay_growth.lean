import Proofs.rational_approximation_embedding

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
open almost_complex_lattice_automorphic.H
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem exponential_decay_bound_local_invertibility_and_analytic_estimates (sys : uniform_growth_bound) (analytic_nullstellensatz_bound : exponential_decay_bound_transcendence_main_hypotheses) {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (hb : D.Base 3 θ 𝒯) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ D.X, Real.exp (-(C * (1 + ‖y‖))) ≤ product_norm_ratio_sum D θ 𝒯 y := by
  obtain ⟨𝒞, fin, block_to_move_alt, -⟩ := hb.low
  have k : ∀ᶠ C : ℝ in atTop, ∀ c ∈ 𝒞, ∀ y ∈ D.X, ∀ γ ∈ D.tag_of 3, multiplicative_action_instance γ y ∈ c.set →
      Real.exp (-(C * (1 + ‖y‖))) ≤ product_norm_ratio_sum D θ 𝒯 y := (eventually_all_finite fin).2 fun c _ => by
    obtain ⟨C₁, h1⟩ := sys D c
    obtain ⟨C₂, p2, h2⟩ := analytic_nullstellensatz_bound D κ θ 𝒯 hb c
    filter_upwards [eventually_ge_atTop (C₂ * (1 + C₁))] with C hC y hy γ hγ m
    rw [← H_invariance_under_gamma hb hy hγ]
    refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans (h2 _ m).1
    have a := mul_le_mul_of_nonneg_left (h1 y hy γ (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ) m) p2.le
    have b := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 1 + ‖y‖)
    linarith [mul_nonneg p2.le (norm_nonneg y)]
  obtain ⟨C, C0, hC⟩ := ((eventually_gt_atTop 0).and k).exists
  exact ⟨C, C0, fun y hy => let ⟨γ, hγ, c, hc, m⟩ := block_to_move_alt y hy; hC c hc y hy γ hγ m⟩

theorem implies_main_from_growth_holds : implies_main_from_growth := fun _ reduction_and_square_imply_opaque_property sys analytic_nullstellensatz_bound D κ _ θ 𝒯 hb m => by
  obtain ⟨𝒞, fin, to_onnf_abbrev, block_to_move_alt⟩ := reduction_and_square_imply_opaque_property D
  obtain ⟨C, C0, low⟩ := exponential_decay_bound_local_invertibility_and_analytic_estimates sys analytic_nullstellensatz_bound hb
  have k : ∀ᶠ k : ℕ in atTop, ∀ c ∈ 𝒞, ∃ α, character_span_and_polynomial_separation D k.factorial α ∧ ∀ y ∈ D.X, y ∈ c.set →
      1 / ((k : ℝ) + 1) * product_norm_ratio_sum D θ 𝒯 y ≤ product_norm_ratio_sum D θ 𝒯 (map_submodule_by_linear D α y) ^ m := (eventually_all_finite fin).2 fun c hc => by
    obtain ⟨C₂, p2, h2⟩ := analytic_nullstellensatz_bound D κ θ 𝒯 hb c
    obtain ⟨α, B, iso, hB⟩ := measure_polynomial_expansion (to_onnf_abbrev c hc) (ε := ((m + 1) * C * C₂)⁻¹) (by positivity)
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (α i j).den,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (ge_mem_nhds (by positivity : 0 < Real.exp (-(m * (C * (1 + B)))) / C₂))] with k matrix_right_inverse matrix_left_inverse
    refine ⟨α, ⟨iso, fun i j => Nat.dvd_factorial (α i j).den_pos (matrix_right_inverse i j)⟩, fun y hy hs => ?_⟩
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (low _ (iso.2.2.2 y hy)) m)
    refine (mul_le_mul_of_nonneg_left (h2 y hs).2 (by positivity)).trans ((mul_le_mul_of_nonneg_right matrix_left_inverse (by positivity)).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ p2.ne', ← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have a := mul_le_mul_of_nonneg_left (hB y hs) (by positivity : 0 ≤ m * C)
    have b : (m + 1) * C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) = ‖y‖ / C₂ := by field_simp
    have d : 0 ≤ C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) := by positivity
    change _ ≤ m * -(C * (1 + ‖map_submodule_by_linear D α y‖))
    generalize ((m + 1) * C * C₂)⁻¹ * ‖y‖ = w at a b d
    linarith
  obtain ⟨k, hk⟩ := k.exists
  refine ⟨k.factorial, 1 / ((k : ℝ) + 1), k.factorial_pos, by positivity, fun y hy => ?_⟩
  obtain ⟨γ, hγ, c, hc, hs⟩ := block_to_move_alt y hy
  obtain ⟨α, a, b⟩ := hk c hc
  refine ⟨α * int_vec_to_rat γ, integrality_preserved_under_embedding a (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ), ?_⟩
  rw [of_scalar_gamma, ← H_invariance_under_gamma hb hy hγ]
  exact b _ (group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ) hy) hs

end almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
