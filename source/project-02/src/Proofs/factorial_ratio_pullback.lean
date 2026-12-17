import Proofs.multiplicity_chart_invariance

noncomputable section

open Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

private lemma implies_valuation_dimension_and_covering_bounds {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {φ : X → ℝ}
    (h : U.is_difference_of_basis_elements φ) : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma factorial_choose_ratio_bounds (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have ideal_restriction_norm_bound : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have h_pow_bound_8 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert h_pow_bound_8 using 2
    field_simp

private lemma factorial_choose_ratio_tends_to_one (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have bound_monotone_exponent : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound_monotone_exponent ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (factorial_choose_ratio_bounds n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (factorial_choose_ratio_bounds n μ hμ).2

private lemma tendsto_of_scaled_function_at_zero (h_reduced_local_data : volume_monotonicity_lipschitz) (h_trans_basis : base_setup_properties) {X : Type} [TopologicalSpace X]
    {n d : ℕ} (U : structure_with_polynomial_data X (n + 1)) (y : X → lifting_data_valuation_ring_axioms (d + 2)) (L : X → ℝ) (hU : U.connected_branch_chart) (hy : U.is_admissible_tuple y)
    (hL : U.is_difference_of_basis_elements L) :
    Tendsto (fun t : ℝ => U.atom_2 (L - (1 / 2 - t) • eval_at_gen_hom y)) (𝓝 0) (𝓝 (U.atom_2 (L - (1 / 2 : ℝ) • eval_at_gen_hom y))) := by
  have hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (eval_at_gen_hom y) := Submodule.subset_span (h_trans_basis (n + 1) d X U y hU.1 hy).1
  have h_exp_growth : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation L := implies_valuation_dimension_and_covering_bounds hL
  have hB : ∀ k, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((![L, eval_at_gen_hom y] : Fin 2 → X → ℝ) k) := by
    intro k
    fin_cases k
    exacts [h_exp_growth, hψ]
  have hlip := (h_reduced_local_data n X (Fin 2) U ![L, eval_at_gen_hom y] hU hB).1
  have h_deg : Continuous fun t : ℝ => (![1, t - 1 / 2] : Fin 2 → ℝ) := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  have key : (fun t : ℝ => U.atom_2 (L - (1 / 2 - t) • eval_at_gen_hom y)) =
      (fun x : Fin 2 → ℝ => U.atom_2 (∑ k, x k • (![L, eval_at_gen_hom y] : Fin 2 → X → ℝ) k)) ∘ fun t => ![1, t - 1 / 2] := by
    funext t
    simp only [Function.comp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    congr 1
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := (hlip.continuous.comp h_deg).tendsto 0
  rw [← key] at h
  simpa using h

private lemma structure_with_polynomial_data.Indep.pull {X X' ι : Type} [TopologicalSpace X] [TopologicalSpace X'] {n e : ℕ}
    {U : structure_with_polynomial_data X n} {π : X' → X} (hπ : U.degree_d_covering π e) (he : 0 < e) {f : ι → X → ℂ} {h : X → ℂ}
    (hf : U.Indep f h) : (U.pull π).Indep (fun i z => f i (π z)) (fun z => h (π z)) := by
  intro Q hQ
  obtain ⟨x, hx, hhx, hQx⟩ := hf Q hQ
  have kernel_nonzero : (π ⁻¹' {x}).Nonempty := by
    by_contra hcon
    have hcard := hπ.2 x hx
    rw [Set.not_nonempty_iff_eq_empty.1 hcon, Set.encard_empty] at hcard
    exact he.ne' (by exact_mod_cast hcard.symm)
  obtain ⟨z, hz⟩ := kernel_nonzero
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  refine ⟨z, ?_, ?_, ?_⟩
  · show π z ∈ U.Ω
    rw [hz]
    exact hx
  · show h (π z) ≠ 0
    rw [hz]
    exact hhx
  · simpa only [hz] using hQx

private lemma mth_root_existence.pull (hcover : dual_map_properties) {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {n d e m : ℕ} {U : structure_with_polynomial_data X n} {π : X' → X} (hU : U.valid_branch_chart) (hπ : U.degree_d_covering π e) {y : X → lifting_data_valuation_ring_axioms d}
    (hy : mth_root_existence U y m) : mth_root_existence (U.pull π) (y ∘ π) m := by
  intro i j hij
  obtain ⟨r, hr, hrx⟩ := hy i j hij
  exact ⟨r ∘ π, (hcover n X X' U π e hU hπ).2.2.2.1 r hr, fun z hz => hrx (π z) hz⟩

theorem opaque_main_theorem_unconditional : prop_deep := by
  intro f_is_additive sub_fin_succ _ pullback_multiplicity_2 volume_monotonicity_lipschitz_2 base_setup_properties_2 exists_automorphism_scaling_root dim_bound_implication n d m₀ X ι _ _ U y b L h_homogeneous_4 hopen h_trans_basis hind hint η hη
  obtain ⟨E, hE⟩ := sub_fin_succ d
  have h_eventually_5 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ∀ i, ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.atom_2 (L i - (1 / 2 : ℝ) • eval_at_gen_hom y) <
        U.atom_2 (L i - (1 / 2 : ℝ) • eval_at_gen_hom y) + η / 3 := by
    refine (eventually_gt_atTop 0).and (eventually_all.2 fun i => ?_)
    have h := (factorial_choose_ratio_tends_to_one n).mul_const (U.atom_2 (L i - (1 / 2 : ℝ) • eval_at_gen_hom y))
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, h_is_integral_16⟩ := h_eventually_5.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)
  have hK1 : 1 ≤ ((n + 1).factorial : ℝ) * K := (factorial_choose_ratio_bounds n μ hμ).1
  have hK0 : K ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hK1
    linarith
  obtain ⟨δ, hδ, h_symplectic_hypothesis⟩ : ∃ δ > (0 : ℝ), ((n + 1).factorial : ℝ) * K * δ = η / 3 :=
    ⟨η / (3 * (((n + 1).factorial : ℝ) * K)), div_pos hη (by linarith), by field_simp⟩
  have h_lub_bound : ∀ᶠ m : ℕ in atTop, m₀ < m ∧ ∀ i, U.atom_2 (L i - (1 / 2 - ((μ : ℝ) + 1) / m) • eval_at_gen_hom y) <
      U.atom_2 (L i - (1 / 2 : ℝ) • eval_at_gen_hom y) + δ := by
    refine (eventually_gt_atTop m₀).and (eventually_all.2 fun i => ?_)
    have h := (tendsto_of_scaled_function_at_zero volume_monotonicity_lipschitz_2 base_setup_properties_2 U y (L i) h_homogeneous_4 h_trans_basis (hint i)).comp
      (tendsto_const_div_atTop_nhds_zero_nat ((μ : ℝ) + 1))
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, hm₀, h_support_subset_3⟩ := h_lub_bound.exists
  have hm : 0 < m := by omega
  obtain ⟨X₁, inst₁, π₁, e₁, he₁, submodule_prop, h_scaling_result, h_scaling_root, w_scaling_root, scaling_root⟩ := exists_automorphism_scaling_root (n + 1) d m X U y h_homogeneous_4 hopen h_trans_basis hm
  obtain ⟨hψ, -, -, -, -, pullback_pos_def_instance⟩ := base_setup_properties_2 (n + 1) d X U y h_homogeneous_4.1 h_trans_basis
  obtain ⟨h_trans_basis_2, h_pullback⟩ := pullback_pos_def_instance X₁ π₁ e₁ submodule_prop h_scaling_result
  obtain ⟨-, -, -, -, h_fifth_component, -, -, -, -, hcomp⟩ := f_is_additive.cover (n + 1) X X₁ U π₁ e₁ h_homogeneous_4.1 submodule_prop
  have h_indep_11 : (U.pull π₁).Indep (fun k x => (y ∘ π₁) x (b k)) 1 := structure_with_polynomial_data.Indep.pull submodule_prop he₁ hind
  have h_pull_is_diff : ∀ i, (U.pull π₁).is_difference_of_basis_elements (L i ∘ π₁) := by
    intro i
    obtain ⟨B, B', hB, hB', h⟩ := hint i
    exact ⟨B ∘ π₁, B' ∘ π₁, h_fifth_component B hB, h_fifth_component B' hB', by rw [h]; rfl⟩
  set η' : ℝ := η / (3 * (n + 1).factorial) with h_eta_def_2
  have eta_bound : 0 < η' := by positivity
  obtain ⟨j, hj⟩ := (eventually_all.2 fun i => dim_bound_implication n d μ m E X₁ (U.pull π₁) (y ∘ π₁) b (L i ∘ π₁) hE h_scaling_root
    h_trans_basis_2 h_indep_11 (h_pull_is_diff i) hμ hm scaling_root η' eta_bound).exists
  obtain ⟨-, -, -, -, h_exists_23, -⟩ := base_setup_properties_2 (n + 1) d X₁ (U.pull π₁) (y ∘ π₁) h_scaling_root.1 h_trans_basis_2
  have h_ej_bound := (h_exists_23 (E j)).2
  refine ⟨(E j).Over (y ∘ π₁), inferInstance, π₁ ∘ (E j).proj (y ∘ π₁), (E j).deg * e₁, m,
    Nat.mul_pos (E j).deg_pos he₁, hm₀, hcomp _ _ _ h_ej_bound, h_pullback (E j) w_scaling_root,
    mth_root_existence.pull f_is_additive.cover h_scaling_root.1 h_ej_bound scaling_root, fun i => ?_⟩
  set c : ℝ := 1 / 2 - ((μ : ℝ) + 1) / m
  have h_cong_lift : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (L i - c • eval_at_gen_hom y) :=
    Submodule.sub_mem _ (implies_valuation_dimension_and_covering_bounds (hint i)) (Submodule.smul_mem _ c (Submodule.subset_span hψ))
  have hcover : (U.pull π₁).atom_2 (L i ∘ π₁ - c • eval_at_gen_hom (y ∘ π₁)) ≤ e₁ * U.atom_2 (L i - c • eval_at_gen_hom y) :=
    pullback_multiplicity_2 n X X₁ U π₁ e₁ (L i - c • eval_at_gen_hom y) h_homogeneous_4 submodule_prop h_cong_lift
  have h1 : (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).bounded_function_subalgebra (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ) ≤
      (E j).deg * (K * (U.pull π₁).atom_2 (L i ∘ π₁ - c • eval_at_gen_hom (y ∘ π₁)) + η') := hj i
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have hD : (0 : ℝ) ≤ (E j).deg := by positivity
  have he : (1 : ℝ) ≤ e₁ := by exact_mod_cast he₁
  have h_factorial_eta : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [h_eta_def_2]
    field_simp
  have hW : ((n + 1).factorial : ℝ) * K * (U.pull π₁).atom_2 (L i ∘ π₁ - c • eval_at_gen_hom (y ∘ π₁)) ≤
      e₁ * (U.atom_2 (L i - (1 / 2 : ℝ) • eval_at_gen_hom y) + 2 * η / 3) :=
    calc ((n + 1).factorial : ℝ) * K * (U.pull π₁).atom_2 (L i ∘ π₁ - c • eval_at_gen_hom (y ∘ π₁))
        ≤ ((n + 1).factorial : ℝ) * K * (e₁ * U.atom_2 (L i - c • eval_at_gen_hom y)) :=
          mul_le_mul_of_nonneg_left hcover (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.atom_2 (L i - c • eval_at_gen_hom y)) := by ring
      _ ≤ e₁ * (((n + 1).factorial : ℝ) * K * (U.atom_2 (L i - (1 / 2 : ℝ) • eval_at_gen_hom y) + δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_support_subset_3 i).le (by linarith)) (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.atom_2 (L i - (1 / 2 : ℝ) • eval_at_gen_hom y) + η / 3) := by
          rw [mul_add, h_symplectic_hypothesis]
      _ ≤ e₁ * (U.atom_2 (L i - (1 / 2 : ℝ) • eval_at_gen_hom y) + 2 * η / 3) :=
          mul_le_mul_of_nonneg_left (by linarith [h_is_integral_16 i]) (by linarith)
  calc ((n + 1).factorial : ℝ) * (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).bounded_function_subalgebra (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ)
      ≤ ((n + 1).factorial : ℝ) * ((E j).deg * (K * (U.pull π₁).atom_2 (L i ∘ π₁ - c • eval_at_gen_hom (y ∘ π₁)) + η')) :=
        mul_le_mul_of_nonneg_left h1 hF.le
    _ = (E j).deg * (((n + 1).factorial : ℝ) * K * (U.pull π₁).atom_2 (L i ∘ π₁ - c • eval_at_gen_hom (y ∘ π₁)) +
        ((n + 1).factorial : ℝ) * η') := by ring
    _ ≤ (E j).deg * (e₁ * (U.atom_2 (L i - (1 / 2 : ℝ) • eval_at_gen_hom y) + 2 * η / 3) + e₁ * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hW ?_) hD
        rw [h_factorial_eta]
        exact le_mul_of_one_le_left (by linarith) he
    _ = (((E j).deg * e₁ : ℕ) : ℝ) * (U.atom_2 (L i - (1 / 2 : ℝ) • eval_at_gen_hom y) + η) := by
        push_cast
        ring

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
