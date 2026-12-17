module
public import Proofs.multidim_sieve_data
public import Proofs.pairwise_approximation
public import Proofs.small_y_bound
public import Proofs.entropy_box_bounds
public import Proofs.tower_shift_distance_bound
public import Proofs.conditional_projection_equiv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

theorem sqrt_error_bound_multidimensional_sieve {t h e o : ℝ} (c₁ : ℕ) (ht : 100 ≤ t) (height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h) (hh : h ≤ t ^ 2)
    (he : e ≤ (t ^ (2 * c₁ + 3))⁻¹) (ho : o ≤ (t ^ (2 * c₁ + 3))⁻¹) :
    e + √(2 * o + 2 * e * √h) ≤ (t ^ c₁)⁻¹ / 2 := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have hx0 : 0 < (t ^ c₁)⁻¹ := by positivity
  have hx1 : (t ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ height_eq_one_when_in_ring)
  have hs0 : 0 < t⁻¹ := by positivity
  have hs1 : t⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have hst : t⁻¹ * t = 1 := inv_mul_cancel₀ height_of_finite_family_nonneg.ne'
  have hε : (t ^ (2 * c₁ + 3))⁻¹ = (t ^ c₁)⁻¹ ^ 2 * t⁻¹ ^ 3 := by
    rw [show 2 * c₁ + 3 = c₁ * 2 + 3 by ring, pow_add, pow_mul, mul_inv, inv_pow, inv_pow]
  rw [hε] at he ho
  set x := (t ^ c₁)⁻¹ with hx
  set s := t⁻¹ with hs
  have hsq : √h ≤ t := by
    calc √h ≤ √(t ^ 2) := Real.sqrt_le_sqrt hh
      _ = t := Real.sqrt_sq height_of_finite_family_nonneg.le
  have h_approx_cond_14 := Real.sqrt_nonneg h
  have hε0 : 0 ≤ x ^ 2 * s ^ 3 := by positivity
  have opaque_X_property_from_group_data : 2 * o + 2 * e * √h ≤ (2 * x * s) ^ 2 := by
    have h1 : e * √h ≤ x ^ 2 * s ^ 3 * t := by
      calc e * √h ≤ x ^ 2 * s ^ 3 * √h := mul_le_mul_of_nonneg_right he h_approx_cond_14
        _ ≤ x ^ 2 * s ^ 3 * t := mul_le_mul_of_nonneg_left hsq hε0
    have h2 : x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 := by
      calc x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 * (s * t) := by ring
        _ = x ^ 2 * s ^ 2 := by rw [hst, mul_one]
    have h3 : x ^ 2 * s ^ 3 ≤ x ^ 2 * s ^ 2 := by
      have : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg x)
    nlinarith
  have bounded_integral_power_and_root : √(2 * o + 2 * e * √h) ≤ 2 * x * s := by
    calc √(2 * o + 2 * e * √h) ≤ √((2 * x * s) ^ 2) := Real.sqrt_le_sqrt opaque_X_property_from_group_data
      _ = 2 * x * s := Real.sqrt_sq (by positivity)
  have h4 : x ^ 2 * s ^ 3 ≤ x * s := by
    have hxs : 0 ≤ x * s := by positivity
    have : x * s ^ 2 ≤ 1 := by nlinarith
    calc x ^ 2 * s ^ 3 = (x * s) * (x * s ^ 2) := by ring
      _ ≤ (x * s) * 1 := mul_le_mul_of_nonneg_left this hxs
      _ = x * s := mul_one _
  have h5 : x * s ≤ x / 100 := by
    calc x * s ≤ x * (1 / 100) := mul_le_mul_of_nonneg_left hs1 hx0.le
      _ = x / 100 := by ring
  linarith

theorem approximation_transfer_multidimensional_sieve (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : sieve_parameter_context) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.field_sieve_data sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → main_hypothesis_bundle_main_sieve_estimate c₀ sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      h_j_n_bound_condition e Q₂ (H * (g.β * sc.T) ^ c) 1 →
      matrix_word_data.corner_distance_structure (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N)
        (step_intersection e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N) ((sc.T ^ c₁)⁻¹ / 2) := by
  obtain ⟨curry_pair, hcu⟩ := pairwise_approximation.main_approximation_bound_pairwise_approximation hS (2 * c₁ + 3)
  obtain ⟨cf, hcf⟩ := pairwise_approximation.small_Y_bound hS (2 * c₁ + 3)
  refine ⟨max curry_pair cf, ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ hR₂ hQ₂ h_log_split sieve_nonzero_cond Z one_point_weighted_sum_probabilistic_independence_bounds
  have curry_le_c : curry_pair ≤ c := le_trans (le_max_left _ _) hc
  have cf_le_c : cf ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨B', hB', h_indep_59⟩ := exists_independent_rename (Box Q) one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_omega_bound_2 : uniform_random_variable (shifted_pair B' Z) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hB', one_point_weighted_sum_probabilistic_independence_bounds, h_indep_59⟩
  obtain ⟨D, hD, surjective_map⟩ := exists_independent_rename (Box Q₂) h_omega_bound_2.1
  have h_prime_2 : uniform_random_variable (shifted_pair D (shifted_pair B' Z)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hD, h_omega_bound_2, surjective_map⟩
  have hU : uniform_random_variable fun o => (B' o, Z o, D o) :=
    uniform_random_variable.comp h_prime_2 (f := fun p : Box Q₂ × (Box Q × Box N) => (p.2.1, p.2.2, p.1))
      (equiv_is_valid
        { toFun := fun p => (p.2.1, p.2.2, p.1), invFun := fun p => (p.2.2, p.1, p.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  let ι : Box Q → Box Q₂ := fun b α => ((b α).val : ZMod (Q₂ α))
  have h_proper_action_13 : uniform_random_variable (shifted_pair (fun o => D o + ι (B' o)) Z) := by
    obtain ⟨h_support_condition, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniform_random_variable.add_shift h_prime_2 (fun p => ι p.1))
    exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_support_condition, one_point_weighted_sum_probabilistic_independence_bounds, hind.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have h_step_eval : (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z =
      preserves_truncation Z ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := by
    rw [step_intersection, approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj _ B' Z h_omega_bound_2]
    show preserves_truncation Z ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => B' o) = _
    rw [one_smul]
  have step_y_z_eq : (step_intersection e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z =
      preserves_truncation Z ((lift_zmod_to_box e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (D o + ι (B' o)) (Z o)) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => D o + ι (B' o))) := by
    rw [step_intersection, approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj _ _ Z h_proper_action_13]
    show preserves_truncation Z ((lift_zmod_to_box e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (D o + ι (B' o)) (Z o)) ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => D o + ι (B' o)) = _
    rw [one_smul]
  have hX₁ : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) := uniform_random_variable.comp h_omega_bound_2 box_pair_to_product_map
  have hX₂ : uniform_random_variable fun o => zmod_shift_add (D o + ι (B' o)) (Z o) := uniform_random_variable.comp h_proper_action_13 box_pair_to_product_map
  have bilinear_form_add_left_pointwise_product_bilinear_shift := stabilizer_of_coloring.mono ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).fix _ hX₁)
    (Z' := shifted_pair B' Z) (fun _ _ h => by rw [show B' _ = B' _ from congrArg Prod.fst h,
      show Z _ = Z _ from congrArg Prod.snd h])
  have stabilizer_shifted_pair_3 := stabilizer_of_coloring.mono ((lift_zmod_to_box e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).fix _ hX₂)
    (Z' := shifted_pair (fun o => D o + ι (B' o)) Z) (fun _ _ h => by
      rw [show D _ + ι (B' _) = D _ + ι (B' _) from congrArg Prod.fst h, show Z _ = Z _ from congrArg Prod.snd h])
  have hd := hcu c curry_le_c w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton J u hu sc₂ Q₂ J₂ hω hn hlo hY hT he hG₂ hτ
    (max curry_pair cf) (le_max_left _ _) hR₂ hQ₂ h_log_split sieve_nonzero_cond B' Z D hU
  have hip := hcf c cf_le_c w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton J u hu B' Z h_omega_bound_2
  have hs := spectral_character_approximation.jacobian_chart_compatibility_lifting.distance_bound_with_tower_shift w.A hU ι ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).mean _ hX₁) bilinear_form_add_left_pointwise_product_bilinear_shift
    ((lift_zmod_to_box e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).mean _ hX₂) stabilizer_shifted_pair_3 hd hip
  have h_intro_var_19 := entropy_inner_product_bounds.entropy_of_box_equals_log_sum one_point_weighted_sum_probabilistic_independence_bounds
  have sum_nonneg_2 := entropy_inner_product_bounds.entropy_of_box_equals_log_sum hB'
  have bound_add_diophantine_approximation_bounds_7 := entropy_inner_product_bounds.entropy_sum_le_sc_T_sq h_set_eq_singleton one_point_weighted_sum_probabilistic_independence_bounds hB'
  have valuation_bound_submodule_2 : 0 ≤ ∑ α, Real.log (N α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  have h_log_height_nonneg_2 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  rw [h_step_eval, step_y_z_eq]
  refine hs.2.1.trans (sqrt_error_bound_multidimensional_sieve c₁ sc.sc_T_lower_bound ?_ ?_ le_rfl le_rfl)
  · rw [sum_nonneg_2]; exact h_log_height_nonneg_2
  · rw [h_intro_var_19] at bound_add_diophantine_approximation_bounds_7; linarith

end spectral_character_approximation.global_zeta_properties
