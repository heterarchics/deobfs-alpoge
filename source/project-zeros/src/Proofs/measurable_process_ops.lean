module

public import Proofs.p_adic_cone_construction
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties
import Proofs.inner_product_normed_cone
import Proofs.probabilistic_independence_bounds_4
import Proofs.renaming_agreement_properties
import Proofs.kernel_equivariance_local
import Proofs.inner_product_boxplus_ops
import Proofs.independence_lipschitz_algebra
import Proofs.cone_measure_nonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem neighborhood_transfer {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {y : W.M.F} (hy : stabilizer_of_coloring Z y)
    (h : measurable_wrt Z Z') : stabilizer_of_coloring Z' y :=
  fun g hg => hy g (kernel_distance_bounds.rename_invariant_implies_equal h hg)

private theorem measurable_addition {Γ : Type} {Z : product_finite_type → Γ} {x y : W.M.F} (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) :
    stabilizer_of_coloring Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_add_distributive, hx g hg, hy g hg]

private theorem measurable_scalar_mult {Γ : Type} {Z : product_finite_type → Γ} {x : W.M.F} (hx : stabilizer_of_coloring Z x) (t : ℝ≥0) : stabilizer_of_coloring Z (t • x) :=
  fun g hg => by rw [smul_comm g t x, hx g hg]

private theorem measurable_pair_map {Γ₁ Γ₂ symplectic_preserves_det : Type} {Z₁ : product_finite_type → Γ₁} {Z₂ : product_finite_type → Γ₂} (f : Γ₁ → Γ₂ → symplectic_preserves_det) :
    measurable_wrt (fun ω => f (Z₁ ω) (Z₂ ω)) (shifted_pair Z₁ Z₂) := by
  intro ω ω' h
  simp only [shifted_pair, Prod.mk.injEq] at h
  simp only [h.1, h.2]

private theorem measurable_surjective_group_hom_image {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : product_finite_type → Γ₀} (hX : uniform_random_variable X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : product_finite_type → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : uniform_random_variable Y := by
  have finite_set_x : Y = f ∘ X := funext hY
  rw [finite_set_x]
  exact hX.comp (surjective_add_hom_is_measurable f hf)

private theorem max_preserves {a b : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n fun i μ => max (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, ⟨B₂, hB₂⟩, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).max (m₂ m), ⟨max B₁ B₂, fun m μ => max_le_max (hB₁ m μ) (hB₂ m μ)⟩,
    fun m μ => max_le_max (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

private theorem min_preserves {a b : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n fun i μ => min (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, -, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).min (m₂ m), ⟨B₁, fun m μ => (min_le_left _ _).trans (hB₁ m μ)⟩,
    fun m μ => min_le_min (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

theorem cone_bound_addition (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (ξ₁ α))
    (h₂ : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ open_interval_one_to_p p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ open_interval_one_to_p p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (bound_monotone_exponent : ∀ α i, ∀ μ ∈ open_interval_one_to_p p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (h_equiv_2 : ∀ α i, ∀ μ ∈ open_interval_one_to_p p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {h : (product_finite_type → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ₁ δ₂ : ℝ}
    (hl₁ : approx_pair_shift_probabilistic_independence_bounds_2 δ₁ (additive_combinatorics_sieve.Cone.cone_module_from_family S n ξ₁) h) (hl₂ : approx_pair_shift_probabilistic_independence_bounds_2 δ₂ (additive_combinatorics_sieve.Cone.cone_module_from_family S n ξ₂) h) :
    approx_pair_shift_probabilistic_independence_bounds_2 (δ₁ + δ₂) (additive_combinatorics_sieve.Cone.cone_module_from_family S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) h := by
  classical
  intro E T h_e_le_t
  have hmax : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n fun i μ => max (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => max_preserves (h₁ α) (h₂ α)
  have exists_orthogonal_nilpotent_element : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n fun i μ => min (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => min_preserves (h₁ α) (h₂ α)
  obtain ⟨Δ, hΔ, coeff_bound_5⟩ := exists_independent_rename (σ → ZMod (p ^ n)) h_e_le_t.1
  have hX : uniform_random_variable (shifted_pair Δ (shifted_pair E T)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hΔ, h_e_le_t, coeff_bound_5⟩
  let shifted_val_difference := AddMonoidHom.fst (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)))
  let twisted_section := (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  let tt := (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  have u1 : uniform_random_variable (shifted_pair E Δ) := measurable_surjective_group_hom_image hX (twisted_section.prod shifted_val_difference)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [twisted_section, shifted_val_difference]⟩) (fun ω => by simp [twisted_section, shifted_val_difference])
  have primrec_snd_unpair : uniform_random_variable (shifted_pair (fun ω => E ω + T ω) Δ) := measurable_surjective_group_hom_image hX ((twisted_section + tt).prod shifted_val_difference)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [twisted_section, shifted_val_difference, tt]⟩) (fun ω => by simp [twisted_section, shifted_val_difference, tt])
  have witt_vector_generator_root_height_bounds_3_2 : uniform_random_variable (shifted_pair (fun ω => E ω - Δ ω) T) := measurable_surjective_group_hom_image hX ((twisted_section - shifted_val_difference).prod tt)
    (by rintro ⟨u, v⟩; exact ⟨(0, (u, v)), by simp [twisted_section, shifted_val_difference, tt]⟩) (fun ω => by simp [twisted_section, shifted_val_difference, tt])
  have u4 : uniform_random_variable (shifted_pair (fun ω => E ω + T ω - Δ ω) (shifted_pair E T)) := measurable_surjective_group_hom_image hX ((twisted_section + tt - shifted_val_difference).prod (twisted_section.prod tt))
    (by rintro ⟨w, u, v⟩; exact ⟨(u + v - w, (u, v)), by simp [twisted_section, shifted_val_difference, tt]⟩) (fun ω => by simp [twisted_section, shifted_val_difference, tt])
  have h_snd_bound : uniform_random_variable (shifted_pair E (shifted_pair (fun ω => E ω - Δ ω) T)) := measurable_surjective_group_hom_image hX (twisted_section.prod ((twisted_section - shifted_val_difference).prod tt))
    (by rintro ⟨u, w, v⟩; exact ⟨(u - w, (u, v)), by simp [twisted_section, shifted_val_difference, tt]⟩) (fun ω => by simp [twisted_section, shifted_val_difference, tt])
  have h_inv_pow6_lower : uniform_random_variable (shifted_pair (shifted_pair E Δ) T) := measurable_surjective_group_hom_image hX ((twisted_section.prod shifted_val_difference).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u, w)), by simp [twisted_section, shifted_val_difference, tt]⟩) (fun ω => by simp [twisted_section, shifted_val_difference, tt])
  have h_u_pow_7_le_one : uniform_random_variable (shifted_pair (shifted_pair (fun ω => E ω + T ω) Δ) T) := measurable_surjective_group_hom_image hX (((twisted_section + tt).prod shifted_val_difference).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u - w, w)), by simp [twisted_section, shifted_val_difference, tt]⟩) (fun ω => by simp [twisted_section, shifted_val_difference, tt])
  have h_pi_vanish : uniform_random_variable (shifted_pair E (fun ω => E ω - Δ ω)) := measurable_surjective_group_hom_image hX (twisted_section.prod (twisted_section - shifted_val_difference))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [twisted_section, shifted_val_difference]⟩) (fun ω => by simp [twisted_section, shifted_val_difference])
  have h_nonneg_product_44 : uniform_random_variable (shifted_pair (fun ω => E ω + T ω) (fun ω => E ω + T ω - Δ ω)) := measurable_surjective_group_hom_image hX ((twisted_section + tt).prod (twisted_section + tt - shifted_val_difference))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [twisted_section, shifted_val_difference, tt]⟩) (fun ω => by simp [twisted_section, shifted_val_difference, tt])
  have sub_zero_one : uniform_random_variable E := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_e_le_t).1
  have build_matrix_substituted_poly : uniform_random_variable T := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_e_le_t).2.1
  have scaled_composite_construction : uniform_random_variable fun ω => E ω + T ω := (indep_pair_iff_probabilistic_independence_bounds_3.1 primrec_snd_unpair).1
  have h_scaled_construction : uniform_random_variable fun ω => E ω + T ω - Δ ω := (indep_pair_iff_probabilistic_independence_bounds_3.1 u4).1
  have h_indep_surj : uniform_random_variable fun ω => E ω - Δ ω := (indep_pair_iff_probabilistic_independence_bounds_3.1 witt_vector_generator_root_height_bounds_3_2).1
  have automorphism_fixes_i_psi : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a α)) → ∀ {F : product_finite_type → σ → ZMod (p ^ n)}, uniform_random_variable F →
      stabilizer_of_coloring F (additive_combinatorics_sieve.Cone.cone_module_from_family S n a F) := fun ha _ hF => additive_combinatorics_sieve.Cone.transform_output_property S ha hF
  have h_fixes_low_vectors : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a α)) → ∀ {F : product_finite_type → σ → ZMod (p ^ n)}, uniform_random_variable F →
      is_nonpositive_on_special_set (additive_combinatorics_sieve.Cone.cone_module_from_family S n a F) := fun ha F hF => (additive_combinatorics_sieve.Cone.transform_preserves_validity S ha).apply_satisfies F hF
  have h_stabilizer_31 : stabilizer_of_coloring T (h T) := fun g hg => by rw [hh g T build_matrix_substituted_poly, hg]
  have h_reindex_eq_4 : stabilizer_of_coloring T (0 : W.M.F) := fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  have stabilizer_membership : stabilizer_of_coloring Δ (K • kernel_quotient_path_construction W Δ) := measurable_scalar_mult (W_Z_satisfies_predicate hΔ.1) K
  have h_nonpos_on_set_2 : is_nonpositive_on_special_set (K • kernel_quotient_path_construction W Δ) := (loc_implies_of_construction hΔ.1).smul K
  have ring_aut_fixes_primitive_root : stabilizer_of_coloring Δ (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • kernel_quotient_path_construction W Δ) :=
    measurable_addition (automorphism_fixes_i_psi exists_orthogonal_nilpotent_element hΔ) stabilizer_membership
  have cone_measure_result := cone_measure_nonnegativity.cone_plus_measure_satisfaction S hW exists_orthogonal_nilpotent_element K hΔ
  have pi_form_sum := measurability_independence_algebra.cone_max_min_distributivity S hW h₁ h₂ hK₁ hK₂ hc bound_monotone_exponent h_equiv_2 u1
  have param_bound := measurability_independence_algebra.cone_max_min_distributivity S hW h₁ h₂ hK₁ hK₂ hc bound_monotone_exponent h_equiv_2 primrec_snd_unpair
  beta_reduce at param_bound
  set cyclotomic_field_properties := K • kernel_quotient_path_construction W Δ with exp_upper_bound_3
  set z := additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ cyclotomic_field_properties with hz
  set P₁ := additive_combinatorics_sieve.Cone.cone_module_from_family S n ξ₁ with hP₁
  set P₂ := additive_combinatorics_sieve.Cone.cone_module_from_family S n ξ₂ with hP₂
  set Pm := additive_combinatorics_sieve.Cone.cone_module_from_family S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ) with p_eq_maximal_ideal
  set U : product_finite_type → σ → ZMod (p ^ n) := fun ω => E ω + T ω with hU
  set V : product_finite_type → σ → ZMod (p ^ n) := fun ω => E ω + T ω - Δ ω with hV
  set E' : product_finite_type → σ → ZMod (p ^ n) := fun ω => E ω - Δ ω with h_k_exists_2
  have stabilizer_fixed_pt_14 : stabilizer_of_coloring (shifted_pair E T) (Pm U) := neighborhood_transfer (automorphism_fixes_i_psi hmax scaled_composite_construction) (measurable_pair_map fun a b => a + b)
  have stabilizer_fixed_point_6 : stabilizer_of_coloring (shifted_pair E T) (Pm E) := neighborhood_transfer (automorphism_fixes_i_psi hmax sub_zero_one) (independent_family_measure.indep_left E T)
  have stabilizer_fixed_pt_10 : stabilizer_of_coloring (shifted_pair E T) (h T) := neighborhood_transfer h_stabilizer_31 (independent_family_measure.indep_right E T)
  have h_norm_lt_one := dist_add_indep_eq coeff_bound_5 cone_measure_result ring_aut_fixes_primitive_root (measurable_addition stabilizer_fixed_pt_14 stabilizer_fixed_pt_10) (measurable_addition stabilizer_fixed_point_6 stabilizer_fixed_pt_10)
  have h_isometry_assoc := dist_add_indep_eq coeff_bound_5 cone_measure_result ring_aut_fixes_primitive_root stabilizer_fixed_pt_14 stabilizer_fixed_pt_10
  have lattice_split_equiv := dist_add_indep_eq coeff_bound_5 cone_measure_result ring_aut_fixes_primitive_root stabilizer_fixed_point_6 stabilizer_fixed_pt_10
  have i_two_ge_one : Indep E Δ := (indep_pair_iff_probabilistic_independence_bounds_3.1 u1).2.2
  have alpha_plus_three_le_two_pow_i_two : Indep U Δ := (indep_pair_iff_probabilistic_independence_bounds_3.1 primrec_snd_unpair).2.2
  have divides_power_of_two : Indep (shifted_pair E Δ) T := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_inv_pow6_lower).2.2
  have k_times_bounded_by_power_of_two : Indep (shifted_pair U Δ) T := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_u_pow_7_le_one).2.2
  have choice_triple_product_bound_choice_cardinality_bounds_3 : Indep E E' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_pi_vanish).2.2
  have gamma_two_lower_bound_one : Indep U V := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_nonneg_product_44).2.2
  have perm_invariant_family_pointwise : measurable_wrt V (shifted_pair U Δ) := measurable_pair_map fun u d => u - d
  have h_measurable_pair_2 : measurable_wrt E' (shifted_pair E Δ) := measurable_pair_map fun u d => u - d
  have h_stabilizer_fixed_pt_10 : stabilizer_of_coloring (shifted_pair U Δ) (P₁ U ⊞₂ P₂ V) :=
    measurable_addition (neighborhood_transfer (automorphism_fixes_i_psi h₁ scaled_composite_construction) (independent_family_measure.indep_left U Δ)) (neighborhood_transfer (automorphism_fixes_i_psi h₂ h_scaled_construction) perm_invariant_family_pointwise)
  have scale_integer_matrix : stabilizer_of_coloring (shifted_pair E Δ) (P₁ E ⊞₂ P₂ E') :=
    measurable_addition (neighborhood_transfer (automorphism_fixes_i_psi h₁ sub_zero_one) (independent_family_measure.indep_left E Δ)) (neighborhood_transfer (automorphism_fixes_i_psi h₂ h_indep_surj) h_measurable_pair_2)
  have nonpos_on_special_set_6 : is_nonpositive_on_special_set (P₁ U ⊞₂ P₂ V) := (indep_box_projection_eq gamma_two_lower_bound_one (h_fixes_low_vectors h₁ scaled_composite_construction) (automorphism_fixes_i_psi h₁ scaled_composite_construction) (automorphism_fixes_i_psi h₂ h_scaled_construction)).2 (h_fixes_low_vectors h₂ h_scaled_construction)
  have nonpos_on_special_set_5 : is_nonpositive_on_special_set (P₁ E ⊞₂ P₂ E') := (indep_box_projection_eq choice_triple_product_bound_choice_cardinality_bounds_3 (h_fixes_low_vectors h₁ sub_zero_one) (automorphism_fixes_i_psi h₁ sub_zero_one) (automorphism_fixes_i_psi h₂ h_indep_surj)).2 (h_fixes_low_vectors h₂ h_indep_surj)
  have h_nonpos_special_3 : is_nonpositive_on_special_set ((P₁ U ⊞₂ P₂ V) ⊞₂ cyclotomic_field_properties) := by
    rw [param_bound]; exact (indep_box_projection_eq alpha_plus_three_le_two_pow_i_two (h_fixes_low_vectors hmax scaled_composite_construction) (automorphism_fixes_i_psi hmax scaled_composite_construction) ring_aut_fixes_primitive_root).2 cone_measure_result
  have h_nonpos_on_special_5 : is_nonpositive_on_special_set ((P₁ E ⊞₂ P₂ E') ⊞₂ cyclotomic_field_properties) := by
    rw [pi_form_sum]; exact (indep_box_projection_eq i_two_ge_one (h_fixes_low_vectors hmax sub_zero_one) (automorphism_fixes_i_psi hmax sub_zero_one) ring_aut_fixes_primitive_root).2 cone_measure_result
  have h_indep_families := (pythagorean_indep_families k_times_bounded_by_power_of_two nonpos_on_special_set_6 h_nonpos_on_set_2 h_nonpos_special_3 h_stabilizer_fixed_pt_10 (neighborhood_transfer stabilizer_membership (independent_family_measure.indep_right U Δ)) h_stabilizer_31 h_reindex_eq_4).2.2
  have independent_families_result := (pythagorean_indep_families divides_power_of_two nonpos_on_special_set_5 h_nonpos_on_set_2 h_nonpos_on_special_5 scale_integer_matrix (neighborhood_transfer stabilizer_membership (independent_family_measure.indep_right E Δ)) h_stabilizer_31 h_reindex_eq_4).2.2
  simp only [op_zero_right] at h_indep_families independent_families_result
  have k_times_index_type_d_bounded_by : Indep V (shifted_pair E T) := (indep_pair_iff_probabilistic_independence_bounds_3.1 u4).2.2
  have h_stabilizer_fixed_7 : stabilizer_of_coloring (shifted_pair E T) (P₁ U) := neighborhood_transfer (automorphism_fixes_i_psi h₁ scaled_composite_construction) (measurable_pair_map fun a b => a + b)
  have h_stabilizer_11 : stabilizer_of_coloring (shifted_pair E T) (P₁ E) := neighborhood_transfer (automorphism_fixes_i_psi h₁ sub_zero_one) (independent_family_measure.indep_left E T)
  have isometry_independent := dist_add_indep_eq k_times_index_type_d_bounded_by (h_fixes_low_vectors h₂ h_scaled_construction) (automorphism_fixes_i_psi h₂ h_scaled_construction) h_stabilizer_fixed_7 stabilizer_fixed_pt_10
  have iso_indep_result := dist_add_indep_eq k_times_index_type_d_bounded_by (h_fixes_low_vectors h₂ h_scaled_construction) (automorphism_fixes_i_psi h₂ h_scaled_construction) h_stabilizer_11 stabilizer_fixed_pt_10
  have complex_sum_bounded_by := dist_add_indep_eq k_times_index_type_d_bounded_by (h_fixes_low_vectors h₂ h_scaled_construction) (automorphism_fixes_i_psi h₂ h_scaled_construction) (measurable_addition h_stabilizer_fixed_7 stabilizer_fixed_pt_10) (measurable_addition h_stabilizer_11 stabilizer_fixed_pt_10)
  have h_dist_bound_17 : dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ≤ δ₁ := by
    rw [op_commutativity (P₁ U), op_commutativity (P₁ E), ← isometry_independent.2, ← iso_indep_result.2, complex_sum_bounded_by.1]
    exact hl₁ E T h_e_le_t
  have choice_cubic_bound : Indep E (shifted_pair E' T) := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_snd_bound).2.2
  have h_measurable_8 : measurable_wrt V (shifted_pair E' T) := by
    intro ω ω' hw
    simp only [shifted_pair, Prod.mk.injEq, h_k_exists_2] at hw
    simp only [hV]
    calc E ω + T ω - Δ ω = (E ω - Δ ω) + T ω := by abel
      _ = (E ω' - Δ ω') + T ω' := by rw [hw.1, hw.2]
      _ = E ω' + T ω' - Δ ω' := by abel
  have h_stabilizer_fixed_2 : stabilizer_of_coloring (shifted_pair E' T) (P₂ V) := neighborhood_transfer (automorphism_fixes_i_psi h₂ h_scaled_construction) h_measurable_8
  have h_stabilizer_transfer : stabilizer_of_coloring (shifted_pair E' T) (P₂ E') := neighborhood_transfer (automorphism_fixes_i_psi h₂ h_indep_surj) (independent_family_measure.indep_left E' T)
  have h_stabilizer_30 : stabilizer_of_coloring (shifted_pair E' T) (h T) := neighborhood_transfer h_stabilizer_31 (independent_family_measure.indep_right E' T)
  have w_isometry_assoc := dist_add_indep_eq choice_cubic_bound (h_fixes_low_vectors h₁ sub_zero_one) (automorphism_fixes_i_psi h₁ sub_zero_one) h_stabilizer_fixed_2 h_stabilizer_30
  have h_isometry := dist_add_indep_eq choice_cubic_bound (h_fixes_low_vectors h₁ sub_zero_one) (automorphism_fixes_i_psi h₁ sub_zero_one) h_stabilizer_transfer h_stabilizer_30
  have bounded_height_and_index_main_implication := dist_add_indep_eq choice_cubic_bound (h_fixes_low_vectors h₁ sub_zero_one) (automorphism_fixes_i_psi h₁ sub_zero_one) (measurable_addition h_stabilizer_fixed_2 h_stabilizer_30) (measurable_addition h_stabilizer_transfer h_stabilizer_30)
  have h_dist_le_delta : dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ≤ δ₂ := by
    rw [← w_isometry_assoc.2, ← h_isometry.2, bounded_height_and_index_main_implication.1]
    have h5 := hl₂ E' T witt_vector_generator_root_height_bounds_3_2
    have h_norm_bound_38 : (fun ω => E' ω + T ω) = V := by
      funext ω; simp only [hV, h_k_exists_2]; abel
    rw [h_norm_bound_38] at h5
    exact h5
  calc dist (Pm U ⊞₂ h T) (Pm E ⊞₂ h T)
      = dist (z ⊞₂ (Pm U ⊞₂ h T)) (z ⊞₂ (Pm E ⊞₂ h T)) := h_norm_lt_one.1.symm
    _ = dist (((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ⊞₂ cyclotomic_field_properties) (((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ⊞₂ cyclotomic_field_properties) := by
        rw [h_isometry_assoc.2, lattice_split_equiv.2, op_commutativity z (Pm U), op_commutativity z (Pm E), ← param_bound, ← pi_form_sum, h_indep_families, independent_families_result]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) + dist cyclotomic_field_properties cyclotomic_field_properties :=
        normed_smul_metric_space.inner_product_identities.op_lipschitz _ _ _ _
    _ = dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := by rw [dist_self, add_zero]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) +
          dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := dist_triangle _ _ _
    _ ≤ δ₁ + δ₂ := add_le_add h_dist_bound_17 h_dist_le_delta

end spectral_character_approximation.truncation_cone_approximation
