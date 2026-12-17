import Proofs.nilpotent_root_equidistribution
import Proofs.matrix_norm_posdef_structure
import Proofs.eigenspace_refinement
import Proofs.special_matrix_group
import Proofs.equiv_positive_definite

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.p_adic_complete_regular MeasureTheory
open W (height_growth_structure over_morphism_component_properties compatible_subring_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {r : ℕ} [hr : Fact r.Prime] [gp : Fact gl_n_over_l] {y : vec_2 D.n ℝ}

variable (D) in
def subgroup_from_level_set_M (M : ℕ) : Subgroup (special_matrix_group D) where
  carrier := {g | ∃ γ ∈ D.tag_of M, g.1 = gl_int_to_matrix_R ℝ γ}
  one_mem' := ⟨1, one_mem _, gl_int_to_matrix_R_one.symm⟩
  mul_mem' := fun ⟨γ, a, e⟩ ⟨δ, b, f⟩ => ⟨γ * δ, mul_mem a b, (congrArg₂ (· * ·) e f).trans (gl_int_to_matrix_R_mul γ δ).symm⟩
  inv_mem' := fun ⟨γ, a, e⟩ => ⟨γ⁻¹, inv_mem a, inv_eq_right_inv (e ▸ (gl_int_to_matrix_R_inv γ).1)⟩
variable (D r) in
def subgroup_from_alpha_set : Subgroup (special_matrix_group D) where
  carrier := {g | ∃ α ∈ submodule_extension_structure D r 3, g.1 = map_to_real_x α}
  one_mem' := ⟨_, integral_matrix_maps_to_congruence_group hr.1.pos (one_mem _), ((mod_three_cancellation_stabilizer.int_matrix_map_naturality 1).trans gl_int_to_matrix_R_one).symm⟩
  mul_mem' := fun ⟨α, a, e⟩ ⟨β, b, f⟩ => ⟨α * β, product_closed_in a b, (congrArg₂ (· * ·) e f).trans (rat_det_mul α β).symm⟩
  inv_mem' := fun ⟨α, a, e⟩ => (inverse_closed_in a).imp fun β h => ⟨h.1, inv_eq_right_inv (by rw [e, ← rat_det_mul, h.2, coe_matrix_one])⟩
theorem gamma_in_level3_implies_L_property (g : special_matrix_group D) : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D g.1 := ((gp.out D).2.2.1 g.1 g.2).1
theorem gamma_invariance (g : special_matrix_group D) (y v : vec_2 D.n ℝ) : evaluation_norm_bound D (g.1 *ᵥ y) (g.1 *ᵥ v) = evaluation_norm_bound D y v := by
  rw [evaluation_norm_bound, group_action_analytic_chart_data.rho_structure.diag_inv_congruence (gamma_in_level3_implies_L_property g).1, (group_action_analytic_chart_data.rho_structure.inv_mul_cancel_action (gamma_in_level3_implies_L_property g).1 v).1, evaluation_norm_bound]
theorem dist_invariant_under_isometry (g : special_matrix_group D) (y x : vec_2 D.n ℝ) : coercion_difference D (g.1 *ᵥ y) (g.1 *ᵥ x) = coercion_difference D y x := by rw [coercion_difference, ← mulVec_sub, gamma_invariance, coercion_difference]
theorem existence_of_rational_homomorphism (hu : ∀ α ∈ submodule_extension_structure D r 3, over_morphism_component_properties α ∈ height_growth_structure D) : ∃ a : subgroup_from_alpha_set D r →* sq_matrix D.n ℚ, (∀ δ, map_to_real_x (a δ) = δ.1.1) ∧
    (∀ α, α ∈ submodule_extension_structure D r 3 ↔ ∃ δ, a δ = α) ∧ ∀ M δ, δ.1 ∈ subgroup_from_level_set_M D M ↔ ∃ γ ∈ D.tag_of M, map_int_to_rat γ = a δ := by
  have i : Function.Injective (map_to_real_x : sq_matrix D.n ℚ → _) := Matrix.map_injective Rat.cast_injective
  choose a a1 a2 using fun δ : subgroup_from_alpha_set D r => δ.2
  exact ⟨⟨⟨a, i ((a2 1).symm.trans coe_matrix_one.symm)⟩, fun δ δ' => i (by rw [rat_det_mul, ← a2, ← a2, ← a2]; rfl)⟩, fun δ => (a2 δ).symm,
    fun α => ⟨fun m => ⟨⟨⟨_, hu α m⟩, α, m, rfl⟩, i (a2 _).symm⟩, fun ⟨δ, e⟩ => e ▸ a1 δ⟩, fun M δ => exists_congr fun γ =>
      and_congr_right' ⟨fun e => i ((mod_three_cancellation_stabilizer.int_matrix_map_naturality γ).trans (e.symm.trans (a2 δ))), fun e =>
        (a2 δ).trans ((congrArg map_to_real_x e).symm.trans (mod_three_cancellation_stabilizer.int_matrix_map_naturality γ))⟩⟩
theorem mem_filter_decreasing {M : ℕ} (h : 3 ∣ M) : subgroup_from_level_set_M D M ≤ subgroup_from_alpha_set D r := fun _ ⟨γ, a, e⟩ =>
  ⟨_, integral_matrix_maps_to_congruence_group hr.1.pos (set_antitone_in_M h a), e.trans (mod_three_cancellation_stabilizer.int_matrix_map_naturality γ).symm⟩
theorem congruence_element_maps_into_target_set (hu : ∀ α ∈ submodule_extension_structure D r 3, over_morphism_component_properties α ∈ height_growth_structure D) {γ} (m : γ ∈ D.tag_of 3) : gl_int_to_matrix_R ℝ γ ∈ height_growth_structure D :=
  mod_three_cancellation_stabilizer.int_matrix_map_naturality (K := ℝ) γ ▸ hu _ (integral_matrix_maps_to_congruence_group hr.1.pos m)
theorem relative_index_nonzero_and_conjugation_convergence (minimum_exponential_sum_implies_zero_derivative : 3 < r) (hu : ∀ α ∈ submodule_extension_structure D r 3, over_morphism_component_properties α ∈ height_growth_structure D) (j : ℕ) : (subgroup_from_level_set_M D (3 * r ^ j)).relIndex (subgroup_from_level_set_M D 3) ≠ 0 ∧
    ∀ α ∈ subgroup_from_alpha_set D r, ∃ i, ∀ γ ∈ subgroup_from_level_set_M D (3 * r ^ i), α⁻¹ * γ * α ∈ subgroup_from_level_set_M D (3 * r ^ j) := by
  refine ⟨?_, fun α m => ?_⟩
  · let ψ : D.tag_of 3 →* special_matrix_group D := ⟨⟨fun γ => ⟨_, congruence_element_maps_into_target_set hu γ.2⟩, Subtype.ext gl_int_to_matrix_R_one⟩, fun _ _ => Subtype.ext (gl_int_to_matrix_R_mul _ _)⟩
    have : NeZero (3 * r ^ j) := ⟨(mul_pos three_pos (pow_pos hr.1.pos j)).ne'⟩
    rw [show subgroup_from_level_set_M D 3 = Subgroup.map ψ ⊤ from Subgroup.ext fun g => ⟨fun ⟨γ, a, e⟩ => ⟨⟨γ, a⟩, trivial, Subtype.ext e.symm⟩,
      fun ⟨γ, _, e⟩ => ⟨γ, γ.2, (congrArg Subtype.val e).symm⟩⟩, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    refine (Subgroup.finiteIndex_of_le (H := ((Units.map (integer_cast_bound_at_level (ZMod (3 * r ^ j))).toMonoidHom).comp (D.tag_of 3).subtype).ker)
      (K := (subgroup_from_level_set_M D (3 * r ^ j)).comap ψ) fun γ e => ⟨γ, ((field_property_instance D _).1 _).2 ⟨(((field_property_instance D 3).1 _).1 γ.2).1, fun p q => ?_⟩, rfl⟩).index_ne_zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ ((map_sub (integer_cast_bound_at_level (ZMod (3 * r ^ j))) γ.1.1 1).trans
      (sub_eq_zero.2 ((congrArg Units.val e).trans (map_one _).symm))) p q)
  obtain ⟨a, -, a2, a3⟩ := existence_of_rational_homomorphism hu
  obtain ⟨δ, rfl⟩ : ∃ δ : subgroup_from_alpha_set D r, δ.1 = α := ⟨⟨α, m⟩, rfl⟩
  refine (reversed_projection (l := r) (‖le_pow_base_bound ℚ_[r] (a δ⁻¹)‖ * ‖le_pow_base_bound ℚ_[r] (a δ)‖) (pow_pos (height_zero_real (l := r)) j)).exists.imp fun i l γ g => ?_
  obtain ⟨ε, rfl⟩ : ∃ ε : subgroup_from_alpha_set D r, ε.1 = γ := ⟨⟨γ, mem_filter_decreasing (dvd_mul_right _ _) g⟩, rfl⟩
  obtain ⟨γ', b, e⟩ := (a3 _ ε).1 g
  refine (a3 _ (δ⁻¹ * ε * δ)).2 (norm_bound_implies_existence minimum_exponential_sum_implies_zero_derivative ((a2 _).2 ⟨_, rfl⟩) (lt_of_le_of_lt (show ‖le_pow_base_bound ℚ_[r] _ - 1‖ ≤ _ from ?_) l))
  have k : le_pow_base_bound ℚ_[r] (a δ⁻¹) * le_pow_base_bound ℚ_[r] (a δ) = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  replace b : ‖le_pow_base_bound ℚ_[r] (a ε) - 1‖ ≤ _ := e ▸ approximation_lift_zariski_closure_group_action b
  rw [map_mul, map_mul, map_mul, map_mul, mul_left_comm, ← mul_assoc]
  generalize le_pow_base_bound ℚ_[r] (a δ⁻¹) = X, le_pow_base_bound ℚ_[r] (a ε) = Y, le_pow_base_bound ℚ_[r] (a δ) = W at k b ⊢
  rw [show X * Y * W - 1 = X * (Y - 1) * W by rw [mul_sub, sub_mul, mul_one, k]]
  exact norm_mul_le_of_le (norm_mul_le_of_le le_rfl b) le_rfl

instance : SecondCountableTopology (special_matrix_group D) :=
  have : SecondCountableTopology (sq_matrix D.n ℝ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℝ))
  inferInstance
variable [MeasurableSpace (special_matrix_group D)] [BorelSpace (special_matrix_group D)] (ν : Measure (special_matrix_group D)) [ν.IsHaarMeasure]
omit hr in
theorem tensor_step_sup {N} (h : seminorm_structure (D.real_quadratic_operator y) N) {B U : Set (special_matrix_group D)} {M R : ℕ} (M0 : 0 < M) (b : ∀ g ∈ B, growth_bound_structure (D.real_quadratic_operator y) R g.1 ∧ growth_bound_structure (D.real_quadratic_operator y) R g⁻¹.1)
    (u : ∀ g, N (g.1 - 1) ≤ D.n ^ 2 * R * (D.n ^ 2 * (M : ℝ)⁻¹) → g ∈ U) : ν B ≤ (((2 * (M * R) + 1) ^ D.n) ^ D.n : ℕ) * ν U := by
  obtain ⟨s, f, c, f1, f2⟩ := h.cell M R M0
  rw [← c, ← nsmul_eq_mul]
  refine (measure_mono (t := ⋃ a ∈ s, {g ∈ B | f g.1 = a}) fun g m => Set.mem_iUnion₂.2 ⟨_, (f1 _ (b g m).1).1, m, rfl⟩).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_))
  obtain e | ⟨g, m, rfl⟩ := Set.eq_empty_or_nonempty {g ∈ B | f g.1 = a}
  · simp [e]
  refine (measure_mono (t := (g⁻¹ * ·) ⁻¹' U) fun k w => u (g⁻¹ * k) ?_).trans_eq (measure_preimage_mul ν g⁻¹ U)
  rw [show (g⁻¹ * k).1 - 1 = g⁻¹.1 * (k.1 - g.1) from (congrArg _ (congrArg Subtype.val (inv_mul_cancel g)).symm).trans (mul_sub _ _ _).symm]
  exact (h.mul _ _).trans (mul_le_mul (f1 _ (b g m).2).2 (f2 _ _ w.2) (h.nn _) (by positivity))
theorem existence_of_fundamental_domain_with_measure_bound (hu : ∀ α ∈ submodule_extension_structure D r 3, over_morphism_component_properties α ∈ height_growth_structure D) (hy : y ∈ D.X) [DiscreteTopology (subgroup_from_level_set_M D 3)] {c V : ℕ} {p : ℕ → vec_2 D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, ∃ i, 0 < m i ∧ compatible_subring_structure D 1 (multiplicative_action_instance γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, compatible_subring_structure D 1 y (p i) → m i ≤ {γ ∈ D.tag_of 3 | compatible_subring_structure D c (multiplicative_action_instance γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) :
    ∃ F, IsFundamentalDomain (subgroup_from_level_set_M D 3) F ν ∧ ν F ≤ ν {g | coercion_difference D y (g.1 *ᵥ y) ≤ c ^ 2} * V := by
  have cd : ∀ x, Continuous fun g : special_matrix_group D => coercion_difference D x (g.1 *ᵥ y) := fun x =>
    have := ((continuous_subtype_val (p := (· ∈ height_growth_structure D))).matrix_mulVec (continuous_const (y := y))).sub (continuous_const (y := x))
    this.dotProduct (continuous_const.matrix_mulVec this)
  refine (fundamental_domain_covering_bound_result _ ν _).imp fun F h => ⟨h.1, (h.2 (fun i => {g | compatible_subring_structure D 1 (g.1 *ᵥ y) (p i)}) (fun i => {g | 0 < m i ∧ coercion_difference D (p i) (g.1 *ᵥ y) ≤ c ^ 2})
    m (fun i => (MeasurableSet.const _).inter (isClosed_le (cd _) continuous_const).measurableSet) (fun g => ?_) fun i g b => ?_).trans ?_⟩
  · obtain ⟨γ, a, i, b, d⟩ := v1 _ ((gamma_in_level3_implies_L_property g).2 y hy)
    exact ⟨⟨_, congruence_element_maps_into_target_set hu a⟩, ⟨γ, a, rfl⟩, i, b, show compatible_subring_structure D 1 ((gl_int_to_matrix_R ℝ γ * g.1) *ᵥ y) _ from mulVec_mulVec y _ g.1 ▸ d⟩
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    exact ((v2 i).2 _ b).trans (Function.Embedding.encard_le ⟨fun γ => ⟨⟨_, congruence_element_maps_into_target_set hu γ.2.1⟩, ⟨γ, γ.2.1, rfl⟩, e,
      show coercion_difference D (p i) ((gl_int_to_matrix_R ℝ γ.1 * g.1) *ᵥ y) ≤ c ^ 2 by rw [← mulVec_mulVec]; exact γ.2.2.2⟩, fun a b e =>
        Subtype.ext (Units.ext (Matrix.map_injective (Int.cast_injective (α := ℝ)) (congrArg (·.1.1) e)))⟩)
  refine (ENNReal.tsum_le_tsum (g := fun i => ν {g | coercion_difference D y (g.1 *ᵥ y) ≤ c ^ 2} * ENNReal.ofReal (m i : ℝ)⁻¹) fun i => ?_).trans ?_
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    obtain ⟨v, -, k, -⟩ := ((gp.out D).2.2.2.2 y hy).2.2.1 _ (v2 i).1
    obtain ⟨g, k⟩ : ∃ g : special_matrix_group D, p i = g.1 *ᵥ y := ⟨⟨_, (gp.out D).2.1 v⟩, k⟩
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 e), ENNReal.ofReal_natCast, ← div_eq_mul_inv, ← measure_preimage_mul ν g]
    exact ENNReal.div_le_div_right (measure_mono fun a b => by
      have : coercion_difference D (p i) ((g.1 * a.1) *ᵥ y) ≤ c ^ 2 := b.2
      rwa [k, ← mulVec_mulVec, dist_invariant_under_isometry] at this) _
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum]
  exact mul_le_mul_right (iSup_le fun s => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (v3 s)) _

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
