module

public import Proofs.measurable_bounded_power_map_properties
public import Proofs.flat_structure_representations
public import Proofs.all_moments_integrable
import Proofs.lattice_valuation_preservation
import Proofs.indicator_matrix_submodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section proper_analytic_action_data
variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → Γ}

theorem proper_analytic_action_data.one_2 (hE : proper_analytic_action_data fun ω α => E α ω) (α : σ) : proper_analytic_action_data (E α) := (indep_pi_family_iff.1 hE).1 α

theorem proper_analytic_action_data.sum_option_equiv [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : proper_analytic_action_data fun ω α => E α ω) {i : τ → σ}
    (hi : Function.Injective i) : proper_analytic_action_data fun ω t => E (i t) ω :=
  hE.comp (surj_hom_preserves_independence (AddMonoidHom.pi fun t => Pi.evalAddMonoidHom (fun _ => Γ) (i t)) (hi.surjective_comp_right))

theorem proper_analytic_action_data.family_property_independence (hE : proper_analytic_action_data fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  have split : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (E a) fun ω (j : {j // j ≠ a}) => E j ω) := hE.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.funSplitAt a Γ))
  (indep_pair_iff_probabilistic_independence_bounds_2.1 split).2.2.mono (fun _ _ e => e) fun _ _ e => funext fun t => congrFun e ⟨i t, hi t⟩

theorem exists_independent_zmod_family (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → product_finite_type → ZMod p, proper_analytic_action_data fun ω α => E α ω :=
  ⟨_, well_behaved_via_embedding (Fact.out : p.Prime).two_le ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem proper_analytic_action_data.exists_equiv_of_measurable {E' : σ → product_finite_type → Γ} (hE : proper_analytic_action_data fun ω α => E α ω) (h_k_exists_2 : proper_analytic_action_data fun ω α => E' α ω) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, ∀ α, probabilistic_independence_bounds.loc_rename g (E α) = E' α :=
  (conj' hE.1 h_k_exists_2.1 fun c => (hE.2 c).trans (h_k_exists_2.2 c).symm).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α
end proper_analytic_action_data

theorem flat_rep_sum_preservation {L : Type} [valued_complete_lattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : step_function_structure_entropy_decomposition_determinant.Flat L ν}
    {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → step_function_structure_entropy_decomposition_determinant L} (h : ∀ α, Φ.Rep (X α) (x α)) :
    Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (box_finset_sum s x) := by
  simp only [← Finset.sum_map_toList, box_finset_sum]
  induction s.toList with
  | nil => exact Φ.zero_2
  | cons a l ih => exact Φ.add (h a) ih

section section_context_2
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
  (hφ : ∀ S : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := N) (φ.app Unit S) = finite_strict_complete_distance.r_log_bound S)

theorem map_preserves_finset_sum {σ : Type} (s : Finset σ) (x : σ → M.F) :
    finite_strict_complete_distance.cone_maps_to_cone φ hφ (box_finset_sum s x) = box_finset_sum s fun α => finite_strict_complete_distance.cone_maps_to_cone φ hφ (x α) := by
  simp only [box_finset_sum]
  induction s.toList with
  | nil => exact finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation φ hφ
  | cons a l ih => exact (finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation φ hφ _ _).trans (congrArg _ ih)

theorem map_preserves_first_component (x : M.F) : (finite_strict_complete_distance.cone_maps_to_cone φ hφ x).ad_equiv_t_scalar_action = x.ad_equiv_t_scalar_action := step_function_structure_entropy_decomposition_determinant.map_measure_preserved _ _ _ x

theorem map_preserves_binary_operation (x y : M.F) (a : ℝ) : step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (finite_strict_complete_distance.cone_maps_to_cone φ hφ x) (finite_strict_complete_distance.cone_maps_to_cone φ hφ y) a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold x y a :=
  congrArg (fun m : Measure (ℝ × ℝ) => ∫ q in Set.univ ×ˢ Set.Ici a, q.1 ^ 2 ∂m)
    (step_function_structure_entropy_decomposition_determinant.dist_eq_under_map _ _ _ (fun A B => φ.hom_map_inf_hom_submodule_lattice_action_2 A B) x y)

theorem map_preserves_relation_probabilistic_independence_bounds {J : Type} {x x' : J → M.F} (h : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x') :
    step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun j => finite_strict_complete_distance.cone_maps_to_cone φ hφ (x j)) fun j => finite_strict_complete_distance.cone_maps_to_cone φ hφ (x' j) :=
  ⟨fun j => (finite_strict_complete_distance.preserves_order_relation φ hφ).2 (h.H_dominates_image j), fun i j =>
    ⟨finite_strict_complete_distance.isometry_preserves_ternary_relation_iff φ hφ (h.H_dominates_image i) (h.lift_preserves i j).1, finite_strict_complete_distance.isometry_preserves_ternary_relation_iff φ hφ (h.H_dominates_image i) (h.lift_preserves i j).2⟩⟩
end section_context_2

section Model
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type}

theorem step_invariant_under_group_action (g : equiv_relabeling_as_monodromy_matrix) (x y : W.M.F) (a : ℝ) : step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (g • x) (g • y) a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold x y a :=
  map_preserves_binary_operation (W.act.hom g) (W.log_bound_invariant g Unit) x y a

theorem stabilizer_of_fixed_point.measurable_step_inf_sup {Z : product_finite_type → Γ} {y z : W.M.F} (hy : stabilizer_of_fixed_point Z y) (hz : stabilizer_of_fixed_point Z z) (a b : ℝ) :
    stabilizer_of_fixed_point Z (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (y.step a ⊓ z.step b) : W.M.F) ∧ stabilizer_of_fixed_point Z (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (y.step a ⊔ z.step b) : W.M.F) := by
  have ind : ∀ (g : equiv_relabeling_as_monodromy_matrix) (S : W.M.Sub Unit), g • (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S : W.M.F) = step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule ((W.act.hom g).app Unit S) :=
    fun g S => step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_2 _ (W.log_bound_invariant g Unit) ((W.act.hom g).app Unit).map_top' S
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [ind, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_inf_hom_submodule_lattice_action_2, ← W.admissible_smul_step_commutes, ← W.admissible_smul_step_commutes, ← W.admissible_smul_unfold, ← W.admissible_smul_unfold, hy g hg, hz g hg]
  · rw [ind, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_sup_hom_submodule_lattice_action_2, ← W.admissible_smul_step_commutes, ← W.admissible_smul_step_commutes, ← W.admissible_smul_unfold, ← W.admissible_smul_unfold, hy g hg, hz g hg]

theorem val_step_mul_independence [W.IsDense] {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : Indep E Z) {y : W.M.F} (hy : stabilizer_of_fixed_point Z y) (a b : ℝ) :
    val ((algebraic_zeros_property W E).step a ⊓ y.step b) = val ((algebraic_zeros_property W E).step a) * val (y.step b) := by
  obtain ⟨B, hB, hB'⟩ := h.indep_exists_block
  have on : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker (loc_rename B.g⁻¹ E)) B.I := fun ω ω' e =>
    hB (x := B.g.1 ω) (y := B.g.1 ω') (by
      change submodule_family_from_aux B.I (B.g.1.symm (B.g.1 ω)) (B.g.1.symm (B.g.1 ω'))
      simpa only [Equiv.symm_apply_apply] using e)
  have := is_unit_of_is_unit_submodule (U := (B.g⁻¹ • algebraic_zeros_property W E).step a)
    ⟨_, a, kernel_F_is_valid_point (h.1.loc_rename _), path_2.F_preserves_support on, by rw [group_action_on _ h.1]; rfl⟩ (hy.sqrt_2 hB' b)
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id, W.admissible_smul_unfold, W.admissible_smul_unfold, W.admissible_smul_step_commutes, W.admissible_smul_step_commutes, ← matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_inf_hom_submodule_lattice_action_2, W.log_bound_invariant, W.log_bound_invariant,
    W.log_bound_invariant] at this
  rw [inf_comm, mul_comm]
  exact this
end Model

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)
namespace dense_data_structure
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod p} {e : product_finite_type → ZMod p} {γ γ' : ℝ → ℝ≥0}

theorem measure_D_is_finite : IsFiniteMeasure D.m := D.measure_properties_quadratic_form_energy_orthogonality_2.1
theorem complement_Ico_measure_zero : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.measure_properties_quadratic_form_energy_orthogonality_2.2.1

theorem D_integral_agrees_ae_on_Ico (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') (he : proper_analytic_action_data e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) :
    D.convolution_identity_D γ e = D.convolution_identity_D γ' e :=
  D.congr hγ hγ' he (Filter.mem_of_superset (mem_ae_iff.2 D.complement_Ico_measure_zero) h)

theorem D_invariant_under_sqrt_composition (hγ : measurable_bdd_above_condition p γ) (he : proper_analytic_action_data e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.convolution_identity_D (γ ∘ primrec_mod_three p √q) e = D.convolution_identity_D γ e := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have root : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (pow_pos pos n).le]
  rw [root]
  exact D.D_integral_agrees_ae_on_Ico (hγ.primrec_mod_three (pow_pos pos n)) hγ he fun μ hμ => congrArg γ (power_map_integer_exponent_identity n hμ)

theorem rep_distance_squared (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') (he : proper_analytic_action_data e) :
    dist (D.convolution_identity_D γ e) (D.convolution_identity_D γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have := D.measure_D_is_finite
  have h := hγ.X_memLp_two D.complement_Ico_measure_zero
  have h' := hγ'.X_memLp_two D.complement_Ico_measure_zero
  have i₀ : Integrable (fun μ => (γ μ * γ μ : ℝ)) D.m := h.integrable_mul h
  have i₀' : Integrable (fun μ => (γ' μ * γ' μ : ℝ)) D.m := h'.integrable_mul h'
  have i₁ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) D.m := i₀.add i₀'
  have i₂ : Integrable (fun μ => 2 * (γ μ * γ' μ : ℝ)) D.m := (h.integrable_mul h').const_mul 2
  rw [dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, D.up_n_eq_low_iff hγ hγ he, D.up_n_eq_low_iff hγ' hγ' he, D.up_n_eq_low_iff hγ hγ' he,
    ← integral_add i₀ i₀', ← integral_const_mul, ← integral_sub i₁ i₂]
  congr 1
  ext μ
  ring

def product_D_functional (γ : σ → ℝ → ℝ≥0) (E : σ → product_finite_type → ZMod p) : W.M.F := box_finset_sum Finset.univ fun α => D.convolution_identity_D (γ α) (E α)

omit [W.IsDense] in
theorem digit_projection_d_apply (hγ : measurable_bdd_above_condition p γ) (hE : proper_analytic_action_data fun ω α => E α ω) (α : σ) :
    stabilizer_of_fixed_point (fun ω α => E α ω) (D.convolution_identity_D γ (E α)) :=
  ((D.eqv γ hγ).holds_operator_norm_indicator_properties (hE.one_2 α)).mono fun _ _ h => congrFun h α

omit [W.IsDense] in
theorem product_D_functional_measurable {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bdd_above_condition p (γ α)) (hE : proper_analytic_action_data fun ω α => E α ω) :
    stabilizer_of_fixed_point (fun ω α => E α ω) (D.product_D_functional γ E) := (config_range_nonempty_closed _).1.box_finset_sum fun α _ => D.digit_projection_d_apply (hγ α) hE α

omit [W.IsDense] in
theorem group_action_on_product_D (g : equiv_relabeling_as_monodromy_matrix) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bdd_above_condition p (γ α)) (hE : proper_analytic_action_data fun ω α => E α ω) :
    g • D.product_D_functional γ E = D.product_D_functional γ fun α => loc_rename g (E α) := by
  simp only [product_D_functional, smul_finsum_x, fun α => D.eqv _ (hγ α) g _ (hE.one_2 α)]

theorem orthogonality_independent_components (hγ : measurable_bdd_above_condition p γ) (hE : proper_analytic_action_data fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ} (hi : ∀ t, i t ≠ a)
    {y : W.M.F} (hy : stabilizer_of_fixed_point (fun ω t => E (i t) ω) y) : inner_product_def (D.convolution_identity_D γ (E a)) y = 0 :=
  inner_prod_independent_families (hE.family_property_independence hi) ((D.Z_equiv hγ).phi_satisfies_property _ (hE.one_2 a)) ((D.eqv γ hγ).holds_operator_norm_indicator_properties (hE.one_2 a)) hy

theorem exists_bounded_finite_set (hE : proper_analytic_action_data fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ) (γ : J → ℝ → ℝ≥0)
    (hγ : ∀ j, measurable_bdd_above_condition p (γ j)) : ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.convolution_identity_D (γ j) (E (a j))) := by
  obtain ⟨E', h_k_exists_2⟩ := exists_independent_zmod_family p (Σ _ : σ, Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, hx⟩ := D.shifted_n (fun _ => 1) (fun _ => one_pos) hE h_k_exists_2
  have all := map_preserves_relation_probabilistic_independence_bounds φ hφ comm
  have sub : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun j => finite_strict_complete_distance.cone_maps_to_cone φ hφ (x (a j, ⟨γ j, hγ j⟩)))
      fun j => finite_strict_complete_distance.cone_maps_to_cone φ hφ (x' (a j, ⟨γ j, hγ j⟩)) := ⟨fun _ => all.H_dominates_image _, fun _ _ => all.lift_preserves _ _⟩
  obtain ⟨ν, fin, Φ, rep⟩ := sub.exists_bounded_finite_set
  exact ⟨ν, fin, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ rep j⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν}

theorem orthogonal_integral_vanishes (hγ : measurable_bdd_above_condition p γ) (he : proper_analytic_action_data e) {Δ : Type} {Z : product_finite_type → Δ} (morphism_evaluation_at_points : Loc Z) {y z : W.M.F}
    (fin_rank_congruence : stabilizer_of_fixed_point Z y) (weighted_homogeneous_sum_height_bounds : stabilizer_of_fixed_point Z z) (growth_bound_member : inner_product_def (D.convolution_identity_D γ e) y = 0) (label_set : inner_product_def (D.convolution_identity_D γ e) z = 0) {f g h : Ω → ℝ}
    (complex_projection_composed_with_inclusion : Φ.Rep f (D.convolution_identity_D γ e)) (ry : Φ.Rep g y) (derivation_int_unique : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have pos : ∀ u : W.M.F, stabilizer_of_fixed_point Z u → 0 ≤ inner_product_def u (D.convolution_identity_D γ e) := fun u hu =>
    (nonneg_pairing_probabilistic_independence_bounds_2 (D.Z_equiv hγ) (D.le hγ hγ fun _ _ => le_rfl) he (hu.satisfies_loc_implies_periodic morphism_evaluation_at_points)).trans_eq (dist_symm_normed_cone_structure _ _)
  have steps : ∀ u : W.M.F, stabilizer_of_fixed_point Z u → inner_product_def (D.convolution_identity_D γ e) u = 0 → ∀ a, inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (u.step a)) (D.convolution_identity_D γ e) = 0 :=
    fun u hu h0 => step_function_structure_entropy_decomposition_determinant.step_preserves_zero_val ((D.Z_equiv hγ).phi_satisfies_property e he).step_mean
      (fun a => by simpa using pos _ (hu.measurable_step_inf_sup hu a a).1) ((dist_symm_normed_cone_structure _ _).trans h0)
  exact step_function_structure_entropy_decomposition_determinant.Flat.orthogonal_integral_vanishes complex_projection_composed_with_inclusion ry derivation_int_unique (fun a b => pos _ (fin_rank_congruence.measurable_step_inf_sup weighted_homogeneous_sum_height_bounds a b).1)
    (fun a b => pos _ (fin_rank_congruence.measurable_step_inf_sup weighted_homogeneous_sum_height_bounds a b).2) (steps y fin_rank_congruence growth_bound_member) (steps z weighted_homogeneous_sum_height_bounds label_set) hF int

theorem flat_energy_additivity (hγ : measurable_bdd_above_condition p γ) (he : proper_analytic_action_data e) {Δ : Type} {Z : product_finite_type → Δ} (morphism_evaluation_at_points : Loc Z) {y z : W.M.F}
    (fin_rank_congruence : stabilizer_of_fixed_point Z y) (weighted_homogeneous_sum_height_bounds : stabilizer_of_fixed_point Z z) (growth_bound_member : inner_product_def (D.convolution_identity_D γ e) y = 0) (label_set : inner_product_def (D.convolution_identity_D γ e) z = 0) {f g h : Ω → ℝ}
    (complex_projection_composed_with_inclusion : Φ.Rep f (D.convolution_identity_D γ e)) (ry : Φ.Rep g y) (derivation_int_unique : Φ.Rep h z) (a : ℝ) :
    step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (D.convolution_identity_D γ e ⊞₂ y) z a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (D.convolution_identity_D γ e) z a + step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold y z a := by
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.image_measurable_set derivation_int_unique measurableSet_Ici
  have cut : ∀ ω, f ω * (Set.univ ×ˢ Set.Ici a).indicator Prod.fst (g ω, h ω) =
      (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) ω := fun ω => by
    by_cases hω : a ≤ h ω <;> simp [hω]
  have := D.orthogonal_integral_vanishes hγ he morphism_evaluation_at_points fin_rank_congruence weighted_homogeneous_sum_height_bounds growth_bound_member label_set complex_projection_composed_with_inclusion ry derivation_int_unique
    (measurable_fst.indicator (MeasurableSet.univ.prod measurableSet_Ici (t := Set.Ici a)))
    (by simp only [cut]; exact ((Φ.memLp complex_projection_composed_with_inclusion).integrable_mul (Φ.memLp ry)).indicator hA)
  simp only [cut] at this
  exact step_function_structure_entropy_decomposition_determinant.Flat.flat_energy_additivity complex_projection_composed_with_inclusion ry derivation_int_unique a ((integral_indicator hA).symm.trans this)

theorem integrable_abs_pow_on_domain (hγ : measurable_bdd_above_condition p γ) (he : proper_analytic_action_data e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.convolution_identity_D γ e).ad_equiv_t_scalar_action := by
  obtain ⟨ϱ, h_kernel_cond⟩ := hγ.bounded_by_exists_sup
  have hc : measurable_bdd_above_condition p ((fun _ => ϱ) - γ) := (measurable_bdd_above_condition.const ϱ).sub_2 hγ.1
  have one : measurable_bdd_above_condition p 1 := measurable_bdd_above_condition.const 1
  have total : D.convolution_identity_D γ e ⊞₂ D.convolution_identity_D ((fun _ => ϱ) - γ) e = ϱ • algebraic_zeros_property W e := by
    rw [← D.add hγ hc he, ← D.one e he, ← D.smul one he]
    exact D.D_integral_agrees_ae_on_Ico (hγ.add hc) (one.smul ϱ) he fun μ hμ => by simp [add_tsub_cancel_of_le (h_kernel_cond μ hμ)]
  have normalized_squared_norm : ∀ x : W.M.F, IsProbabilityMeasure x.ad_equiv_t_scalar_action := fun x =>
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((step_function_structure_entropy_decomposition_determinant.real_univ_eq_total x).trans W.mass)⟩
  have := normalized_squared_norm (D.convolution_identity_D γ e)
  have := normalized_squared_norm (ϱ • algebraic_zeros_property W e)
  have fix := (D.eqv γ hγ).holds_operator_norm_indicator_properties he
  refine integrable_abs_pow_from_call_condition (μ' := (ϱ • algebraic_zeros_property W e).ad_equiv_t_scalar_action) ((step_function_structure_entropy_decomposition_determinant.identity_memLp2 _).integrable one_le_two)
    (fun s => ?_) ?_ (fun c => total ▸ step_function_structure_entropy_decomposition_determinant.integral_max_inequality (fun a => ?_) c) n
  · rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_val_map, gaussian_measure_is_gaussian_real he.1, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, ← mul_assoc] using ProbabilityTheory.integrable_exp_mul_gaussianReal (s * ϱ)
  · exact ((D.Z_equiv hγ).phi_satisfies_property e he).step_mean.trans ((loc_implies_of_map he.1).smul ϱ).step_mean.symm
  · rw [dist_symm_normed_cone_structure]
    simpa using nonneg_pairing_probabilistic_independence_bounds_2 (D.Z_equiv hc) (D.le hc hc fun _ _ => le_rfl) he ((fix.measurable_step_inf_sup fix a a).1.satisfies_loc_implies_periodic he.1)

omit [IsFiniteMeasure ν] in
theorem representable_implies_integrable (hγ : measurable_bdd_above_condition p γ) (he : proper_analytic_action_data e) {f : Ω → ℝ} (complex_projection_composed_with_inclusion : Φ.Rep f (D.convolution_identity_D γ e)) : allMomentsIntegrable ν f :=
  ⟨Φ.image_measurable_set complex_projection_composed_with_inclusion, fun n => (step_function_structure_entropy_decomposition_determinant.Flat.rep_integrability_equivalence complex_projection_composed_with_inclusion (by fun_prop)).1 (D.integrable_abs_pow_on_domain hγ he n)⟩
end dense_data_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
