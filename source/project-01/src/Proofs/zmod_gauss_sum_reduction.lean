module

public import Proofs.surj_homomorphism_splitting

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.main_step_subset_bound
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {i j n : ℕ}

def zmod_reduction_hom_lift_interpolation_and_zmod_reduction_2 (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (subgroup_map p j) (cast_zmod_add h)
theorem zmod_reduction_surjective_lift_interpolation_and_zmod_reduction_2 (h : j ≤ n) : Function.Surjective (zmod_reduction_hom_lift_interpolation_and_zmod_reduction_2 (p := p) h) := fun y =>
  (ZMod.castHom_surjective (pow_dvd_pow p h) y).imp fun x hx => (cast_zmod_eq_cast_hom h x).trans hx
theorem zmod_reduction_kernel_characterization_lift_interpolation_and_zmod_reduction_2 (h : j ≤ n) (x : ZMod (p ^ n)) : zmod_reduction_hom_lift_interpolation_and_zmod_reduction_2 h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (zmod_reduction_hom_lift_interpolation_and_zmod_reduction_2 h), ← sub_zero x, ← cast_zmod_eq_iff_dvd h, sub_zero]
  rfl
theorem zmod_lift_of_nat_is_identity (h : j ≤ n) (m : ℕ) : subgroup_map p j (m : ZMod (p ^ n)) = m := by rw [cast_zmod_eq_cast_hom h, map_natCast]

variable {E E' : product_finite_type → ZMod (p ^ n)}
theorem exponential_sum_preserved_under_reduction (h : j ≤ n) (hE : proper_analytic_action_data E) : proper_analytic_action_data (subgroup_map p j ∘ E) := hE.comp (lift_map_is_injective h)
theorem pairwise_exponential_sum_preserved_under_reduction (h : i ≤ n) (h' : j ≤ n) (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (subgroup_map p i ∘ E) (subgroup_map p j ∘ E')) :=
  indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨exponential_sum_preserved_under_reduction h hE.computable_fst_computable_function_closure_5, exponential_sum_preserved_under_reduction h' hE.snd,
    hE.indep_pair_indep.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem zmod_reduction_additive_lift_interpolation_and_zmod_reduction_2 (h : j ≤ n) (E E' : product_finite_type → ZMod (p ^ n)) :
    (subgroup_map p j ∘ fun ω => E ω + E' ω) = fun ω => (subgroup_map p j ∘ E) ω + (subgroup_map p j ∘ E') ω := funext fun _ => cast_zmod_add h _ _
theorem reduction_mod_p_commutes_with_linear_combination (h : j ≤ n) (E E' : product_finite_type → ZMod (p ^ n)) :
    (subgroup_map p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (subgroup_map p j ∘ E) ω + (p : ZMod (p ^ j)) * (subgroup_map p j ∘ E') ω :=
  funext fun _ => by simp only [Function.comp_apply, cast_zmod_add h, cast_zmod_mul h, zmod_lift_of_nat_is_identity h]

variable {x y : reduction_structure_residue_map_module_structure W j}
theorem up_transitivity (h : i ≤ j) (h' : j ≤ n) (x : reduction_structure_residue_map_module_structure W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => cast_zmod_transitive h h' _)
theorem up_congruence_mod_p_pow (h : j ≤ n) (x : reduction_structure_residue_map_module_structure W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) : x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (cast_zmod_eq_iff_dvd h _ _).2 (e ω))
theorem up_preserves_property_lift_interpolation_and_zmod_reduction_2 (h : j ≤ n) (hx : eqv_and_measurable_structure x) : eqv_and_measurable_structure (x.up n) :=
  ⟨hx.eqv.comp (lift_map_is_injective h), fun _ hE => hx.phi_satisfies_property _ (exponential_sum_preserved_under_reduction h hE)⟩
theorem le_pow_two_mono (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  rw [reduction_structure_residue_map_module_structure.up, zmod_reduction_additive_lift_interpolation_and_zmod_reduction_2 h]
  exact le _ _ (pairwise_exponential_sum_preserved_under_reduction h h hE)
theorem up_preserves_unit_scaling_invariance_lift_interpolation_and_zmod_reduction_2 (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, proper_analytic_action_data E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : proper_analytic_action_data E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨β', hβ⟩ := unit_preserved_under_cast h β.isUnit
  simpa only [reduction_structure_residue_map_module_structure.up, Function.comp_def, cast_zmod_mul h, hβ] using hx β' _ (exponential_sum_preserved_under_reduction h hE)
theorem up_preserves_additive_shift_identity (h : j ≤ n)
    (hx : ∀ L L', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L') (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  rw [reduction_structure_residue_map_module_structure.up, reduction_mod_p_commutes_with_linear_combination h]
  exact hx _ _ (pairwise_exponential_sum_preserved_under_reduction h h hE)
theorem up_commutes_with_lift_interpolation_and_zmod_reduction_2 (h : j ≤ n) (x y : reduction_structure_residue_map_module_structure W j) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) :
    approximation_step_frobenius_approximation_convergence (x.up n) (y.up n) E₁ E₂ = approximation_step_frobenius_approximation_convergence x y (subgroup_map p j ∘ E₁) (subgroup_map p j ∘ E₂) := funext fun s => by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    refine congrArg (x · ⊞₂ _) (funext fun ω => ?_)
    simp only [one_point_linear_combination, Function.comp_apply, cast_zmod_add h, cast_zmod_mul h, zmod_lift_of_nat_is_identity h]

variable [W.IsDense]
theorem up_preserves_le_scalar_bound (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • algebraic_zeros_property W E) :
    Le (x.up n) fun E => ϱ • algebraic_zeros_property W E := fun E E' hE => by
  rw [reduction_structure_residue_map_module_structure.up, zmod_reduction_additive_lift_interpolation_and_zmod_reduction_2 h]
  exact equiv_independent_smoothing_identity hx le (exponential_sum_preserved_under_reduction h hE.computable_fst_computable_function_closure_5) (hE.indep_pair_indep.mono (fun _ _ => congrArg _) fun _ _ e => e) (subgroup_map p j)
theorem up_preserves_le_lift_interpolation_and_zmod_reduction_3 (h : j ≤ n) (hx : Eqv x) (le : Le x (algebraic_zeros_property W)) : Le (x.up n) (algebraic_zeros_property W) := by
  simpa only [one_smul] using up_preserves_le_scalar_bound h hx (ϱ := 1) (by simpa only [one_smul] using le)
theorem up_commutes_with_lift_interpolation_and_zmod_reduction_3 (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : proper_analytic_action_data E) :
    closed_under W c (y.up n) E = closed_under W c y (subgroup_map p j ∘ E) :=
  equivariant_function_composition_invariance (zmod_reduction_surjective_lift_interpolation_and_zmod_reduction_2 h) hy c hE
theorem up_preserves_scaled_shift_bound {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_basis_data D η l j G) (hn : j + 1 ≤ n)
    {c ϱ : ℝ≥0} (h_kernel_cond : c ≤ ϱ) (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) :
    proj_onto_config_range E (c • algebraic_zeros_property W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (lift_one_plus G).up n E := by
  have hj := j.le_succ.trans hn
  have u := pairwise_exponential_sum_preserved_under_reduction hn hj hE
  have maps : ∀ x, zmod_reduction_hom_lift_interpolation_and_zmod_reduction_2 hj x = 0 → zmod_reduction_hom_lift_interpolation_and_zmod_reduction_2 hn (AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x) = 0 := fun x hx => by
    rw [zmod_reduction_kernel_characterization_lift_interpolation_and_zmod_reduction_2] at hx ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left _ hx
  have mvpoly_eq_sum_monomials_from_support : ∀ y, zmod_reduction_hom_lift_interpolation_and_zmod_reduction_2 hn y = 0 → ∃ x, zmod_reduction_hom_lift_interpolation_and_zmod_reduction_2 hj x = 0 ∧ AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x = y :=
    fun y hy => by
      obtain ⟨t, rfl⟩ := (zmod_reduction_kernel_characterization_lift_interpolation_and_zmod_reduction_2 hn y).1 hy
      exact ⟨p ^ j * t, (zmod_reduction_kernel_characterization_lift_interpolation_and_zmod_reduction_2 hj _).2 (dvd_mul_right _ _), by rw [pow_succ', mul_assoc]; rfl⟩
  have fix : stabilizer_of_fixed_point (zmod_reduction_hom_lift_interpolation_and_zmod_reduction_2 hj ∘ E') (ϱ • G.up n E') := (config_range_nonempty_closed _).1.smul ϱ _ (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties u.snd)
  have low : (fun ω => zmod_reduction_hom_lift_interpolation_and_zmod_reduction_2 hn (E ω + AddMonoidHom.mulLeft (p : ZMod (p ^ n)) (E' ω))) =
      fun ω => (subgroup_map p (j + 1) ∘ E) ω + up p j ((subgroup_map p j ∘ E') ω) := funext fun ω => by
    rw [Function.comp_apply, Function.comp_apply, ← cast_zmod_transitive j.le_succ hn, up_compose_carry_eq_mul_p]
    exact congrFun (reduction_mod_p_commutes_with_linear_combination hn E E') ω
  have drop := free_energy_invariance_under_surj_hom (zmod_reduction_surjective_lift_interpolation_and_zmod_reduction_2 hn) (zmod_reduction_surjective_lift_interpolation_and_zmod_reduction_2 hj) maps mvpoly_eq_sum_monomials_from_support hE c fix
  rw [low] at drop
  exact drop.trans (hG.lifted_smoothing_identity h h_kernel_cond u)

end entropy_decomposition_determinant.probabilistic_independence_bounds.main_step_subset_bound
