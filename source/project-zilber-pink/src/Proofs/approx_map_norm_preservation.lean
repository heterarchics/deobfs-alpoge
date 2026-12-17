import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3
import Proofs.approximation_implication_chain
import Proofs.conjugation_action_shift
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

private theorem approx_map_preserves_norm {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) (z : W.M.F) :
    p_adic_norm_formula (W.map_submodule_by_linear g z).is_rat_of = p_adic_norm_formula z.is_rat_of := by
  have e : (W.map_submodule_by_linear g z).is_rat_of = W.map_submodule_by_linear g z.is_rat_of := by rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, W.invariant_under_group_action_admissible_group_action_2]; rfl
  rw [e, normed_smul_metric_space.p_adic_norm_formula, normed_smul_metric_space.p_adic_norm_formula, ← (W.action_isometry_admissible_group_action g).dist_eq z.is_rat_of 0, W.action_fixes_zero]

private theorem approx_map_distance_bound {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) (z : W.M.F) :
    dist z (W.map_submodule_by_linear g z) ≤ 2 * p_adic_norm_formula z.is_rat_of := by
  have e : dist z (W.map_submodule_by_linear g z) = dist z.is_rat_of (W.map_submodule_by_linear g z.is_rat_of) := by
    rw [← step_function_structure_entropy_decomposition_determinant.dist_preserved_under_step_map z (W.map_submodule_by_linear g z) (-z.step_mean)]
    rfl
  have e0 : dist 0 (W.map_submodule_by_linear g z.is_rat_of) = p_adic_norm_formula z.is_rat_of := by
    rw [← W.action_fixes_zero g, (W.action_isometry_admissible_group_action g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.is_rat_of (W.map_submodule_by_linear g z.is_rat_of) ≤ dist z.is_rat_of 0 + dist 0 (W.map_submodule_by_linear g z.is_rat_of) := dist_triangle _ _ _
    _ = 2 * p_adic_norm_formula z.is_rat_of := by rw [e0, two_mul]; rfl

private theorem alt_approx_preserves_norm {A : masking_structure} (P : A.e7_structure) (y : A.M.F) :
    p_adic_norm_formula (A.field_map P y).is_rat_of = p_adic_norm_formula y.is_rat_of := by
  change p_adic_norm_formula ((A.field_map P y).translate_step (-(A.field_map P y).step_mean)) = p_adic_norm_formula (y.translate_step (-y.step_mean))
  rw [masking_structure.map_preserves_lattice_configuration_box_element_3, ← masking_structure.proj_translation, masking_structure.map_preserves_lattice_configuration_box_element_4]

private def modular_lift_homomorphism {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]

private theorem additive_map_commutes_with_zmod_reduction {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    modular_lift_homomorphism q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have boolean_component_weight : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [boolean_component_weight]
  simp [modular_lift_homomorphism, Finset.sum_apply]

private theorem additive_map_mod_q_surjective {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : surjective_pair_condition ψ) : Function.Surjective (modular_lift_homomorphism q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, boolean_component_weight⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [additive_map_commutes_with_zmod_reduction q hψ.1, boolean_component_weight]
  exact funext hk

theorem sieve_implies_representability_chain : prop_chain_e := by
  intro hM hT h_bound_61 A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_component, witness_p, h_instance, -⟩ :=
    bounded_height_framework.E.all_axioms_conjunction_holds
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP theta_in_nonunits
    exact ⟨S.scaled_y0 w a P E, fun g hg => (h_bound_61 S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · change (A.lift_zmod_equidistribution_approximation P).map_submodule_by_linear g (u ⊞₂ u') = u ⊞₂ u'
      rw [admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have pair_set_bounded_dependence_structure := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (A.field_map P y) (A.field_map P y') u u'
      have three_way_shifted_sum := dist_triangle (A.field_map P (y ⊞₂ y')) (A.field_map P y ⊞₂ A.field_map P y') (u ⊞₂ u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨step_function_structure_entropy_decomposition_determinant.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.row_op_closed_property.comp_commutes_with_transform
        (⟨((A.lift_zmod_equidistribution_approximation P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.lift_zmod_equidistribution_approximation P).M.Sub Unit →o (A.lift_zmod_equidistribution_approximation P).M.Sub Unit) ((A.lift_zmod_equidistribution_approximation P).log_bound_invariant g Unit)
        (((A.lift_zmod_equidistribution_approximation P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (step_function_structure_entropy_decomposition_determinant.comp φ hφ) (hu g hg))
    · have e1 : A.field_map P (step_function_structure_entropy_decomposition_determinant.comp φ hφ y) = step_function_structure_entropy_decomposition_determinant.comp φ hφ (A.field_map P y) :=
        bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.row_op_closed_property.comp_commutes_with_transform (A.truncated_composition_in_kernel P) (A.preserves_lattice_configuration_box_element P) (A.top_is_top_lattice_configuration_box_element P) hφ
          hL.continuous y
      rw [e1]
      refine ((step_function_structure_entropy_decomposition_determinant.lipschitz_composition_preserves_lipschitz hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have h_witt_in_filter := h_component _ (transformed_process g F) (primrec_fst_of_tuple φ F) _ p p' (witness_p _ F E p hE hloc g) hoff
    have h_k_exists_3 := h_instance _ (primrec_fst_of_tuple φ F) (fun α => loc_action g (E α)) (p + p') F (modular_lift_homomorphism _ ψ) h_witt_in_filter
      (additive_map_mod_q_surjective _ hψ) fun ω => by
        rw [additive_map_commutes_with_zmod_reduction _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => primrec_fst_of_tuple φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ h_k_exists_3
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change modular_lift_homomorphism _ ψ (fun α => loc_action g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          modular_lift_homomorphism _ ψ (fun α => loc_action g (E α) ω) β
        refine congrArg (fun v => modular_lift_homomorphism _ ψ v β) (funext fun α => ?_)
        exact congrFun ((bounded_height_framework.E.sieve_parameter_context.conjugation_action_identity_main_implication_chain_2 g h (E α)).trans (congrArg (loc_action g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.field_map P (g⁻¹ • y) = g⁻¹ • A.field_map P y from masking_structure.restriction_commutes_with_map P g⁻¹ y, _root_.dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.field_map P (g • y) = g • A.field_map P y := masking_structure.restriction_commutes_with_map P g y
    have hd' : dist (g • A.field_map P y) (g • u) ≤ e := by rwa [_root_.dist_smul]
    refine ⟨_, fun ω α => loc_action g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, loc_action (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [loc_action] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := approx_map_distance_bound (A.lift_zmod_equidistribution_approximation P) g' (g • A.field_map P y)
      rw [show (A.lift_zmod_equidistribution_approximation P).map_submodule_by_linear g' (g • A.field_map P y) = g' • g • A.field_map P y from rfl] at hz
      have hc : p_adic_norm_formula (g • A.field_map P y).is_rat_of = p_adic_norm_formula y.is_rat_of :=
        (approx_map_preserves_norm (A.lift_zmod_equidistribution_approximation P) g (A.field_map P y)).trans (alt_approx_preserves_norm P y)
      have h1 := dist_triangle4 (g • u) (g • A.field_map P y) (g' • g • A.field_map P y) (g' • g • u)
      have h2 : dist (g' • g • A.field_map P y) (g' • g • u) ≤ e := by rwa [_root_.dist_smul]
      rw [dist_comm] at hd'
      linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
