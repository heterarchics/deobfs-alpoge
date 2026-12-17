import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3
import Proofs.approximation_implication_chain
import Proofs.conjugation_action_shift
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data
open bounded_height_framework_2.E (integer_valued_function exists_nonvanishing_homogeneous transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (primrec_fst_of_tuple)

private theorem approx_map_preserves_norm {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) (z : W.M.F) :
    hermitian_norm (W.sigma_fst_is_type_fn g z).shift_by_neg_mean = hermitian_norm z.shift_by_neg_mean := by
  have e : (W.sigma_fst_is_type_fn g z).shift_by_neg_mean = W.sigma_fst_is_type_fn g z.shift_by_neg_mean := by rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, W.action_preserves_admissible_group_action]; rfl
  rw [e, normed_smul_metric_space.hermitian_norm, normed_smul_metric_space.hermitian_norm, ← (W.action_isometry_admissible_group_action g).dist_eq z.shift_by_neg_mean 0, W.action_fixes_zero]

private theorem approx_map_distance_bound {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) (z : W.M.F) :
    dist z (W.sigma_fst_is_type_fn g z) ≤ 2 * hermitian_norm z.shift_by_neg_mean := by
  have e : dist z (W.sigma_fst_is_type_fn g z) = dist z.shift_by_neg_mean (W.sigma_fst_is_type_fn g z.shift_by_neg_mean) := by
    rw [← step_function_structure_entropy_decomposition_determinant.shift_preserves_distance_orthogonal_pair_lattice_steps z (W.sigma_fst_is_type_fn g z) (-z.step_mean)]
    rfl
  have e0 : dist 0 (W.sigma_fst_is_type_fn g z.shift_by_neg_mean) = hermitian_norm z.shift_by_neg_mean := by
    rw [← W.action_fixes_zero g, (W.action_isometry_admissible_group_action g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.shift_by_neg_mean (W.sigma_fst_is_type_fn g z.shift_by_neg_mean) ≤ dist z.shift_by_neg_mean 0 + dist 0 (W.sigma_fst_is_type_fn g z.shift_by_neg_mean) := dist_triangle _ _ _
    _ = 2 * hermitian_norm z.shift_by_neg_mean := by rw [e0, two_mul]; rfl

private theorem alt_approx_preserves_norm {A : masking_structure} (P : A.homogeneous_prime_annihilator) (y : A.M.F) :
    hermitian_norm (A.fiber_map_x P y).shift_by_neg_mean = hermitian_norm y.shift_by_neg_mean := by
  change hermitian_norm ((A.fiber_map_x P y).is_unit_translation (-(A.fiber_map_x P y).step_mean)) = hermitian_norm (y.is_unit_translation (-y.step_mean))
  rw [masking_structure.map_preserves_lattice_configuration_box_element_3, ← masking_structure.proj_translation, masking_structure.map_preserves_lattice_configuration_box_element_4]

private def mod_q_linear_map_from_integer_function {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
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
    mod_q_linear_map_from_integer_function q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have ratio_le_sum_cross : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [ratio_le_sum_cross]
  simp [mod_q_linear_map_from_integer_function, Finset.sum_apply]

private theorem additive_map_mod_q_surjective {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : surjective_pair_condition ψ) : Function.Surjective (mod_q_linear_map_from_integer_function q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, ratio_le_sum_cross⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [additive_map_commutes_with_zmod_reduction q hψ.1, ratio_le_sum_cross]
  exact funext hk

theorem sieve_implies_representability_chain : prop_chain_e := by
  intro hM hT h_bound_61 A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_component, witness_p, h_instance, -⟩ :=
    bounded_height_framework_2.E.all_axioms_conjunction_holds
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
    · change (A.project_x P).sigma_fst_is_type_fn g (u ⊞₂ u') = u ⊞₂ u'
      rw [admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have bounded_function_finset := normed_smul_metric_space.shift_isometry (A.fiber_map_x P y) (A.fiber_map_x P y') u u'
      have triangular_map := dist_triangle (A.fiber_map_x P (y ⊞₂ y')) (A.fiber_map_x P y ⊞₂ A.fiber_map_x P y') (u ⊞₂ u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨step_function_structure_entropy_decomposition_determinant.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := bounded_height_framework_2.E.ultraproduct_transfer_framework.approximation_transfer_3.row_op_closed_property.comp_commutes_with_transform
        (⟨((A.project_x P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.project_x P).M.Sub Unit →o (A.project_x P).M.Sub Unit) ((A.project_x P).log_bound_invariant g Unit)
        (((A.project_x P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (step_function_structure_entropy_decomposition_determinant.comp φ hφ) (hu g hg))
    · have e1 : A.fiber_map_x P (step_function_structure_entropy_decomposition_determinant.comp φ hφ y) = step_function_structure_entropy_decomposition_determinant.comp φ hφ (A.fiber_map_x P y) :=
        bounded_height_framework_2.E.ultraproduct_transfer_framework.approximation_transfer_3.row_op_closed_property.comp_commutes_with_transform (A.subgroup_map P) (A.preserves_lattice_configuration_box_element P) (A.top_is_top_lattice_configuration_box_element P) hφ
          hL.continuous y
      rw [e1]
      refine ((step_function_structure_entropy_decomposition_determinant.comp_lipschitz hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have h_witt_in_filter := h_component _ (transformed_process g F) (primrec_fst_of_tuple φ F) _ p p' (witness_p _ F E p hE hloc g) hoff
    have h_k_exists_2 := h_instance _ (primrec_fst_of_tuple φ F) (fun α => loc_rename g (E α)) (p + p') F (mod_q_linear_map_from_integer_function _ ψ) h_witt_in_filter
      (additive_map_mod_q_surjective _ hψ) fun ω => by
        rw [additive_map_commutes_with_zmod_reduction _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => primrec_fst_of_tuple φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ h_k_exists_2
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change mod_q_linear_map_from_integer_function _ ψ (fun α => loc_rename g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          mod_q_linear_map_from_integer_function _ ψ (fun α => loc_rename g (E α) ω) β
        refine congrArg (fun v => mod_q_linear_map_from_integer_function _ ψ v β) (funext fun α => ?_)
        exact congrFun ((bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth.conjugation_action_identity_main_implication_chain_2 g h (E α)).trans (congrArg (loc_rename g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.fiber_map_x P (g⁻¹ • y) = g⁻¹ • A.fiber_map_x P y from masking_structure.equivariant_under_to P g⁻¹ y, _root_.dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.fiber_map_x P (g • y) = g • A.fiber_map_x P y := masking_structure.equivariant_under_to P g y
    have hd' : dist (g • A.fiber_map_x P y) (g • u) ≤ e := by rwa [_root_.dist_smul]
    refine ⟨_, fun ω α => loc_rename g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, loc_rename (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [loc_rename] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := approx_map_distance_bound (A.project_x P) g' (g • A.fiber_map_x P y)
      rw [show (A.project_x P).sigma_fst_is_type_fn g' (g • A.fiber_map_x P y) = g' • g • A.fiber_map_x P y from rfl] at hz
      have hc : hermitian_norm (g • A.fiber_map_x P y).shift_by_neg_mean = hermitian_norm y.shift_by_neg_mean :=
        (approx_map_preserves_norm (A.project_x P) g (A.fiber_map_x P y)).trans (alt_approx_preserves_norm P y)
      have h1 := dist_triangle4 (g • u) (g • A.fiber_map_x P y) (g' • g • A.fiber_map_x P y) (g' • g • u)
      have h2 : dist (g' • g • A.fiber_map_x P y) (g' • g • u) ≤ e := by rwa [_root_.dist_smul]
      rw [dist_comm] at hd'
      linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
