import Proofs.cayley_transform_properties
import Proofs.coprod_block_matrix
import Proofs.block_diagonal_reindex

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_coordinate_subalgebra
open Matrix Complex almost_complex_lattice_automorphic Filter Topology Module augmented_filter_structure automorphic_transfer_framework.L
open matrix_quadratic_form_bounds (triplet_structure extract_row_from_torus conjugate_tau)
open theta_series_lie_algebra (delta_i extended_siegel_domain lifted_char_poly_eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {T T' Y Y' : triplet_structure (g + r)} {B : augmented_filter_structure g} {x : B.P r}

def projection_pair_data (T T' Y : triplet_structure (g + r)) : Prop := ∃ k : triplet_structure (g + r), k.det ≠ 0 ∧ extract_row_from_torus T' * k = lifted_char_poly_eval T * fromRows (1 : triplet_structure (g + r)) Y
theorem projection_pair_data.ad_orthogonality (d : (lifted_char_poly_eval T).det ≠ 0) (h : projection_pair_data T T' Y) : ((lifted_char_poly_eval T)⁻¹ * extract_row_from_torus T').toRows₁.det ≠ 0 ∧
    Y * ((lifted_char_poly_eval T)⁻¹ * extract_row_from_torus T').toRows₁ = ((lifted_char_poly_eval T)⁻¹ * extract_row_from_torus T').toRows₂ := by
  obtain ⟨k, -, e⟩ := h
  replace e := congrArg (fun X : Matrix (matrix_quadratic_form_bounds.fin_g_coproduct (g + r)) (Fin (g + r)) ℂ => (lifted_char_poly_eval T)⁻¹ * X) e
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ d.isUnit, Matrix.one_mul] at e
  rw [← fromRows_toRows ((lifted_char_poly_eval T)⁻¹ * extract_row_from_torus T'), fromRows_mul, fromRows_ext_iff] at e
  exact ⟨det_ne_zero_of_right_inverse e.1, by rw [← e.2, mul_assoc, mul_eq_one_comm.1 e.1, mul_one]⟩
theorem projection_pair_data.is_lift_unique (d : (lifted_char_poly_eval T).det ≠ 0) (h : projection_pair_data T T' Y) (h' : projection_pair_data T T' Y') : Y = Y' :=
  ((isUnit_iff_isUnit_det _).2 (h.ad_orthogonality d).1.isUnit).mul_right_cancel ((h.ad_orthogonality d).2.trans (h'.ad_orthogonality d).2.symm)
theorem projection_pair_data.nondegenerate_implies_pure (h : projection_pair_data T T' Y) : delta_i T' * (1 + delta_i Y) = delta_i T + conjugate_tau (delta_i T) * delta_i Y := by
  obtain ⟨k, -, e⟩ := h
  have n : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j e => by have := congrArg Fin.val e; simp at this; omega
  rw [lifted_char_poly_eval, fromCols_mul_fromRows, Matrix.mul_one, extract_row_from_torus, fromRows_mul, Matrix.one_mul] at e
  have e1 : ∀ i j, k (Fin.castAdd r i) (Fin.castAdd r j) = (1 + delta_i Y) i j := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, extract_row_from_torus, theta_series_lie_algebra.low, delta_i, one_apply] using congrFun (congrFun e (.inr (Fin.castAdd r i))) (Fin.castAdd r j)
  have e2 : ∀ i j, k (Fin.natAdd g i) (Fin.castAdd r j) = 0 := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, extract_row_from_torus, theta_series_lie_algebra.low, one_apply, n] using congrFun (congrFun e (.inr (Fin.natAdd g i))) (Fin.castAdd r j)
  ext i j
  simpa [mul_apply, Fin.sum_univ_add, extract_row_from_torus, theta_series_lie_algebra.low, delta_i, conjugate_tau, e1, e2, (n _ _).symm] using
    congrFun (congrFun e (.inl (Fin.castAdd r i))) (Fin.castAdd r j)

theorem root_system_extension_property (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] triplet_structure (g + r)) (L : _ →ₗ[ℂ] vec_2 B.E.n ℂ), good_data_structure_padic_valuation_ring (B.X r) x to_lex_ordering ch V₀ V φ ∧ (∀ v, v ∘ Sum.inr = 0 → v ∈ V) ∧
    (∀ z ∈ B.X r, L (ch z) = B.E.co (B.shifted_value x) (B.shifted_value z) ∧ ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ projection_pair_data x.1 z.1 (Y w)) ∧
    ∀ 𝔨, theta_series_lie_algebra.compatible_tau_lie 𝔨 x.1 → ∃ U : Submodule ℂ (Fin m → ℂ), finrank ℂ U = theta_series_lie_algebra.product_height 𝔨 x.1 ∧
      ∀ z ∈ B.X r, z.1 ∈ theta_series_lie_algebra.shifted_set 𝔨 x.1 ↔ ch z ∘ Sum.inl ∈ U := by
  obtain ⟨𝔭, p, q⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  obtain ⟨q_bracket_bound, pm_identity, -⟩ := q _ h.1
  obtain ⟨Ω, Φ, Ξ, ⟨o, matrix_map_subtype, approx_zero_diophantine_approximation_main_3, equiv_lift_commute, im⟩, analytic, ind, scaling_factor_existence, -, sub⟩ := a.l.chart_existence g r 𝔭 _ (q_bracket_bound.top_divides_y0 a.l)
  have d := (a.l.complex_conjugation_axioms_2 g r _ h.1).1
  have y0_in_domain_X : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  let Y := Fintype.linearCombination ℂ Ξ
  have iY : Function.Injective Y := (injective_iff_map_eq_zero Y).2 fun w e => funext (Fintype.linearIndependent_iff.1 ind w e)
  replace scaling_factor_existence : ∀ w ∈ Ω, projection_pair_data x.1 (Φ w) (Y w) := scaling_factor_existence
  let ω := Function.invFunOn Φ Ω
  have w_of_EE_identity : ∀ T ∈ extended_siegel_domain g r, ω T ∈ Ω ∧ Φ (ω T) = T := fun T m => Function.invFunOn_pos ((im.trans pm_identity).ge m)
  have w_of_WEx_identity : ∀ T ∈ extended_siegel_domain g r, projection_pair_data x.1 T (Y (ω T)) := fun T m => by simpa only [(w_of_EE_identity T m).2] using scaling_factor_existence _ (w_of_EE_identity T m).1
  have W_cubed_zero : ∀ w ∈ Ω, Φ w ∈ extended_siegel_domain g r ∧ ω (Φ w) = w := fun w m =>
    have := (im.trans pm_identity).le ⟨w, m, rfl⟩
    ⟨this, iY ((w_of_WEx_identity _ this).is_lift_unique d (scaling_factor_existence w m))⟩
  obtain ⟨b, -, s⟩ := transfer_structure_congruence.def_family_of_subgroups.good_config_implies_basis B.pi_single_one_degree_bound
  obtain ⟨Λ, hΛ⟩ := exists_with_subfield_closure s a.G.f.complexification_tensor_lift a.G.f.block_decomp_3 y.ch y.aut (τ := delta_i x.1) h.1.2
  obtain ⟨ψ, hψ⟩ := analytic_extension_from_subalgebra fun k => cayley_transform_composition_bound y.ch y.aut h.2 y0_in_domain_X (p := id) (fun _ => id) (.iInf_mem_x fun i => .of_exists_and_bound (coordinate_function_in_subalgebra i)) (LinearMap.proj k)
  obtain ⟨l, hl⟩ := Y.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 iY)
  let ch := fun z : B.P r => Sum.elim (ω z.1) (B.D.co x.2 z.2)
  have im_zero_is_lipschitz : ch '' B.X r = LinearMap.funLeft ℝ ℂ Sum.inl ⁻¹' Ω ∩ LinearMap.funLeft ℝ ℂ Sum.inr ⁻¹' (B.D.co x.2 '' B.D.X) :=
    Set.ext fun v => ⟨fun ⟨z, m, e⟩ => e ▸ ⟨(w_of_EE_identity _ m.1).1, _, m.2, rfl⟩, fun ⟨m, u, m', e⟩ => ⟨(Φ _, u), ⟨(W_cubed_zero _ m).1, m'⟩,
      funext (Sum.rec (congrFun (W_cubed_zero _ m).2) (congrFun e))⟩⟩
  have matrix_entry_bound_conjTranspose : ∀ {α β : Type} (f : α → β) (v : β → ℂ), Tendsto (· ∘ f) (𝓝 v) (𝓝 (v ∘ f)) := fun f v =>
    (continuous_pi fun i => continuous_apply (f i)).tendsto v
  have approx_of_leq_R : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → β) (v : β → ℂ), AnalyticAt ℂ (fun v : β → ℂ => v ∘ f) v := fun f v =>
    (LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ f)).analyticAt v
  let F := fun {α : Type} u => (LinearMap.eqLocus (B.D.pm u).mulVecLin .id).comap (LinearMap.funLeft ℂ ℂ (Sum.inr (α := α)))
  refine ⟨_, ch, LinearMap.eqLocus (LinearMap.funLeft ℂ ℂ (Sum.inl ∘ Prod.swap)) (LinearMap.funLeft ℂ ℂ Sum.inl) ⊓ F B.D.y₀, F x.2,
    fun v => Sum.elim (theta_series_lie_algebra.eval_grid_pair (Φ (v ∘ Sum.inl))) (ψ (v ∘ Sum.inr)), Y, transfer_structure_congruence.subspace_data_structure.matrix_sum_linear_map ℂ B.e ∘ₗ LinearMap.prod
      (Λ ∘ₗ ⟨⟨delta_i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ Y ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl) (LinearMap.funLeft ℂ ℂ Sum.inr),
    ⟨h, funext (Sum.rec (congrFun ((congrArg ω equiv_lift_commute).symm.trans (W_cubed_zero 0 approx_zero_diophantine_approximation_main_3).2)) (congrFun co_diag_zero)), fun z m z' m' e => Prod.ext ?g1
      (inj_on_cayley_transform y.ch y.aut h.2 m.2 m'.2 (congrArg (· ∘ Sum.inr) e)), im_zero_is_lipschitz ▸ (matrix_map_subtype.linear_preimage _).inter
        ((co_image_is_convex y.hc y.coe h.2).linear_preimage _), fun z m => ⟨(pm_co_fixed_point_eventually y.ch h.2 m.2).1, ?g2⟩,
      ⟨fun z m => ⟨funext fun i => m.1.1.apply i.1 i.2, (pm_co_fixed_point_eventually y.ch y0_in_domain_X m.2).1⟩, ?eta2_over_eta3_cubed⟩, .iInf_mem_x (Sum.rec (fun i => ?analytic_zeta_polynomial_dependence_result) fun i => ?integer_null_vector_existence_result),
      fun z m => ⟨analyticAt_pi_iff.2 (Sum.rec (fun i => ?existence_bound_lie_auxiliary) fun i => ?main_hypotheses_implication_lie_lattice_entry_bounds), ?secondary_hypotheses_implication⟩⟩, fun v e => ?esymm_small_valuation_identity_gaussian_sum_period_domain,
    fun z m => ⟨?g_ge_ten, rfl, fun w => ⟨fun e => e ▸ w_of_WEx_identity _ m.1, fun e => iY ((w_of_WEx_identity _ m.1).is_lift_unique d e)⟩⟩, fun 𝔨 n => ?ad_level_one_maps_to_level_two⟩
  case g1 => exact (w_of_EE_identity _ m.1).2.symm.trans ((congrArg (fun v => Φ (v ∘ Sum.inl)) e).trans (w_of_EE_identity _ m'.1).2)
  case g2 =>
    rw [im_zero_is_lipschitz]
    filter_upwards [(matrix_entry_bound_conjTranspose Sum.inl (ch z)).eventually (o.mem_nhds (w_of_EE_identity _ m.1).1), (matrix_entry_bound_conjTranspose Sum.inr (ch z)).eventually (pm_co_fixed_point_eventually y.ch h.2 m.2).2]
      with v i j k using ⟨i, j k⟩
  case eta2_over_eta3_cubed =>
    filter_upwards [(matrix_entry_bound_conjTranspose Sum.inr (to_lex_ordering x)).eventually (pm_co_fixed_point_eventually y.ch y0_in_domain_X h.2).2, ((continuous_pi fun i => continuous_pi fun j =>
      continuous_apply (Sum.inl (Fin.castAdd r i, Fin.castAdd r j))).tendsto (to_lex_ordering x)).eventually
        (automorphic_forms.integer_matrix_properties.symmetrize_nearby_membership ((automorphic_forms.integer_matrix_properties.symmetrize_idempotent h.1.2).symm ▸ h.1.2))] with v i j k
    obtain ⟨u, m, e⟩ := i k.2
    have s : ∀ i j, v (.inl (j, i)) = v (.inl (i, j)) := fun i j => congrFun k.1 (i, j)
    refine ⟨(of fun i j => v (.inl (i, j)), u), ⟨⟨Matrix.ext s, ?_⟩, m⟩, funext (Sum.rec (fun _ => rfl) (congrFun e))⟩
    convert j using 1
    ext i j
    simp only [automorphic_forms.integer_matrix_properties.witt_trunc_lift, of_apply, submatrix_apply, s (Fin.castAdd r i)]
    ring
  case analytic_zeta_polynomial_dependence_result =>
    have height_zero_real : weakly_in_subalgebra (proportional_entries_from (B.X r) to_lex_ordering) fun z => extract_row_from_torus z.1 :=
      .iInf_mem_x (Sum.rec (fun i => .iInf_mem_x fun j => .of_exists_and_bound (coordinate_function_in_subalgebra (Sum.inl (i, j)))) fun i => .const ((1 : triplet_structure (g + r)) i))
    have r1 := height_zero_real.linear_combination_of_evaluations (mulLeftLinearMap _ ℂ (lifted_char_poly_eval x.1)⁻¹)
    have r2 : weakly_in_subalgebra (proportional_entries_from (B.X r) to_lex_ordering) fun z => Y (ω z.1) := .iInf_mem_x fun i => .solve (M := fun z : B.P r => ((lifted_char_poly_eval x.1)⁻¹ * extract_row_from_torus z.1).toRows₁ᵀ)
      (b := fun z : B.P r => ((lifted_char_poly_eval x.1)⁻¹ * extract_row_from_torus z.1).toRows₂ i)
      (.iInf_mem_x fun i => .iInf_mem_x fun j => .of_exists_and_bound (r1 (entryLinearMap ℂ ℂ (Sum.inl j) i))) (.iInf_mem_x fun j => .of_exists_and_bound (r1 (entryLinearMap ℂ ℂ (Sum.inr i) j)))
      fun z m => ⟨(det_transpose _).trans_ne ((w_of_WEx_identity _ m.1).ad_orthogonality d).1, (mulVec_transpose _ _).trans (congrFun ((w_of_WEx_identity _ m.1).ad_orthogonality d).2 i)⟩
    replace r2 := (r2.linear_combination_of_evaluations l).linear_combination_of_evaluations (LinearMap.proj i)
    simp only [← LinearMap.comp_apply l, hl] at r2
    exact r2
  case integer_null_vector_existence_result =>
    exact (cayley_transform_composition_bound y.ch y.aut y0_in_domain_X h.2 (S := B.X r) (c := to_lex_ordering) (fun _ m => m.2) (.iInf_mem_x fun i => .of_exists_and_bound (coordinate_function_in_subalgebra (Sum.inr i)))).linear_combination_of_evaluations (LinearMap.proj i)
  case existence_bound_lie_auxiliary => exact (analytic i.1 i.2 _ (w_of_EE_identity _ m.1).1).comp_of_eq (approx_of_leq_R Sum.inl (ch z)) rfl
  case main_hypotheses_implication_lie_lattice_entry_bounds => exact (analyticAt_pi_iff.1 (hψ _ m.2).1 i).comp_of_eq (approx_of_leq_R Sum.inr (ch z)) rfl
  case secondary_hypotheses_implication => exact congrArg₂ Sum.elim (congrArg theta_series_lie_algebra.eval_grid_pair (w_of_EE_identity _ m.1).2) (hψ _ m.2).2
  case esymm_small_valuation_identity_gaussian_sum_period_domain =>
    change B.D.pm x.2 *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inr
    rw [e, mulVec_zero]
  case g_ge_ten =>
    exact ((transfer_structure_congruence.subspace_data_structure.product_map_commutes_with_co B.prod_card_bound y.ch (pi_in_X h.1) (pi_in_X m.1) h.2 m.2).trans
      (congrArg (transfer_structure_congruence.subspace_data_structure.vec_concat B.e · _) (hΛ _ m.1.2 _ (w_of_WEx_identity _ m.1).nondegenerate_implies_pure))).symm
  case ad_level_one_maps_to_level_two =>
    obtain ⟨U, u1, double_submodule_via_product, -⟩ := sub 𝔨 n
    rw [inf_eq_right.2 fun A u => (p A).2 (n.2.1 A u)] at u1
    exact ⟨U, u1, fun z m => (w_of_EE_identity _ m.1).2.subst (motive := fun T => T ∈ _ ↔ _) (double_submodule_via_product _ (w_of_EE_identity _ m.1).1)⟩

theorem existence_of_characterization_data (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] triplet_structure (g + r)), good_data_structure_padic_valuation_ring (B.X r) x to_lex_ordering ch V₀ V φ ∧
    (∀ z ∈ B.X r, ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ projection_pair_data x.1 z.1 (Y w)) ∧
    ∀ l, compatible_tau_lie l x → ∃ W ≤ V, finrank ℂ W = product_height l x ∧ shifted_set l x = {z ∈ B.X r | ch z ∈ W} := by
  obtain ⟨m, ch, V₀, V, φ, Y, L, t, v0, c, sub⟩ := root_system_extension_property a y h
  refine ⟨m, ch, V₀, V, φ, Y, t, fun z u => (c z u).2, fun l n => ?_⟩
  obtain ⟨U, -, u⟩ := sub _ n.1
  obtain ⟨n', e', -⟩ := (a.l.orbit_topology g r _ _ n.1).2.2.2.1 _ (membership_implies_domination a h.1)
  obtain ⟨U', r', u'⟩ := sub _ n'
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := E_fiber_correspondence a d n
  have s := fun U n => (y.le_H_plus_one_times_pi B.E U (B.shifted_value x) n).2.2.2.2.2
  let p := LinearMap.funLeft ℂ ℂ (Sum.inl : Fin m → Fin m ⊕ Fin B.D.n)
  let W := V ⊓ (U.comap p ⊓ (B.E.slice l.2 (B.shifted_value x)).comap L)
  have e : ∀ z ∈ B.X r, ch z ∈ W ↔ z ∈ shifted_set l x := fun z m => (and_iff_right (t.op z m).1).trans (and_congr (u z m).symm
    (((s _ n.2).1 _ (maps_into_E_X m)).trans (by rw [← (c z m).1]; rfl)).symm)
  have X : ∀ z ∈ shifted_set l x, z ∈ B.X r := fun z k => membership_X_r_iff k.1.1 k.2.1
  refine ⟨W, inf_le_left, ?_, Set.ext fun z => ⟨fun k => ⟨X z k, (e z (X z k)).2 k⟩, fun k => (e z k.1).1 k.2⟩⟩
  have matrix_right_inverse : W ⊓ LinearMap.ker L = U'.comap p ⊓ LinearMap.ker (LinearMap.funLeft ℂ ℂ Sum.inr) := by
    refine le_antisymm (t.le (inf_le_left.trans inf_le_left) fun z m k => ?_) (t.le (fun v k => v0 v k.2) fun z m k => ?_)
    · obtain ⟨i, j⟩ := (transfer_structure_congruence.subspace_data_structure.sum_embedding_injective _ _ _ _).1 (inj_on_cayley_transform y.ch y.aut (maps_into_E_X h) (maps_into_E_X m) (maps_into_E_X h)
        (((c z m).1.symm.trans k.2).trans co_diag_zero.symm))
      exact ⟨(u' z m).1 (e'.ge ⟨((e z m).1 k.1).1, preimage_membership a h.1 m.1 (B.pi_single_one_degree_bound.2.2.2.2.1.injOn m.1.2 h.1.2 i)⟩),
        (c z m).2.1.trans (j ▸ co_diag_zero)⟩
    · obtain ⟨i, i'⟩ := e'.le ((u' z m).2 k.1)
      have j := ((split_pi_fiber (B := B) a d (membership_implies_domination a h.1)).2.2 _ i').2
      rw [p_is_unit, eq_bottom_of, le_bot_iff.1 (map_le_self_coproduct_maps_and_lie_subalgebra_structure a), LieSubalgebra.bot_toSubmodule, Submodule.comap_bot, LinearMap.ker_eq_bot.2 B.pi_single_one_degree_bound.1, orbit_closure_of_bot,
        Submodule.mem_bot, sub_eq_zero] at j
      have j' : B.shifted_value z = B.shifted_value x := congrArg₂ _ j (inj_on_cayley_transform y.ch y.aut h.2 m.2 h.2 (((c z m).2.1.symm.trans k.2).trans co_diag_zero.symm))
      exact ⟨(e z m).2 ⟨i, maps_into_E_X m, by rw [j', sub_self]; exact zero_mem _⟩, (c z m).1.trans (j' ▸ co_diag_zero)⟩
  have matrix_left_inverse : W.map L = B.E.slice (p_lifts_to_ring l) (B.shifted_value x) := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (t.le inf_le_left fun z m k => ?_)) fun ζ k => ?_
    · exact (c z m).1.symm.subst (motive := (· ∈ _)) (((s _ f1).1 _ (maps_into_E_X m)).1 (f2 z ((e z m).1 k)))
    · obtain ⟨q, i, j⟩ := ((((tendsto_affine_line_at_zero _ ζ).eventually (pm_co_fixed_point_eventually y.ch f1.1 f1.1).2).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
      obtain ⟨ξ, rfl⟩ := k.2
      rw [co_diag_zero, zero_add, mulVec_smul, mulVecLin_apply, mulVec_mulVec, (almost_complex_lattice_automorphic.L.idempotent_elements f1.1).1] at i
      obtain ⟨b, i, i'⟩ := i rfl
      obtain ⟨z, o, rfl⟩ := l_fixes_vector_c b (((s _ f1).1 b i).2 (i' ▸ Submodule.smul_mem _ q k))
      exact (Submodule.smul_mem_iff _ j).1 ⟨_, (e z (X z o)).2 o, (c z (X z o)).1.trans i'⟩
  rw [matrix_full_rank L W, rank_formula_two_times_dim a n.1.2.1, ← r', ← (s _ f1).2.1, matrix_right_inverse, matrix_left_inverse, matrix_full_rank p, add_left_inj, ← zero_add (finrank ℂ U')]
  exact congrArg₂ _ (Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun v k => funext (Sum.rec (congrFun k.2) (congrFun k.1.2))))
    (congrArg (fun U : Submodule ℂ (Fin m → ℂ) => finrank ℂ U)
      (le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun w k => ⟨Sum.elim w 0, ⟨k, rfl⟩, rfl⟩))

theorem property_holds_analytic_coordinate_subalgebra_2 (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) : analytic_parametrization_property_automorphic_transfer_framework := fun g r B l x n => by
  obtain ⟨m, ch, V₀, V, φ, Y, t, c, s⟩ := existence_of_characterization_data a y d (membership_X_r_iff n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  have ta : ∀ W ≤ V, tangent_space_def {z ∈ B.X r | ch z ∈ W} x = W.map (fderiv ℂ φ (ch x)).toLinearMap := fun W w => t.tangent_space_def w
  refine ⟨?_, ?_, fun l' n' => ?_, {P | ∀ z ∈ shifted_set l x, MvPolynomial.eval (to_lex_ordering z) P = 0}, fun _ => id, fun Δ u => ?_⟩
  · obtain ⟨Ω, Φ, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no, no_divides_two_pow_l_plus_one, K_mul_no_le_two_pow, b, K_Co_no_mul_le_D_one⟩ := t.p_adic_lift_bound w k
    refine ⟨Ω, Φ, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no.trans e.symm, no_divides_two_pow_l_plus_one, K_mul_no_le_two_pow, fun i => Y (b i ∘ Sum.inl), fun i => b i ∘ Sum.inr,
      fun u z m => (K_Co_no_mul_le_D_one u z m).trans ?_⟩
    simp only [← map_smul, ← map_sum]
    rw [← (c z m).1]
    exact .trans (by simp [funext_iff]) (and_congr_left' ((c z m).2 _))
  · rw [e, ta W w, ← k, matrix_full_rank (fderiv ℂ φ (ch x)).toLinearMap W, right_eq_add, Submodule.finrank_eq_zero]
    exact le_bot_iff.1 fun v i => t.fderiv_injective t.mem (w i.1) i.2
  · obtain ⟨W', w', -, e'⟩ := s l' n'
    rw [(inf_fiber_intersection a n n').2, e, e', ta W w, ta W' w', ← Set.sep_and]
    refine (ta (W ⊓ W') (inf_le_left.trans w)).trans (le_antisymm (Submodule.map_inf_le _) ?_)
    rintro _ ⟨⟨v, i, rfl⟩, v', i', j⟩
    obtain rfl := sub_eq_zero.1 (t.fderiv_injective t.mem (sub_mem (w' i') (w i)) ((map_sub _ _ _).trans (sub_eq_zero.2 j)))
    exact ⟨_, ⟨i, i'⟩, rfl⟩
  · rw [e] at u ⊢
    exact (ta W w).ge (t.lt_def_2 fun P i => u P fun z m => i z m.1 m.2)

theorem property_holds_analytic_coordinate_subalgebra_3 (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) : analytic_continuation_property_automorphic_transfer_framework_2 := fun g r B κ _ Ω β 𝒳 o k analytic s c h => analytic_countable_covering o k.2 c fun Z m => by
  obtain ⟨l, x, n, rfl⟩ := h Z m
  obtain ⟨m, ch, V₀, V, φ, Y, t, -, u⟩ := existence_of_characterization_data a y d (membership_X_r_iff n.1.1 n.2.1)
  obtain ⟨W, -, -, e⟩ := u l n
  exact e ▸ t.jet_implies analytic s
end automorphic_transfer_framework.analytic_coordinate_subalgebra
