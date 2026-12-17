module
public import Proofs.height_bound_conditions
public import Proofs.weierstrass_root_det
public import Proofs.q_expansion_conjecture_2
public import Proofs.torsion_points_algebraic
public import Proofs.p_torsion_lift
public import Proofs.galois_torsion_determinant
public import Proofs.sl2_modular_form_eval
public import Proofs.cyclotomic_height_bound_2
public import Proofs.sl2_specialization

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem opaque_main_result_3 (hU : existence_of_period_pair_valuation_height_bounds_5_2) (g_norm_bound : weierstrass_parametrization_surjective) (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3)
    (hF : weierstrass_p_surjectivity_and_fiber_structure) (rank_bound_inequality : weierstrass_primitive_root_determinant) (scaled_lambda_bound_2 : integrality_condition_valuation_height_bounds_5)
    (h_intro_var_19 : symmetric_function_factorization_valuation_height_bounds_5) (h_intro_78 : theta_modular_covariance) (computable_expression : theta_q_expansion_existence) (h_last_5 : eta_ratio_q_expansion_pair)
    (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (length_le_diam : j_equals_analytic_j_valuation_height_bounds_5) (aux_combined : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3) : threshold_weight_reduction_data := by
  intro K _ _ W₁ W₂ σ₀ p _ hΔ₁ delta_ne_zero hp
  obtain ⟨W, rfl, rfl⟩ : ∃ W : Fin 2 → WeierstrassCurve K, W 0 = W₁ ∧ W 1 = W₂ :=
    ⟨![W₁, W₂], rfl, rfl⟩
  have hW : ∀ i, (W i).Δ ≠ 0 := Fin.forall_fin_two.2 ⟨hΔ₁, delta_ne_zero⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨L, _, _, _, _, _, ι, rfl, ⟨ζ, hζ⟩, hypothesis_name⟩ :=
    torsion_points_are_algebraic hU g_norm_bound h_equivariant_perm K W hW σ₀ p hp3
  have hV : ∀ i, ((W i).map (ι.comp (algebraMap K L))).Δ ≠ 0 := fun i => by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 (hW i)
  choose matrix_def eval_map_algebraMap_commutes_congruence_valuation_properties hc using fun (V : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) =>
    p_torsion_injection_weierstrass hU g_norm_bound V hV p
  choose e he using fun i : Fin 2 => p_torsion_lift_to_base_change (W i) ι p (eval_map_algebraMap_commutes_congruence_valuation_properties _ (hV i))
    (hc _ (hV i)).2.2.1 (hc _ (hV i)).2.2.2.1 (hypothesis_name i)
  let τ : Fin 2 → ℍ := fun i => ⟨(matrix_def _ (hV i)).ω₁ / (matrix_def _ (hV i)).ω₂, (hc _ (hV i)).2.1⟩
  have h_rank_bound_3 : IsPrimitiveRoot ζ p := by
    have h1 : IsPrimitiveRoot (std_add_char_zmod p) p := by
      have h := ZMod.stdAddChar_coe (N := p) 1
      simp only [Int.cast_one, mul_one] at h
      rw [std_add_char_zmod, h]
      exact Complex.isPrimitiveRoot_exp p (NeZero.ne p)
    rw [← hζ] at h1
    exact h1.of_map_of_injective ι.injective
  have hcyc : ∀ x ∈ cyclotomic_subring p, x ∈ ι.fieldRange := by
    intro x hx
    have hle : cyclotomic_subring p ≤ ι.fieldRange.toSubring :=
      Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨ζ, hζ⟩)
    exact hle hx
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, ζ, W,
    e, τ, rfl, rfl, h_rank_bound_3, rfl, ?_, fun i => ⟨(he i).2.1, (he i).2.2⟩, ?_, ?_, ?_⟩
  · intro height_zero_one_bound
    have key : ∀ (V V' : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) (hV' : V'.Δ ≠ 0), V = V' →
        matrix_def V hV = matrix_def V' hV' ∧ ∀ v, (eval_map_algebraMap_commutes_congruence_valuation_properties V hV v).xRep 0 = (eval_map_algebraMap_commutes_congruence_valuation_properties V' hV' v).xRep 0 := by
      rintro V _ hV hV' rfl
      exact ⟨rfl, fun _ => rfl⟩
    have hk := key _ _ (hV 0) (hV 1) (by rw [height_zero_one_bound])
    refine ⟨UpperHalfPlane.ext ?_, fun v => ι.injective ?_⟩
    · change (matrix_def _ (hV 0)).ω₁ / (matrix_def _ (hV 0)).ω₂ = (matrix_def _ (hV 1)).ω₁ / (matrix_def _ (hV 1)).ω₂
      rw [hk.1]
    · rw [(he 0).1, (he 1).1]
      exact hk.2 v
  · intro i
    refine ⟨matrix_def _ (hV i), (hc _ (hV i)).1, rfl, fun v fatou_component => ?_⟩
    rw [(he i).1 v, (hc _ (hV i)).2.2.2.2 v fatou_component, WeierstrassCurve.map_b₂]
    rfl
  · intro σ i M hM
    exact galois_action_on_p_torsion_determinant rank_bound_inequality h_equivariant_perm (W i) (hW i) p hp3 (e i) ⟨(he i).2.1, (he i).2.2⟩ ζ
      h_rank_bound_3 σ M hM
  · intro t N A r b β n m R hL ψ hψ
    have hj : ∀ i, modular_j_invariant_ratio (τ i) = ι (algebraMap K L (j_invariant_variant (W i))) := by
      intro i
      obtain ⟨h2, h3⟩ := (hc _ (hV i)).1
      have hd : (W i).Δ = ((W i).c₄ ^ 3 - (W i).c₆ ^ 2) / 1728 := by
        rw [eq_div_iff (by norm_num), mul_comm]
        exact (W i).c_relation
      rw [j_invariant_formula_valuation_height_bounds_5_2 length_le_diam (matrix_def _ (hV i)) (τ i) rfl, h2, h3, WeierstrassCurve.map_c₄,
        WeierstrassCurve.map_c₆, j_invariant_variant, hd]
      simp only [RingHom.comp_apply, map_div₀, map_sub, map_pow, map_ofNat]
      ring
    have hw : ∀ i k (v : Fin 2 → ZMod p), v ≠ 0 → scaled_weierstrass_triple k p v (τ i) ∈ ι.fieldRange := by
      intro i k v fatou_component
      obtain ⟨h0, h1, h2⟩ := modular_function_formulas p (matrix_def _ (hV i)) (τ i) rfl v
      obtain ⟨hg2, hg3⟩ := (hc _ (hV i)).1
      obtain ⟨a, ha⟩ : ∃ a : L, 12 * (matrix_def _ (hV i)).g₂ = ι a :=
        ⟨algebraMap K L (W i).c₄, by rw [hg2, WeierstrassCurve.map_c₄, RingHom.comp_apply]; ring⟩
      obtain ⟨c, hc'⟩ : ∃ c : L, 216 * (matrix_def _ (hV i)).g₃ = ι c :=
        ⟨algebraMap K L (W i).c₆, by rw [hg3, WeierstrassCurve.map_c₆, RingHom.comp_apply]; ring⟩
      obtain ⟨x, hx⟩ : ∃ x : L,
          (matrix_def _ (hV i)).weierstrassP (scaled_lattice_point p (matrix_def _ (hV i)) v) = ι x := by
        refine ⟨(e i v).xRep 0 + algebraMap K L (W i).b₂ / 12, ?_⟩
        rw [map_add, map_div₀, map_ofNat, (he i).1 v, (hc _ (hV i)).2.2.2.2 v fatou_component,
          WeierstrassCurve.map_b₂, RingHom.comp_apply]
        ring
      fin_cases k
      · change scaled_weierstrass_triple 0 p v (τ i) ∈ _
        rw [h0, ha, hc', hx]
        exact ⟨a * c * x / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change scaled_weierstrass_triple 1 p v (τ i) ∈ _
        rw [h1, ha, hc', hx]
        exact ⟨a ^ 2 * x ^ 2 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change scaled_weierstrass_triple 2 p v (τ i) ∈ _
        rw [h2, ha, hc', hx]
        exact ⟨c * x ^ 3 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
    have hb : ∀ i (k : Fin r), b k (τ i) ∈ ι.fieldRange := fun i k =>
      kohnen_structure.basis_element_in_field_range h_intro_var_19 scaled_lambda_bound_2 h_intro_78 computable_expression h_last_5 left_kernel_of_one_minus_eps length_le_diam hF ι hp hcyc (τ i)
        ⟨_, (hj i).symm⟩ (hw i) hL k
    have hR : R ψ (τ 0) (τ 1) ∈ ι.fieldRange := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
      rw [eq_div_of_mul_eq hn ((mul_comm _ _).trans (hL.tensor ψ (τ 0) (τ 1) hψ))]
      refine Subfield.div_mem _ (Subfield.sum_mem _ fun k _ => Subfield.sum_mem _ fun k' _ =>
        Subfield.mul_mem _ (Subfield.mul_mem _ (hcyc _ (m ψ k k').2) (hb 0 k)) (hb 1 k')) ?_
      exact ⟨n, map_natCast ι n⟩
    obtain ⟨ρ, hρ⟩ := hR
    let θ : cyclotomic_subring p →+* L := (ι.rangeRestrictFieldEquiv.symm : ι.fieldRange →+* L).comp
      ((cyclotomic_subring p).subtype.codRestrict ι.fieldRange fun x => hcyc x x.2)
    have hθ : ∀ x, ι (θ x) = x := fun x => ι.rangeRestrictFieldEquiv_apply_symm_apply _
    refine ⟨ρ, hρ, fun w => ?_, fun σ => ?_⟩
    · exact kohnen_structure.height_one_spectrum_bound_valuation_height_bounds_5_3 aux_combined ι θ hθ hL (τ 0) (τ 1) _ _ (hj 0).symm (hj 1).symm
        ψ hψ ρ hρ w
    · exact kohnen_structure.matrix_det_specialization_existence h_intro_var_19 scaled_lambda_bound_2 left_kernel_of_one_minus_eps ι hcyc hL (τ 0) (τ 1) (fun k => ⟨hb 0 k, hb 1 k⟩)
        _ _ (hj 0).symm (hj 1).symm ψ hψ ρ hρ σ

end valuation_height_bounds_4
