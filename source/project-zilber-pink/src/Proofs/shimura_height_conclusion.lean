import Proofs.shimura_period_map
import Proofs.adjoint_bilinear_form
import Proofs.witness_complexity_transfer
import Proofs.complexify_linear_map
import Proofs.zero_set_separation
import Proofs.conditional_proposition

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic
open Matrix Complex almost_complex_lattice_automorphic Set
open matrix_quadratic_form_bounds (matrix_over triplet_structure multiplicative_submultiplicative)
open theta_series_lie_algebra (extended_siegel_domain)

theorem identity_in (g r : ℕ) : I • (1 : triplet_structure (g + r)) ∈ extended_siegel_domain g r := by
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : triplet_structure (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r) = I • (1 : triplet_structure g) from
    Matrix.ext fun i j => by simp [one_apply, (Fin.castAdd_injective g r).eq_iff]]
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : triplet_structure g)).map im = 1 from Matrix.ext fun i j => by by_cases h : i = j <;> simp [one_apply, h]]
  exact PosDef.one

theorem existence_of_valid_Q_relation_factorization_and_transfer_2 (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {n g r : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {D : theta_structure_torus_fourier_theta_series n} {ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ} (p : rho_structure 𝔲 D ρ)
    {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : ∃ μ, shift_le_x ρ T μ := by
  obtain ⟨𝔭, q, s⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (rank_in_subset ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (p.height_range_card A).1 ((q A).1 m)
    exact ⟨_, complexification_eigenspace_projection.complexify_coeq_eq_coeq_map ρ x⟩) (s T h).1.2.2
  exact ⟨(2 * I)⁻¹ • x, h, by rw [map_smul, smul_inv_smul₀ (by simp), e]⟩

theorem equiv_reflexive_analytic_matrix_symplectic {n : ℕ} (D : theta_structure_torus_fourier_theta_series n) (Γ : Subgroup (gl_int n)) (μ : vec_2 n ℂ) : Eqv D Γ μ μ :=
  ⟨1, one_mem _, 0, zero_mem _, by
    rw [L.ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one, show (1 : gl_int n).1.map (Int.cast : ℤ → ℂ) = 1 from L.gl_int_to_matrix_R_one, one_mulVec]⟩

theorem exists_with_subfield_closure (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (exists_decomposition : existence_of_period_map) (quarter_min : theta_functoriality) (pt : hodge_locus_property) (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension : degree_bound_or_galois) (fr : analytic_torsor_property) (c1 : zero_sum_existence) (c2 : main_rank_bound) (lt_def_2 : definable_set_for_groups) (embed_to_r_vector : separation_and_eigenvalue_conditions) :
    germ_bijection_existence := fun g => by
  obtain ⟨M₀, M0, go⟩ := a.b.base_data_prop g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 => ?_⟩
  obtain ⟨c, 𝒯, go⟩ := go M m0 m1
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c 𝒯 go
  obtain ⟨n, D, ρ, p⟩ := exists_decomposition g r 𝔲 𝒟.symm
  choose! ε hε using fun T => existence_of_valid_Q_relation_factorization_and_transfer_2 a p (T := T)
  have u1 : ∀ {T μ}, shift_le_x ρ T μ → ε T = μ := fun h => (quarter_min n g r 𝔲 D ρ p ℂ).1
    (smul_right_injective _ (show 2 * I ≠ 0 by simp) ((hε _ h.1).2.symm.trans h.2))
  have double_submodule_via_product : ∀ {T T' μ}, shift_le_x ρ T μ → shift_le_x ρ T' μ → T = T' := fun h h' =>
    theta_series_lie_algebra.analytic_coordinate_subalgebra.inj_on (a.l.complex_conjugation_axioms_2 g r _ h.1).1 (a.l.complex_conjugation_axioms_2 g r _ h'.1).1 (h.2.trans h'.2.symm)
  have h₀ := hε _ (identity_in g r)
  generalize ε (I • 1) = μ₀ at h₀
  obtain ⟨p0, p1⟩ := pt n g r 𝔲 D ρ _ _ p h₀
  obtain ⟨Γ, ar, im⟩ := arithmetic_condition_from_level_orbit_closure_and_subspace_codimension n g r 𝔲 D ρ _ _ p h₀ (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (fun β h => ((graded_alg_hom_iterated.mem β).1 h).1)
    (graded_alg_hom_iterated.fin.imp fun G h β b => (h β b).2)
  replace c1 := c1 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace c2 := c2 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im 𝒟
  obtain ⟨e1, e2⟩ := lt_def_2 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace embed_to_r_vector := (embed_to_r_vector n D μ₀ p0 Γ ar).1
  have product_height : ∀ T ∈ extended_siegel_domain g r, ε T ∈ affine_set D μ₀ := fun T h => (p1 _).2 ⟨T, hε T h⟩
  have nat_log_eval : InjOn ε (extended_siegel_domain g r) := fun T h T' h' e => double_submodule_via_product (hε T h) (e ▸ hε T' h')
  have pair_relation_preserves_integrality : ∀ S ⊆ extended_siegel_domain g r, ε '' S = {μ | ∃ T ∈ S, shift_le_x ρ T μ} := fun S s => Set.ext fun μ =>
    ⟨fun ⟨T, t, e⟩ => ⟨T, t, e ▸ hε T (s t)⟩, fun ⟨T, t, e⟩ => ⟨T, t, u1 e⟩⟩
  have om : ∀ 𝔥 T, matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set 𝔥 T) ⊆ extended_siegel_domain g r := by
    rintro 𝔥 T _ ⟨γ, b, T', t, rfl⟩
    exact theta_series_lie_algebra.group_action_preserves_subset a.G a.l ((graded_alg_hom_iterated.mem γ).1 b).1 t.1
  refine ⟨n, D, μ₀, Γ, ε, p0, ar, ⟨product_height, nat_log_eval, fun μ m => ((p1 μ).1 m).imp fun T t => ⟨t.1, u1 t⟩⟩, (fr n g r 𝔲 D ρ _ _ p h₀).1,
    fun T h T' h' => (e1 T _ _ (hε T h)).trans ⟨fun ⟨T'', t, e⟩ => double_submodule_via_product e (hε T' h') ▸ t, fun t => ⟨T', t, hε T' h'⟩⟩,
    fun W w => ⟨?_, fun h => ?_⟩, ?_, fun S' s => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    refine (embed_to_r_vector _).2 ⟨⟨{F ∈ tempered_analytic_functions D μ₀ | ∃ f ∈ 𝒮, ∀ T μ, shift_le_x ρ T μ → F μ = f T}, fun F h => h.1, Set.ext fun μ => ⟨?_, fun h => ?_⟩⟩,
      Subset.antisymm ?_ fun μ h => ⟨μ, h, equiv_reflexive_analytic_matrix_symplectic D Γ μ⟩⟩
    · rintro ⟨T, t, rfl⟩
      exact ⟨product_height T t.1, fun F ⟨_, f, b, e⟩ => (e T _ (hε T t.1)).trans (t.2 f b)⟩
    · obtain ⟨T, t⟩ := (p1 μ).1 h.1
      refine ⟨T, ⟨t.1, fun f b => ?_⟩, u1 t⟩
      obtain ⟨F, k, e⟩ := c2 f (s b)
      exact (e T μ t).symm.trans (h.2 F ⟨k, f, b, e⟩)
    · rintro μ ⟨_, ⟨T, t, rfl⟩, e⟩
      obtain ⟨T', o, t'⟩ := (e1 T _ μ (hε T t.1)).1 e
      exact ⟨T', ⟨t'.1, fun f b => (theta_series_lie_algebra.siegel_parabolic_covering.relation_at_zero (s b) ((𝒟.sep T t.1 T' t'.1).2 o)).2 (t.2 f b)⟩, u1 t'⟩
  · have q := (((a.b.transc_rank_props g r M c 𝒯 go 𝔲 𝒟).2.1 ⊤).2.1 W).2
    rw [Subfield.coe_top] at q
    refine q ⟨⟨{f ∈ matrix_quadratic_form_bounds.F.theta_specialization (theta_series_lie_algebra.co M) | ∀ T ∈ W, f T = 0}, fun f b => b.1, Set.ext fun T =>
      ⟨fun t => ⟨w t, fun f b => b.2 T t⟩, fun t => ?_⟩⟩, fun T t T' t' => ?_⟩
    · obtain ⟨𝒮, s, e⟩ := h
      refine (nat_log_eval.mem_image_iff w t.1).1 (e.ge ⟨product_height T t.1, fun F b => ?_⟩)
      obtain ⟨𝒰, k, z⟩ := c1 F (s b)
      obtain ⟨μ, i, j⟩ := z.ge ⟨t.1, fun f o => t.2 f ⟨k o, fun Z y =>
        (z.le ⟨_, hε Z (w y), (e.le ⟨Z, y, rfl⟩).2 F b⟩).2 f o⟩⟩
      exact u1 i ▸ j
    · exact (nat_log_eval.mem_image_iff w t'.1).1 (((embed_to_r_vector _).1 h).2.le ⟨_, ⟨T, t, rfl⟩, (e1 T _ _ (hε T (w t))).2
        ⟨T', ⟨1, one_mem _, T', t', (theta_series_lie_algebra.gl_rep_one _).symm⟩, hε T' t'.1⟩⟩)
  · rintro _ ⟨𝔥, T, b, k, rfl⟩
    exact ⟨om 𝔥 T, (e2 _).2 ⟨𝔥, T, b, k, pair_relation_preserves_integrality _ (om 𝔥 T)⟩⟩
  · obtain ⟨𝔥, T, b, k, rfl⟩ := (e2 S').1 s
    exact ⟨_, ⟨𝔥, T, b, k, rfl⟩, pair_relation_preserves_integrality _ (om 𝔥 T)⟩

theorem subgroup_property_from (d : germ_bijection_existence) (H : main_subgroup_property) : theta_series_lie_algebra.morphism_pair_property theta_series_lie_algebra.holds_free_lattice_evaluation := fun g => by
  obtain ⟨M₀, M0, d⟩ := d g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 V v _ => ?_⟩
  obtain ⟨n, D, μ₀, Γ, ε, p, ar, b, -, -, c, s1, s2⟩ := d M m0 m1 r 𝔲 𝒟
  have k : ∀ W ⊆ extended_siegel_domain g r, W = extended_siegel_domain g r ∩ ε ⁻¹' (ε '' W) := fun W w =>
    ((inter_comm _ _).trans (b.injOn.preimage_image_inter w)).symm
  refine (C.opaque_triple_implication (𝓕 := 𝒟.theta_specialization) (S := 𝒟.is_toric_image_set) (R := fun p q => q ∈ extended_siegel_domain g r ∧ Eqv D Γ (ε p) (ε q)) b.image_eq
    (fun W w => (c _ inter_subset_left).2 ?_) (fun W w => ?_) (fun W => ⟨fun w => ⟨_, (s1 W w).2, k W (s1 W w).1⟩, ?_⟩)
    (fun _ _ _ => Iff.rfl) (H n D μ₀ Γ p ar)).2.1 V v
  · rwa [image_inter_preimage, b.image_eq, inter_eq_right.2 (w.elim fun T t => t.2.le.trans (sep_subset _ _))]
  · have u : W ⊆ extended_siegel_domain g r := w.elim fun T t => t.2.le.trans (sep_subset _ _)
    exact ⟨_, (c W u).1 w, k W u⟩
  · rintro ⟨W', w, rfl⟩
    obtain ⟨S, u, rfl⟩ := s2 W' w
    exact k S (s1 S u).1 ▸ u

theorem conclusion_analytic_matrix_symplectic (main_result_siegel_parabolic_covering_2 : theta_series_lie_algebra.implication_to_theta_series_lie_algebra_2) (opaque_main_result_conditional : theta_series_lie_algebra.siegel_parabolic_covering.conditional_proposition) (d : germ_bijection_existence) : main_property_implies_congruent_subgroup_and_dimension_bound := fun H => ⟨main_result_siegel_parabolic_covering_2 (subgroup_property_from d H), opaque_main_result_conditional (subgroup_property_from d H)⟩
end automorphic_transfer_framework.analytic_matrix_symplectic
