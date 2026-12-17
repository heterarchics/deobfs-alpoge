import Proofs.automorphic_transfer_hypotheses_2
import Proofs.cofinite_growth_conclusion

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers
section
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Set Module
open automorphic_forms.complex_factorization (separation_iff_pointwise group_action_separation_structure)
open matrix_quadratic_form_bounds.F (theta_image_set)
theorem mem_span_iff_linear_functionals_equivariant_group_action_invariance {ι R : Type} [Fintype ι] [Field R] [CharZero R] {U : Submodule ℚ (ι → ℚ)} {y : ι → R} :
    y ∈ theta_series_lie_algebra.span_rational_set R (U : Set (ι → ℚ)) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  unfold theta_series_lie_algebra.span_rational_set
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ a x : vec_2 n ℂ} {Γ : Subgroup (gl_int n)} {γ : gl_int n} {G : Submodule ℚ (Fin n ⊕ Fin n → ℚ)}
theorem countable_submodule_fin_direct_sum : Countable (Submodule ℚ (Fin n ⊕ Fin n → ℚ)) := Function.Surjective.countable
  (f := fun s : Finset (Fin n ⊕ Fin n → ℚ) => Submodule.span ℚ (s : Set (Fin n ⊕ Fin n → ℚ))) fun U => IsNoetherian.noetherian U
theorem exists_minimal_group_containing_point (u : x ∈ affine_set D μ₀) :
    ∃ G, structure_main_conditions D G ∧ x ∈ box_sum_over_finite_set D μ₀ a G ∧ ∀ G', structure_main_conditions D G' → x ∈ box_sum_over_finite_set D μ₀ a G' → box_sum_over_finite_set D μ₀ a G ⊆ box_sum_over_finite_set D μ₀ a G' :=
  ⟨sInf {G | structure_main_conditions D G ∧ x ∈ box_sum_over_finite_set D μ₀ a G}, ⟨fun y v z w => Submodule.mem_sInf.2 fun _ h => h.1.1 y (sInf_le h v) z (sInf_le h w),
    fun s m => ⟨Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).1, Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).2⟩⟩,
    ⟨u, mem_span_iff_linear_functionals_equivariant_group_action_invariance.2 fun φ => Submodule.mem_sInf.2 fun _ h => mem_span_iff_linear_functionals_equivariant_group_action_invariance.1 h.2.2 φ⟩,
    fun G' t m _ h => ⟨h.1, mem_span_iff_linear_functionals_equivariant_group_action_invariance.2 fun φ => Submodule.mem_sInf.1 (mem_span_iff_linear_functionals_equivariant_group_action_invariance.1 h.2 φ) G' ⟨t, m⟩⟩⟩
theorem exists_image_group_under_map (h : fixed_weight_structure D μ₀ γ⁻¹) (u : structure_main_conditions D G) : ∃ G', structure_main_conditions D G' ∧ ac γ '' box_sum_over_finite_set D μ₀ a G = box_sum_over_finite_set D μ₀ a G' := by
  let L := (fromBlocks (1 : sq_matrix n ℚ) 0 0 (gl_int_to_matrix_R ℚ γ⁻¹)).mulVecLin
  have e : ∀ y, L y = Sum.elim (y ∘ .inl) (gl_int_to_matrix_R ℚ γ⁻¹ *ᵥ y ∘ .inr) := fun y => by simp [L, fromBlocks_mulVec]
  have k : ∀ μ, μ ∈ box_sum_over_finite_set D μ₀ a (G.comap L) ↔ ac γ⁻¹ μ ∈ box_sum_over_finite_set D μ₀ a G := fun μ =>
    and_congr ⟨h.lift_zero_mem, fun v => ac_inv γ⁻¹ μ ▸ h.mem' v⟩ (mem_span_iff_linear_functionals_equivariant_group_action_invariance.trans (.trans (forall_congr' fun φ => iff_of_eq (congrArg (· ∈ G)
      ((e _).trans (funext fun o => by
        cases o <;> simp [ac, mulVec, dotProduct, ← zsmul_eq_mul])))) mem_span_iff_linear_functionals_equivariant_group_action_invariance.symm))
  refine ⟨G.comap L, ⟨fun y v z w => ?_, fun s m => ⟨?_, ?_⟩⟩, Subset.antisymm (forall_mem_image.2 fun μ m =>
    (k _).2 ((ac_inv γ μ).symm ▸ m)) fun μ m => ⟨_, (k μ).1 m, ac_inv γ⁻¹ μ⟩⟩ <;> rw [Submodule.mem_comap, e]
  · simpa only [e, Sum.elim_comp_inl, Sum.elim_comp_inr, (h.ad_mul_vec_swap_right ℚ).commutator_x] using u.1 _ v _ w
  · exact (congrArg (Sum.elim s · ∈ G) (mulVec_zero _)).mpr (u.2 s m).1
  · exact (congrArg (Sum.elim (fun _ => 0) · ∈ G) (funext fun i => Rat.cast_injective (α := ℂ) (congrFun
      ((gl_embedding_compatibility s).symm.trans (h.span_implies (u_in (Submodule.subset_span ⟨s, m, rfl⟩)))) i))).mpr (u.2 s m).2
variable (aut : structural_axioms) (embed_to_r_vector : separation_and_eigenvalue_conditions) (p : μ₀ ∈ special_mu_set D)
include aut p
theorem ad_invariant_set_property (u : structure_main_conditions D G) : ad_invariant_set D (box_sum_over_finite_set D μ₀ a G) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (u_in c), by
  let j := (fromRows (0 : sq_matrix n ℂ) (1 : sq_matrix n ℂ)).mulVecLin
  have e : ∀ y, j y = Sum.elim (0 : vec_2 n ℂ) y := fun y => by simp [j, fromRows_mulVec]
  rw [show Sum.elim a ((1 + ad D.L ℂ s) *ᵥ x) = Sum.elim a x + j (ad D.L ℂ s *ᵥ x) by
    rw [e, add_mulVec, one_mulVec]; ext o; cases o <;> simp]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (j ∘ₗ toLin' (ad D.L ℂ s) ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)
    (theta_series_lie_algebra.span_rational_set ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap (j ∘ₗ (mulVecBilin ℂ ℂ).flip (bounded_of_le ℂ (y ∘ .inr)) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ)
    (theta_series_lie_algebra.span_rational_set ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  refine Submodule.subset_span ⟨_, u.1 _ (u.2 z d).2 y b, (((congrArg j (ad_mul_v_coe_real_compat z _)).trans (e _)).trans (funext fun o => ?_)).symm⟩
  cases o
  · exact ((congrArg (fun A => ((A *ᵥ _) _ : ℚ) : sq_matrix n ℚ → ℂ) ad_zero_simultaneous_diagonalization_lie).trans (by simp)).symm
  · rfl⟩
theorem iff_characterization_via_groups {S} : def_shifted_set_condition D μ₀ Γ a S ↔ ∃ G, structure_main_conditions D G ∧ (box_sum_over_finite_set D μ₀ a G).Nonempty ∧ S = theta_image_set ac Γ (box_sum_over_finite_set D μ₀ a G) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by
    rw [← closure_equals_orbit (ad_invariant_set_property aut p u)]
    exact and_congr_left fun e => e ▸ ⟨fun ⟨_, x, m, _⟩ => ⟨x, m⟩, fun ⟨x, m⟩ => ⟨x, x, m, equiv_reflexive_equivariant_group_action_invariance x⟩⟩)
include embed_to_r_vector
theorem iterate_set_finite (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (shift_two : matrix_quadratic_form_bounds.F.range_el_three_inr) (rational_units_to_U_map : matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3) {a₁ : vec_2 n ℂ}
    (sp : ∀ Λ S, galois_scheme_definitions D μ₀ Λ → def_shifted_set_condition D μ₀ Λ a₁ S → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (affine_set D μ₀) (eval_family_on_support D μ₀ Λ) S) {Γ₀ N} (a₀ : galois_scheme_definitions D μ₀ Γ₀) (a : galois_scheme_definitions D μ₀ Γ)
    (n0 : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀)) (g_at_base : automorphic_forms.complex_factorization.field_data (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀))
    (o : matrix_quadratic_form_bounds.F.finite_witness_set (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀) (def_shifted_set_condition D μ₀ Γ₀ a₁))
    (d : IsGreatest (matrix_quadratic_form_bounds.F.irreducible_chain_indices (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀) (affine_set D μ₀)) N) :
    theta_series_lie_algebra.small_leading_coefficient (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) (def_shifted_set_condition D μ₀ Γ a₁) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := diophantine_union aut embed_to_r_vector p a₀ b (l.trans inf_le_right) nm
  have c' := diophantine_union aut embed_to_r_vector p a b (l.trans inf_le_left) nm
  have no := c.bdd_above_implies n0.wf n0.bdd
  have mv : ∀ {G}, galois_scheme_definitions D μ₀ G → ∀ S, def_shifted_set_condition D μ₀ Λ a₁ S → ∀ γ ∈ (⊤ : Subgroup G), def_shifted_set_condition D μ₀ Λ a₁ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (iff_characterization_via_groups aut p).1 h
    obtain ⟨U', u', e⟩ := exists_image_group_under_map (a := a₁) (g.1 _ γ⁻¹.2) u
    refine (iff_characterization_via_groups aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [ac_mul, ac_inv, ac_mul]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← ac_mul]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', def_shifted_set_condition D μ₀ G a₁ S' ↔ ∃ S, def_shifted_set_condition D μ₀ Λ a₁ S ∧ S' = theta_image_set (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [iff_characterization_via_groups aut p, group_span_via_action]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (orbit_closure_idempotent_orbit_closure_filter l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, orbit_closure_idempotent_orbit_closure_filter l]⟩⟩
  have := countable_submodule_fin_direct_sum (n := n)
  have cancellation_mod_three := automorphic_forms.complex_factorization.orbit_is_least_element (c.gen n1 no g_at_base) ((countable_range fun U => theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Λ) (box_sum_over_finite_set D μ₀ a₁ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp Λ S b) fun x u => by
    obtain ⟨U₀, u₀, m, lt⟩ := exists_minimal_group_containing_point (a := a₁) u
    refine ⟨_, ⟨(iff_characterization_via_groups aut p).2 ⟨U₀, u₀, ⟨x, m⟩, rfl⟩, orbit_contains_set_equivariant_group_action_invariance m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (iff_characterization_via_groups aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := exists_image_group_under_map (a := a₁) (b.1 _ (inv_mem v)) a
    obtain ⟨z, w, rfl⟩ := e'.ge (lt U' a' (e'.le ⟨y, t, e.symm⟩) t')
    exact ⟨δ * γ, mul_mem v' v, z, w, (ac_mul _ _ z).symm⟩
  obtain ⟨q_bracket_bound, -, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := rational_units_to_U_map _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (def_shifted_set_condition D μ₀ Γ a₁) no c'.act c'.box_projection_property c'.cl (mv a)
    (up (l.trans inf_le_left)) cancellation_mod_three
  have op := field_extension_rational_function_closure (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) cancellation_mod_three o)
  have hl := fun W h => (((embed_to_r_vector _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) Y → x ∈ Y → theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [automorphic_forms.complex_factorization.dim_invariant_under_gamma_closure c.cl n1 no c.act c.box_projection_property (automorphic_forms.complex_factorization.orbit_closure_subset_of_invariant c.act subset_rfl), ← ev_negation_identity] at d
  refine ⟨⟨fun x u => ⟨separation_iff_pointwise.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, box_eqv (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, equiv_reflexive_equivariant_group_action_invariance x⟩).imp (k y) (k z)⟩, hl, four_arg_typed_product.1, d, four_arg_typed_product.2⟩, op, shift_two _ _ _ _ q_bracket_bound four_arg_typed_product op⟩
  obtain ⟨F, f1, f2, l_fixes_vector_c⟩ := (embed_to_r_vector _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ l_fixes_vector_c x rfl⟩ m).2 F rfl⟩

end
open Matrix almost_complex_lattice_automorphic Set theta_series_lie_algebra.siegel_parabolic_covering
open augmented_filter_structure hiding up
open matrix_quadratic_form_bounds.F (theta_specialization)
theorem local_ring_lift_condition (A : main_hypotheses_bundle_automorphic_transfer_framework_3) (lv : F.theta_abelian_variety_heights) (pd : transfer_structure_congruence.matrix_entries_are_polynomials_of_degree_le) : main_theorem_hypothesis_chain_prop := by
  rintro trace_nonneg_from_posdef l1 w_is_grade_zero emb h_dim_eval aut embed_to_r_vector grp measurable_set_inclusion_from_theta_theta_operator_algebra_3 weight_ker_subgroup ta height_of_evaluation span_powers_eq_adjoin drop_prefix_x mod alg ⟨S, zp⟩ n D μ₀ Γ p a a₁ ha
  obtain ⟨n1, shift_two, rational_units_to_U_map, proj_second_component, tr, mu⟩ : matrix_quadratic_form_bounds.F.height_bound_implications ∧ matrix_quadratic_form_bounds.F.range_el_three_inr ∧ matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3 ∧ matrix_quadratic_form_bounds.F.domain_regular_axiom ∧ theta_series_lie_algebra.transfer_principle_theta_series_lie_algebra ∧ theta_series_lie_algebra.symmetric_sub_algebra_nonempty :=
    ⟨A.G.f.height_bound_implies_2, A.G.f.integral_closure_trace, A.G.f.group_action_dim_transfer, A.G.f.dimension_equals_height, A.k.transfer_theta, A.b.sym_sub_nonempty⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := tag_of (tag_of (tag_of (w_is_grade_zero g) (grp n D μ₀ p g r B 𝔲 e)) (tag_of (measurable_set_inclusion_from_theta_theta_operator_algebra_3 g) (weight_ker_subgroup g)))
    (tag_of (tag_of (mod g) (tag_of (alg g) (zp g))) (mu g))
  have ad_J_is_idempotent_cubed := dvd_mul_right 3 M
  obtain ⟨⟨⟨w_is_grade_zero, Γ₀, gp⟩, measurable_set_inclusion_from_theta_theta_operator_algebra_3, weight_ker_subgroup⟩, ⟨mod, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.witt_trunc_lift.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) ad_J_is_idempotent_cubed).1
  have gen := (w_is_grade_zero r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs).2
  replace measurable_set_inclusion_from_theta_theta_operator_algebra_3 := measurable_set_inclusion_from_theta_theta_operator_algebra_3 r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace weight_ker_subgroup := weight_ker_subgroup r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨⟨𝒯, product_height⟩, par⟩ := mod r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 ad_J_is_idempotent_cubed B
  beta_reduce at measurable_set_inclusion_from_theta_theta_operator_algebra_3 weight_ker_subgroup alg zp
  generalize slice_by_index 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen measurable_set_inclusion_from_theta_theta_operator_algebra_3 weight_ker_subgroup product_height par alg zp
  clear w_is_grade_zero mod mu bs h
  obtain ⟨l1, choice_q_H_pi_bound⟩ := l1 g r B
  replace l1 := l1 𝔲 e.witt_trunc_lift.1
  obtain ⟨d1, d2, d3, -⟩ := h_dim_eval n D μ₀ p g r B 𝔲 e
  have no := (proj_second_component _ _ _ _ _ product_height).1
  have m : ∀ μ ∈ affine_set D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have perm_cond_apply : ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have variable_in_iterated_poly_has_degree_one : ∀ 𝓕, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) 𝓕 (affine_set D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((embed_to_r_vector _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (theta_specialization fun μ => θ (e.σ μ)) W → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀) W := fun W c =>
    ((embed_to_r_vector _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨measurable_set_inclusion_from_theta_theta_operator_algebra_3 W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (variable_in_iterated_poly_has_degree_one _)).le ⟨x, v_subset_x c u, q⟩
      (F_equivalence_transfer c (v_subset_x c u) v ((perm_cond_apply _ (v_subset_x c u) _ v).2 q)).2 u) fun x u => ⟨x, u, equiv_reflexive_equivariant_group_action_invariance x⟩⟩
  have ul : ∀ {W Z}, W ⊆ affine_set D μ₀ → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (F_equivalence_transfer c (m x (s u)) t q).2 (h x u)
  have units_map_matrix : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  obtain ⟨E₂, e₂, pr⟩ := pd B.E B.E
  obtain ⟨group_span_via_action, zp⟩ := zp _ (m a₁ ha)
  have uo : ∀ W ⊆ affine_set D μ₀, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization θ) (jet_universe_contains_special_set (3 * M) (e.σ '' W)) → up (B.X r) θ e.σ W = jet_universe_contains_special_set (3 * M) (e.σ '' W) := fun W s c =>
    Subset.antisymm (ul s c fun x t => element_in_closure ⟨x, t, rfl⟩) fun T t => by
      obtain ⟨γ, b, δ, b', _, ⟨x, y, rfl⟩, q⟩ := id t
      exact ⟨v_subset_x c t, x, y, (par _ (m x (s y)) _ (v_subset_x c t)).2 ⟨γ, b, δ, b', _, ((choice_q_H_pi_bound _ _).2 (l1 _ (m x (s y))).2.1).1, q⟩⟩
  have sU : ∀ U, structure_main_conditions D U → (box_sum_over_finite_set D μ₀ a₁ U).Nonempty → is_special_set_automorphic_transfer_framework (3 * M) 𝔲 (e.σ a₁) (up (B.X r) θ e.σ (box_sum_over_finite_set D μ₀ a₁ U)) := fun U u v => by
    obtain ⟨𝔥, G, matrix_right_inverse, matrix_left_inverse⟩ := (height_of_evaluation n D μ₀ p g r B 𝔲 e a₁ ha E₂ e₂ pr).1 U u v
    have : is_special_set_automorphic_transfer_framework (3 * M) 𝔲 (e.σ a₁) (jet_universe_contains_special_set (3 * M) (e.σ '' box_sum_over_finite_set D μ₀ a₁ U)) :=
      ⟨E₂, e₂, 𝔥, G, pr, (v.image _).mono fun _ => element_in_closure, matrix_right_inverse, by rw [matrix_left_inverse]⟩
    rwa [uo _ (fun _ x => x.1) (group_span_via_action.1 _ this).1]
  have bounded_of_succ : ∀ Z, is_special_set_automorphic_transfer_framework (3 * M) 𝔲 (e.σ a₁) Z → ∀ x ∈ affine_set D μ₀, e.σ x ∈ Z → ∃ U, structure_main_conditions D U ∧ x ∈ box_sum_over_finite_set D μ₀ a₁ U ∧ ∀ y ∈ box_sum_over_finite_set D μ₀ a₁ U, e.σ y ∈ Z := by
    intro Z s x u v
    have c := v_subset_x (group_span_via_action.1 _ s).1
    obtain ⟨E', e', 𝔥, G, h_annihilator_2, -, k, rfl⟩ := s
    obtain ⟨γ, b, δ, b', z, t, q⟩ := v
    have i := theta_series_lie_algebra.bounded_element_satisfies_condition A.l b
    have i' := theta_series_lie_algebra.units_inv A.l i
    obtain ⟨witness_lie, G', k', w⟩ := ta g r B 𝔲 E' e' 𝔥 G γ δ (set_antitone_in_M lv _ ad_J_is_idempotent_cubed b') h_annihilator_2 i k
    have x' : paired_relation_structure B B e' witness_lie G' (e.σ a₁) (e.σ x) := q ▸ (w _ z (c (element_in_closure t))).1 t
    obtain ⟨U, u', f⟩ := (height_of_evaluation n D μ₀ p g r B 𝔲 e a₁ ha E' e' h_annihilator_2).2 witness_lie G' k' x u x'
    refine ⟨U, u', f.ge ⟨u, x'⟩, fun y h => ?_⟩
    obtain ⟨_, -, -, mm, -⟩ := (trace_nonneg_from_posdef g r B).1 _ i' _ (set_antitone_in_M lv _ ad_J_is_idempotent_cubed (inv_mem b'))
    have make_tuple : map_submodule_by_linear γ δ (map_submodule_by_linear γ⁻¹ δ⁻¹ (e.σ y)) = e.σ y := by simpa using inverse_cancels A i' δ⁻¹ (m y h.1)
    exact ⟨γ, b, δ, b', _, (w _ _ (mm _ (m y h.1)).1).2 (make_tuple.symm ▸ (f.le h).2), make_tuple.symm⟩
  have top_level_sigma_equals_base : h_omega_set D μ₀ ⊤ = affine_set D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => almost_complex_lattice_automorphic.L.span_rational_characterization.2 fun _ => trivial
  have diagonal_torus_element_root_group_frobenius : box_sum_over_finite_set D μ₀ a₁ ⊤ = affine_set D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => mem_span_iff_linear_functionals_equivariant_group_action_invariance.2 fun _ => trivial
  have subspace_family_trivial : structure_main_conditions D ⊤ := ⟨fun _ _ _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
  have m0 : μ₀ ∈ h_omega_set D μ₀ ⊤ := top_level_sigma_equals_base.ge (mem_connectedComponentIn p)
  have sY := diagonal_torus_element_root_group_frobenius ▸ sU ⊤ subspace_family_trivial ⟨_, diagonal_torus_element_root_group_frobenius.ge ha⟩
  have main_existence_with_rank := fun Λ Z b h => span_powers_eq_adjoin _ D μ₀ p Λ Z b ((drop_prefix_x _ D μ₀ p Λ a₁ ha).1 Z h)
  have nonunit_shift_preserves_nonunit := fun {W} c => separation_pushforward_via_up (group_span_via_action.1 _ sY).1 (weight_ker_subgroup W c)
  have mu := fun {W} c {x} => mem_up_iff m (weight_ker_subgroup W c) (p := x)
  have is_unit_det_of_is_unit : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀) W → {x ∈ affine_set D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨v_subset_x c h, (mu c (v_subset_x c h)).2 h⟩⟩
  have := countable_submodule_fin_direct_sum (n := n)
  obtain ⟨q_bracket_bound, -, ev_negation_identity, four_arg_typed_product⟩ := tr _ _ _ (eval_family_on_support D μ₀ Γ₀) (def_shifted_set_condition D μ₀ Γ₀ a₁) _ _ _ (up (B.X r) θ e.σ) no group_span_via_action
    ⟨⊤, subspace_family_trivial.1, subspace_family_trivial.2, ⟨_, ha⟩, ((congrArg _ diagonal_torus_element_root_group_frobenius).trans (hl _ (variable_in_iterated_poly_has_degree_one _))).symm⟩
    (fun W W₁ => by ext T; simp only [theta_series_lie_algebra.siegel_parabolic_covering.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [theta_series_lie_algebra.siegel_parabolic_covering.up]) ⟨fun W c => ⟨nonunit_shift_preserves_nonunit c, units_map_matrix (v_subset_x c)⟩, fun W c W₁ c₁ e => by rw [← is_unit_det_of_is_unit W c, e, is_unit_det_of_is_unit W₁ c₁],
      fun W' c => ⟨_, cl _ (teichmuller_downward m c.1), up_surjective_on_subset m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (teichmuller_downward m (no.union _ _ (nonunit_shift_preserves_nonunit c) (nonunit_shift_preserves_nonunit c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [is_unit_det_of_is_unit W c, is_unit_det_of_is_unit W₁ c₁] at this)
    (by simpa using cl _ (teichmuller_downward m no.empty)) fun Z => ⟨fun h => ⟨(main_existence_with_rank Γ₀ Z gp.1 h).1, by
      have c := v_subset_x (main_existence_with_rank Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      obtain ⟨_, t, t', -⟩ := t
      have s := sU U ⟨u, u'⟩ ⟨t, t'⟩
      rwa [Subset.antisymm (ul c (group_span_via_action.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (perm_cond_apply _ q.1.1 _ (c v)).2 q.2⟩)
        (units_map_matrix fun x v => ⟨x, v, equiv_reflexive_equivariant_group_action_invariance x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (box_sum_over_finite_set D μ₀ a₁ U)) ''
        {U | structure_main_conditions D U ∧ (box_sum_over_finite_set D μ₀ a₁ U).Nonempty ∧ box_sum_over_finite_set D μ₀ a₁ U ⊆ Z}) (group_span_via_action.1 _ s) ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (group_span_via_action.1 _ (sU U u.1 u.2.1)).1) fun T ⟨t, x, v, q⟩ => by
          obtain ⟨U, u, i, k⟩ := bounded_of_succ _ s x (v_subset_x c v) ((mu c (v_subset_x c v)).2 v)
          exact ⟨_, ⟨U, ⟨u, ⟨x, i⟩, fun y z => (mu c z.1).1 (k y z)⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t.mono l, Subset.antisymm (fun x v => (q ((mu c (v_subset_x c v)).2 v)).2.imp fun y z =>
        ⟨z.1, (perm_cond_apply _ z.1.1 _ (v_subset_x c v)).1 z.2⟩) fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine iterate_set_finite aut embed_to_r_vector p n1 shift_two rational_units_to_U_map main_existence_with_rank gp.1 a q_bracket_bound (fun V v 𝒵 integer_matrix_one total_scale u => ?_) (four_arg_typed_product fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨nonunit_shift_preserves_nonunit v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (v_subset_x v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (teichmuller_downward m y)) (cl _ (teichmuller_downward m y')) fun x t => (s ((mu v.1 (v_subset_x v.1 t)).2 t)).imp
        (And.intro (v_subset_x v.1 t)) (And.intro (v_subset_x v.1 t))).imp (fun h => ul (v_subset_x v.1) y fun x t => (h t).2)
        fun h => ul (v_subset_x v.1) y' fun x t => (h t).2⟩ (integer_matrix_one.image _) (forall_mem_image.2 fun Z z => nonunit_shift_preserves_nonunit (total_scale Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (total_scale Z z) (v_subset_x v.1 t)).1 (q ((mu v.1 (v_subset_x v.1 t)).2 t))⟩
  · obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := d3 ⊤ (fun _ _ _ _ => trivial) _ m0
    have := alg _ _ ((choice_q_H_pi_bound _ _).1 matrix_right_inverse).1 (matrix_left_inverse le_top)
    rw [unit_shift_lemma, top_level_sigma_equals_base] at this
    rw [← uo _ subset_rfl this.1.1, d1, d2] at this
    rw [ev_negation_identity, ← this.2, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ this.1).1

end automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers
