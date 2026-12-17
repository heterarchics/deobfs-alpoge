import Proofs.integral_dependence
import Proofs.rational_span_characterization

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open Matrix Complex Set Filter Topology automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level shift_le_out)
open automorphic_forms.complex_factorization (separation_iff_pointwise group_action_separation_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Λ Γ : Subgroup (gl_int D.n)} {W : Set (vec_2 D.n ℝ)}

theorem subset_of_saturation {n : ℕ} (Γ : Subgroup (gl_int n)) (W : Set (vec_2 n ℝ)) : W ⊆ jet_universe_contains_special_set Γ W := fun x u =>
  ⟨1, one_mem _, x, u, (gl_rep_one x).symm⟩
theorem hull_idempotent_subset (le : Λ ≤ Γ) (W : Set (vec_2 D.n ℝ)) : jet_universe_contains_special_set Γ (jet_universe_contains_special_set Λ W) = jet_universe_contains_special_set Γ W :=
  Subset.antisymm (fun _ ⟨γ, u, _, ⟨δ, v, x, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u (le v), x, w, by rw [action_composition_group_action_height_bounds_2, ← e, e']⟩)
    fun _ ⟨γ, u, x, w, e⟩ => ⟨γ, u, x, subset_of_saturation _ _ w, e⟩

theorem main_existence_with_rank : hypotheses_implies_subgroup_bound := fun lv le_H_plus_one_times_pi nu embed_to_r_vector cn D M κ _ θ 𝒯 m0 ad_J_is_idempotent_cubed B Λ U y f N => by
  have le : Λ ≤ D.tag_of 1 := fun _ u => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv (f.1 u))
  obtain ⟨s, c, sp⟩ := embed_to_r_vector D Λ le
  have K := (nu D).2 Λ le
  refine ⟨(c _).2 ⟨separation_iff_pointwise.2 ⟨fun _ ⟨γ, g, x, v, e⟩ => e ▸ group_action_preserves_subset lv (le g) v.1, fun q hq n => by_contra fun z => n ?_⟩,
    hull_idempotent_subset le_rfl _⟩, ⟨y, subset_of_saturation _ _ (y_in N)⟩, fun Y Z y' z' u => ?_⟩
  · have := f.2
    obtain ⟨k, w⟩ := B.full
    obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := sp q hq ((range fun a : D.tag_of M ⧸ Λ.subgroupOf (D.tag_of M) => multiplicative_action_instance a.out⁻¹.1 q) ∩
      {t | q ∉ jet_universe_contains_special_set Λ {t}}) (fun _ ⟨⟨a, e⟩, _⟩ => e ▸ group_action_preserves_subset lv a.out⁻¹.2 hq) ((finite_range _).inter_of_left _)
      fun ⟨γ, a, t, v, e⟩ => v.2 ⟨γ, a, t, rfl, e⟩
    obtain ⟨j, -, l, -⟩ := id g1
    have units_map_matrix := (product_height D).pow_mem (s g1) k
    obtain ⟨r, height_zero_real, x, hx, e⟩ := cn D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed B k j Λ U y _ units_map_matrix w f (power_preserves_weight_condition l k) N
      (Sum.elim (θ q) fun _ => (g ^ k) q) (fun R hR => by_contra fun ne => z ⟨_, mvpoly_eval_mem_bounded_diff_on
        (θ := fun x => Sum.elim (θ x) fun _ : Unit => (g ^ k) x) (Sum.rec B.jet_implies fun _ => units_map_matrix) R, ne,
        fun _ ⟨γ, a, t, v, e⟩ => hR _ ⟨_, pow_ne_zero k (K.nonvanishing_of_jacobian ⟨γ, a⟩ v.1), t, v,
          e ▸ sum_elim_factorization w f.1 (power_preserves_weight_condition l k) a v.1⟩⟩) (B.model.ne q hq) (B.model.Z_F_family q hq)
    have analytic_zeta_polynomial_dependence_result : g x ≠ 0 := fun v => pow_ne_zero k g2 ((e (.inr ())).trans (by simp [v, w.1.ne']))
    obtain ⟨γ, a, rfl⟩ := (B.sep x hx.1 q hq).1 ⟨r, height_zero_real, funext fun i => by simpa using e (.inl i)⟩
    obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.tag_of M)) ⟨γ, a⟩
    have i : ρ.1.1⁻¹ ∈ Λ := Λ.inv_mem ρ.2
    by_contra n
    refine mul_ne_zero (pow_ne_zero j (K.nonvanishing_of_jacobian ⟨_, i⟩ hx.1)) analytic_zeta_polynomial_dependence_result ((l _ i x hx.1).symm.trans (eta2_over_eta3_cubed _ ⟨⟨(⟨γ, a⟩ : D.tag_of M), ?_⟩,
      fun ⟨δ, d, _, rfl, e⟩ => n ⟨_, mul_mem d i, x, hx, e.trans (action_composition_group_action_height_bounds_2 _ _ x).symm⟩⟩))
    simp only [hρ, _root_.mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, action_composition_group_action_height_bounds_2, action_inv_right]
  · have k : ∀ Y, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Λ) Y → ¬ jet_universe_contains_special_set Λ (D.shifted_set U y) ⊆ Y → ∃ f, D.smooth_decay_condition f ∧
        (∃ x ∈ D.shifted_set U y, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y a n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, l_fixes_vector_c⟩ := (separation_iff_pointwise.1 a).2 x t.1 fun b => n (closure_eq_invariant_set.1 ((c Y).1 a).2 γ v x b)
      exact ⟨f, f1.1, ⟨x, t, f2⟩, l_fixes_vector_c⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, l_fixes_vector_c⟩ := k Y y' fun c => n (.inl c)
    obtain ⟨f', q_factor, ⟨x', t', h_witness_24⟩, log_factorial_nonneg⟩ := k Z z' fun c => n (.inr c)
    exact ((le_H_plus_one_times_pi D U y N).2.2.2.2.2.2.2.1 f f' f1 q_factor fun x v => mul_eq_zero.2
      ((u (subset_of_saturation _ _ v)).imp (l_fixes_vector_c _) (log_factorial_nonneg _))).elim (fun v => f2 (v x t)) fun v => h_witness_24 (v x' t')

theorem real_span_le_iff {a b : ℕ} {U : nat_le_mul_class a} {V : Submodule ℝ (vec_2 b ℝ)} (A : Matrix (Fin b) (Fin a) ℝ) (h : ∀ x ∈ U, A *ᵥ int_to_rat_coe x ∈ V)
    {y} (u : y ∈ real_span_lie U) : A *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap A.mulVecLin)).2 (forall_mem_image.2 h) u
theorem membership_gives_decomposition {U y} (h : D.good_sequence_properties U y) : D.compatible_tau_lie U y ∧ h_omega_set D.L D.y₀ U = D.shifted_set U y :=
  ⟨L.strong_implies_weak_condition h, Set.ext fun _ => and_congr_right fun _ => ((real_span_lie U).sub_mem_iff_left h.2.2).symm⟩
theorem exists_image_cover (lv : F.theta_abelian_variety_heights) {γ} (g : γ ∈ D.tag_of 1) {U} (h : D.Sub U) :
    ∃ U', D.Sub U' ∧ multiplicative_action_instance γ '' h_omega_set D.L D.y₀ U = h_omega_set D.L D.y₀ U' := by
  have e : map_to_real_x (gl_int_to_matrix_R ℚ γ) = gl_int_to_matrix_R ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ real_span_lie (U.map (gl_int_to_matrix_R ℚ γ).mulVecLin) ↔ ∃ y ∈ real_span_lie U, multiplicative_action_instance γ y = x := fun x => by
    rw [L.span_map_eq_map_span, e]
    rfl
  refine ⟨U.map (gl_int_to_matrix_R ℚ γ).mulVecLin, ?_, Subset.antisymm (forall_mem_image.2 fun y u =>
    ⟨group_action_preserves_subset lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, ad_int_equivariance (gamma_in_level3_implies_L_property lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (action_inv_right γ y)).mp (group_action_preserves_subset lv (inv_mem g) u.1), v⟩, rfl⟩
theorem image_measure_invariance {γ} (n : ∀ γ ∈ D.tag_of 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) (g : γ ∈ D.tag_of 1) (W : Set (vec_2 D.n ℝ)) :
    multiplicative_action_instance γ '' jet_universe_contains_special_set Λ W = jet_universe_contains_special_set Λ (multiplicative_action_instance γ '' W) := Subset.antisymm (by
  rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
  exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [action_composition_group_action_height_bounds_2, action_composition_group_action_height_bounds_2, action_inv_right]⟩) (by
  rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [action_composition_group_action_height_bounds_2, action_composition_group_action_height_bounds_2, inv_inv]; exact action_inv_right γ⁻¹ _⟩)
theorem dense_set_propagation (le : Λ ≤ Γ) (S : Set (vec_2 D.n ℝ)) : schneider_transcendence_height D.L D.y₀ Γ S ↔ ∃ S', schneider_transcendence_height D.L D.y₀ Λ S' ∧ S = jet_universe_contains_special_set Γ S' :=
  ⟨fun ⟨U, a, b, e⟩ => ⟨_, ⟨U, a, b, rfl⟩, e.trans (hull_idempotent_subset le _).symm⟩,
    fun ⟨_, ⟨U, a, b, e⟩, e'⟩ => ⟨U, a, b, (e'.trans (congrArg _ e)).trans (hull_idempotent_subset le _)⟩⟩

theorem group_span_via_action (G : Subgroup (gl_int D.n)) (W : Set (vec_2 D.n ℝ)) : matrix_quadratic_form_bounds.F.theta_image_set (fun γ : G => multiplicative_action_instance γ.1) ⊤ W = jet_universe_contains_special_set G W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, u⟩ => ⟨γ.1, γ.2, u⟩, fun ⟨γ, g, u⟩ => ⟨⟨γ, g⟩, trivial, u⟩⟩
structure normal_basis_data (D : data_bundle_almost_complex_lattice_automorphic) {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (Γ Λ : Subgroup (gl_int D.n)) : Prop where
  g1 : Γ ≤ D.tag_of 1
  m_divisible_by_three : D.tag_of 3 ≤ D.tag_of 1
  le : Λ ≤ Γ
  iterate_B_le_ack_iterate_3 : Λ ≤ D.tag_of 3
  nm : ∀ γ ∈ D.tag_of 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
  c : group_action_separation_structure (fun γ : D.tag_of 3 => multiplicative_action_instance γ.1) (Λ.subgroupOf _) D.X (alternating_form D Λ) (matrix_quadratic_form_bounds.F.theta_specialization θ)
  c' : group_action_separation_structure (fun γ : Γ => multiplicative_action_instance γ.1) (Λ.subgroupOf _) D.X (alternating_form D Λ) (alternating_form D Γ)
  n0 : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ)
  n : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 D.X (alternating_form D Λ)
  gen : automorphic_forms.complex_factorization.field_data D.X (alternating_form D Λ)
  sp : ∀ U y, D.compatible_tau_lie U y → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (alternating_form D Λ) (jet_universe_contains_special_set Λ (D.shifted_set U y))
  e : ring_like_structure_on_relation D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Γ)
theorem normal_basis_exists (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) (lv : F.theta_abelian_variety_heights) (main_bounded_result : approximate_eigenvector_condition) (fintype_index : refined_iterate_covering) (ho : automorphic_function_algebra) (embed_to_r_vector : automorphic_form_invariance_equiv) (theta_specialization : analytic_torsor_property)
    (sp : tate_curve_property) {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (ar : galois_scheme_definitions D.L D.y₀ Γ) :
    ∃ Λ, normal_basis_data D θ Γ Λ := by
  obtain ⟨g1, Λ, le, f1, l_fixes_vector_c, nm⟩ := (fintype_index D).2 Γ ar
  have m_divisible_by_three := ((fintype_index D).1 3 three_pos).1
  have cl := (embed_to_r_vector D Λ f1.1).2.1
  have up : ∀ {G}, Λ ≤ G → ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W ∧ jet_universe_contains_special_set G W = W ↔
      matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Λ) W ∧ matrix_quadratic_form_bounds.F.theta_image_set (fun γ : G => multiplicative_action_instance γ.1) ⊤ W = W := fun {G} l W => by
    rw [group_span_via_action]
    exact and_congr_left fun e => ((cl W).trans (and_iff_left (closure_eq_invariant_set.2 fun γ u => closure_eq_invariant_set.1 e γ (l u)))).symm
  have matrix_map_subtype : ∀ {G 𝓕}, G ≤ D.tag_of 1 → Λ ≤ G → (∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W ∧ jet_universe_contains_special_set G W = W) →
      group_action_separation_structure (fun γ : G => multiplicative_action_instance γ.1) (Λ.subgroupOf G) D.X (alternating_form D Λ) 𝓕 := fun {G 𝓕} a l e =>
    ⟨fun x u => ⟨gl_rep_one x, fun γ _ => ⟨group_action_preserves_subset lv (a γ.2) u, fun δ _ => action_composition_group_action_height_bounds_2 _ _ x⟩⟩,
      ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩,
      separation_iff_pointwise.2 ⟨empty_subset _, fun _ _ _ => ⟨_, constant_function_in_space 1, one_ne_zero, nofun⟩⟩, fun Y Z y z =>
      separation_iff_pointwise.2 ⟨union_subset (separation_iff_pointwise.1 y).1 (separation_iff_pointwise.1 z).1, fun x u n =>
        let ⟨_, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (separation_iff_pointwise.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, abs_le_one_cases⟩ := (separation_iff_pointwise.1 z).2 x u fun v => n (.inr v)
        ⟨_, product_closed_in_function_space bound_iterated c1, mul_ne_zero k_leq_R_bound c2, fun σ v => mul_eq_zero.2 (v.imp (card_le_two_pow_T σ) (abs_le_one_cases σ))⟩⟩, fun W h γ => by
      obtain ⟨h1, h2⟩ := separation_iff_pointwise.1 ((cl W).1 h).1
      refine (cl _).2 ⟨separation_iff_pointwise.2 ⟨forall_mem_image.2 fun x u => group_action_preserves_subset lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (image_measure_invariance nm (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h2 _ (group_action_preserves_subset lv (a γ⁻¹.2) u) fun v => n ⟨_, v, action_inv_right γ.1⁻¹ x⟩
      exact ⟨_, compose_group_action_preserves_subring ho (gamma_in_level3_implies_L_property lv (a γ⁻¹.2)) bound_iterated, k_leq_R_bound, forall_mem_image.2 fun y v =>
        (congrArg f (action_inv_right γ.1 y)).trans (card_le_two_pow_T y v)⟩,
      fun W h s u => closure_eq_invariant_set.1 ((cl W).1 h).2 s.1 u, fun W => (e W).trans (up l W)⟩
  have c := matrix_map_subtype m_divisible_by_three l_fixes_vector_c.1 (main_bounded_result D 3 _ θ 𝒯 three_pos dvd_rfl B)
  have n0 := (proj_second_component _ _ _ θ 𝒯 B.model).1
  have n := c.bdd_above_implies n0.wf n0.bdd
  exact ⟨Λ, g1, m_divisible_by_three, le, l_fixes_vector_c.1, nm, c, matrix_map_subtype g1 le (embed_to_r_vector D Γ g1).2.1, n0, n, c.gen n1 n (automorphic_forms.complex_factorization.theta_generates_filter p2 B.model),
    fun U y => sp D 3 _ θ 𝒯 three_pos dvd_rfl B Λ U y l_fixes_vector_c, funext fun W => propext (theta_specialization D Γ g1 W)⟩

theorem approx_star : main_conclusion_conjunction := fun n1 shift_two rational_units_to_U_map proj_second_component p2 lv le_H_plus_one_times_pi _ al main_bounded_result fintype_index ho embed_to_r_vector theta_specialization sp => by
  suffices h : ∀ (D : data_bundle_almost_complex_lattice_automorphic) r (θ : vec_2 D.n ℝ → Fin r → ℂ) 𝒯 Γ, D.Base 3 θ 𝒯 → galois_scheme_definitions D.L D.y₀ Γ → structural_properties D.L D.y₀ Γ ∧
      (matrix_quadratic_form_bounds.F.finite_witness_set D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) D.is_toric_image_set → (∀ V, is_irreducible_component_irreducible_component_dimension_3 D.L D.y₀ Γ V → {W | is_maximal_irreducible_in D.L D.y₀ Γ V W}.Finite) ∧
        finite_cover_exists_irreducible_component_dimension_3 D.L D.y₀ Γ) from
    ⟨fun b n L J Γ m a => let ⟨r, θ, 𝒯, B⟩ := b ⟨n, L, J, m⟩ 3 three_pos dvd_rfl; (h _ r θ 𝒯 Γ B a).1,
      fun b n L J Γ m a => let ⟨r, θ, 𝒯, B, o⟩ := b ⟨n, L, J, m⟩; (h _ r θ 𝒯 Γ B a).imp_right fun u => u o⟩
  intro D r θ 𝒯 Γ B ar
  obtain ⟨Λ, g1, m_divisible_by_three, le, iterate_B_le_ack_iterate_3, nm, c, c', n0, n, gen, sp, e⟩ := normal_basis_exists n1 proj_second_component p2 lv main_bounded_result fintype_index ho embed_to_r_vector theta_specialization sp B ar
  have mv : ∀ S, schneider_transcendence_height D.L D.y₀ Λ S → ∀ γ ∈ D.tag_of 1, schneider_transcendence_height D.L D.y₀ Λ (multiplicative_action_instance γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := exists_image_cover lv g a
    exact ⟨U', a', e ▸ b.image _, (image_measure_invariance nm g _).trans (congrArg _ e)⟩
  have nb : ∀ p ∈ D.X, D.compatible_tau_lie ⊥ p := fun p u => ⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl,
    fun x v => by
      rw [(Submodule.mem_bot ℚ).1 v, show int_to_rat_coe 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
      exact zero_mem _⟩
  have : Countable (nat_le_mul_class D.n) := Function.Surjective.countable
    (f := fun s : Finset (vec_2 D.n ℚ) => Submodule.span ℚ (s : Set (vec_2 D.n ℚ))) fun U => IsNoetherian.noetherian U
  have cancellation_mod_three : matrix_quadratic_form_bounds.F.least_witness_exists D.X (alternating_form D Λ) (schneider_transcendence_height D.L D.y₀ Λ) := automorphic_forms.complex_factorization.orbit_is_least_element gen
    ((countable_range fun U => jet_universe_contains_special_set Λ (h_omega_set D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
      obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := membership_gives_decomposition ⟨b.1, a, b.2⟩
      rw [matrix_left_inverse]
      exact sp U x matrix_right_inverse) fun p u => by
      obtain ⟨-, a, b⟩ := (le_H_plus_one_times_pi D ⊥ p (nb p u)).2.2.2.2.1
      refine ⟨jet_universe_contains_special_set Λ (h_omega_set D.L D.y₀ (D.minimal_sub_object p)), ⟨⟨_, a, ⟨p, u, b⟩, rfl⟩, subset_of_saturation _ _ ⟨u, b⟩⟩, ?_⟩
      rintro _ ⟨⟨U, a, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨U', a', e'⟩ := exists_image_cover lv (g1 (le v)) a
      obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono
        (show D.minimal_sub_object p ≤ U' from sInf_le ⟨a', (e'.le ⟨x, t, e.symm⟩).2⟩)) t'.2⟩
      exact ⟨δ * γ, mul_mem v' v, z, w, (action_composition_group_action_height_bounds_2 _ _ z).symm⟩
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := rational_units_to_U_map _ _ (fun γ : Γ => multiplicative_action_instance γ.1) ⊤ D.X (alternating_form D Λ) (alternating_form D Γ) _ (schneider_transcendence_height D.L D.y₀ Γ) n c'.act c'.box_projection_property
    c'.cl (fun S h γ _ => mv S h _ (g1 γ.2)) (fun S => by simpa only [group_span_via_action] using dense_set_propagation le S) cancellation_mod_three
  have op := fun o => field_extension_rational_function_closure (c.opt n1 n (fun S h γ _ => mv S h _ (m_divisible_by_three γ.2)) (fun S => by simpa only [group_span_via_action] using dense_set_propagation iterate_B_le_ack_iterate_3 S) cancellation_mod_three o)
  unfold structural_properties finite_cover_exists_irreducible_component_dimension_3 defect_condition is_maximal_irreducible_in codimension_irreducible_component_dimension_3 dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3
  rw [e]
  refine ⟨⟨fun y u => ?_, four_arg_typed_product.1, ?_, four_arg_typed_product.2⟩, fun o => ⟨op o, shift_two _ _ _ _ q_bracket_bound four_arg_typed_product (op o)⟩⟩
  · have := pm_identity _ (sp ⊥ y (nb y u))
    rw [group_span_via_action, hull_idempotent_subset le, show jet_universe_contains_special_set Γ (D.shifted_set ⊥ y) = {x | ∃ γ ∈ Γ, x = multiplicative_action_instance γ y} from Set.ext fun _ =>
      ⟨fun ⟨γ, g, x, v, w⟩ => ⟨γ, g, sub_eq_zero.1 ((one_mulVec _).symm.trans (real_span_le_iff (V := ⊥) 1 (fun _ t => by
        rw [(Submodule.mem_bot ℚ).1 t, one_mulVec]; exact funext fun _ => Rat.cast_zero) v.2)) ▸ w⟩,
        fun ⟨γ, g, w⟩ => ⟨γ, g, y, y_in (nb y u), w⟩⟩] at this
    exact this
  · have t : real_span_lie (⊤ : nat_le_mul_class D.n) = ⊤ := eq_top_iff.2 ((Pi.basisFun ℝ _).span_eq.ge.trans (Submodule.span_mono
      (range_subset_iff.2 fun i => ⟨Pi.single i 1, trivial, funext fun j => by
        simp [int_to_rat_coe, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)))
    obtain ⟨a, b⟩ := al D 3 _ θ 𝒯 three_pos dvd_rfl B ⊤ _ ⟨lift_to_extended_index D, fun _ _ _ _ => trivial, fun _ _ => t.ge trivial⟩
    rw [show D.shifted_set ⊤ D.y₀ = D.X from sep_eq_self_iff_mem_true.2 fun _ _ => t.ge trivial,
      closure_eq_invariant_set.2 fun γ g x => group_action_preserves_subset lv g] at a b
    have := ((n1 _ _ _ n0).2.2.2.2 _ a).1
    rw [b, data_bundle_almost_complex_lattice_automorphic.product_height, t, top_inf_eq, automorphic_forms.complex_factorization.dim_invariant_under_gamma_closure c.cl n1 n c.act c.box_projection_property (automorphic_forms.complex_factorization.orbit_closure_subset_of_invariant c.act subset_rfl), ← ev_negation_identity] at this
    exact this

end almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
