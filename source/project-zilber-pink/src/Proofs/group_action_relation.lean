import Proofs.convergent_subalgebra_idempotent
import Proofs.lie_group_action_analytic
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.group_action_relation_properties
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L adjoin_generator_algebraic_structure
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {k w : ℕ} {f f' φ : function_fin_to_complex D} {c d : compatible_data D} {g : sq_matrix D.n ℝ} {u m : sq_matrix D.n ℂ} {x y z : vec_2 D.n ℝ}
  (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (property_N : N.structural_axioms) (cast_to_complex : trivial_spectrum) (over_matrix_identity : jet_bundle_axioms)

theorem trace_as_unit_matrix (h : y ∈ D.X) : N.is_fixed_point_condition D 1 y y := ⟨h, by rw [one_mulVec, sub_self, mulVec_zero]⟩
theorem scalar_mul_relation_transfer {e} (he : idempotent_projection D e) (h : u * e.map ofReal = m * e.map ofReal) (hx : x ∈ D.X) (t : N.is_fixed_point_condition D u x y) : N.is_fixed_point_condition D m x y := by
  have : ∀ u : sq_matrix D.n ℂ, u *ᵥ unit_conjugate x = (u * e.map ofReal) *ᵥ unit_conjugate x := fun u => by rw [← mulVec_mulVec, ← mat_vec_mul_commutes_real_embedding, he.1 x hx]
  rwa [N.is_fixed_point_condition, this, ← h, ← this]
theorem group_element_maps_to_valid (a : uniformly_expressible_family D g) : N.is_good_transform D (g.map ofReal) := a_commutes_with_map ofRealHom a.1
section
include property_N
theorem hom_composition_action (hx : x ∈ D.X) (a : N.is_good_transform D u) (b : N.is_good_transform D m) (t : N.is_fixed_point_condition D u x y) : N.is_fixed_point_condition D m y z ↔ N.is_fixed_point_condition D (m * u) x z :=
  (((property_N D).2.2 x hx).2.2.2 u y a t).2.1 m z b
theorem inverse_action_identity (hx : x ∈ D.X) (a : N.is_good_transform D u) (t : N.is_fixed_point_condition D u x y) : N.is_fixed_point_condition D u⁻¹ y x :=
  (hom_composition_action property_N hx a (inverse_preserves_normality a) t).2 (by rw [nonsing_inv_mul _ a.1]; exact trace_as_unit_matrix hx)
include cn cast_to_complex K
theorem nested_map_composition (hx : x ∈ D.X) (a : N.is_good_transform D u) (b : N.is_good_transform D m) (t : N.is_fixed_point_condition D u x y) (t' : N.is_fixed_point_condition D m y z) :
    rescaled_function D u w (rescaled_function D m w f) x = rescaled_function D (m * u) w f x := by
  rw [rescaled_function, rescaled_function, rescaled_function, (cast_to_complex D K u a x hx y t).1, (cast_to_complex D K m b y t.1 z t').1,
    (cast_to_complex D K _ (map_mul_distrib b a) x hx z ((hom_composition_action property_N hx a b t).1 t')).1, ((cn D).1 u a x hx y t).2.1 m, mul_pow, div_div]
end
section
include cn cast_to_complex K
theorem group_map_equals (a : uniformly_expressible_family D g) (hx : x ∈ D.X) : rescaled_function D (g.map ofReal) w f x = fiber_set_bounded_dependence_structure D g w f x := by
  rw [rescaled_function, (cast_to_complex D K _ (group_element_maps_to_valid a) x hx _ (((cn D).2.1 g a).2 x hx)).1, fiber_set_bounded_dependence_structure]
theorem compact_continuous_image_eventually (a : uniformly_expressible_family D g) {T W} (t : IsCompact T) (commutator_defect_with_ab : T ⊆ D.X) (o : growth_bound_structure D W) (h : ∀ x ∈ T, g *ᵥ x ∈ W) :
    ∀ᶠ m in 𝓝 (g.map ofReal), N.is_good_transform D m → ∀ x ∈ T, N.is_fixed_point_condition D m x (map_submodule_by_linear D m x) ∧ map_submodule_by_linear D m x ∈ W :=
  (t.eventually_forall_of_forall_eventually (P := fun m x => x ∈ D.X → N.is_good_transform D m → N.is_fixed_point_condition D m x (map_submodule_by_linear D m x) ∧ map_submodule_by_linear D m x ∈ W)
    fun y hy => by
      have := (cast_to_complex D K _ (group_element_maps_to_valid a) y (commutator_defect_with_ab hy) _ (((cn D).2.1 g a).2 y (commutator_defect_with_ab hy))).2.1 W (o _ (h y hy)).2
      rw [← nhdsWithin_univ, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at this
      exact this.mono fun _ k b => k ⟨trivial, b⟩).mono fun _ k b x hx => k x hx (commutator_defect_with_ab hx) b
end
include cast_to_complex K in
theorem relation_preserves_nhdd_eventually (a : N.is_good_transform D u) (hx : x ∈ D.X) (t : N.is_fixed_point_condition D u x y) {P : vec_2 D.n ℝ → Prop} (h : ∀ᶠ z in 𝓝[D.X] y, P z) :
    ∀ᶠ z in 𝓝[D.X] x, N.is_fixed_point_condition D u z (map_submodule_by_linear D u z) ∧ P (map_submodule_by_linear D u z) :=
  ((cast_to_complex D K u a x hx y t).2.1 _ h).curry.self_of_nhds.mono fun _ k => k a
include over_matrix_identity
theorem relation_B_unique (h : K.J d k f f') : K.J d k f φ ↔ f' =ᶠ[𝓝[D.X] d.y'] φ := ((over_matrix_identity D K d).2.2.2.1 k f f' h).2.2.2.1 φ
theorem jet_implies (h : K.J d k f f') : analytic_at_point_galois_descent_framework D f' d.y' := ((over_matrix_identity D K d).2.2.2.1 k f f' h).2.1
theorem one_2 (d : compatible_data D) (a : N.is_good_transform D u) (hx : x ∈ D.X) (t : N.is_fixed_point_condition D u x y) : ∃ e : compatible_data D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = y ∧ e.h = u ∧
    K.lam e = 1 ∧ ∀ w f, analytic_at_point_galois_descent_framework D f y → ∀ φ, φ =ᶠ[𝓝[D.X] x] rescaled_function D u w f → K.J e w φ f := by
  obtain ⟨e, e1, rfl, rfl, rfl, bounded_height_and_index_main_implication⟩ := (over_matrix_identity D K d).2.2.2.2.2.2.2.2.2 u a x hx y t
  exact ⟨e, e1, rfl, rfl, rfl, bounded_height_and_index_main_implication, fun w f h φ k => (((over_matrix_identity D K e).2.2.2.2.2.2.2.2.1 e1).2 w φ f).2 ⟨h, by rwa [bounded_height_and_index_main_implication, one_pow, one_smul]⟩⟩
theorem post (d : compatible_data D) (a : N.is_good_transform D u) (hx : x ∈ D.X) (t : N.is_fixed_point_condition D u x d.y') : ∃ e : compatible_data D, e.σ = d.σ ∧ e.y = d.y ∧ e.y' = x ∧
    ∀ w f f', K.J d w f f' → K.J e w f (rescaled_function D u w f') := by
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T, -, -, block_matrix_assembly⟩ := one_2 (K := K) over_matrix_identity d a hx t
  obtain ⟨c, c1, c2, abs_le_one_cases, -, -, main_result_step_three⟩ := (over_matrix_identity D K b).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, g_inverse_lipschitz, -, -, -, eventually_property_c_at_top⟩ := (over_matrix_identity D K d).2.2.2.2.2.2.2.1 c (c2.trans card_le_two_pow_T)
  exact ⟨e, by rw [e1, c1, bound_iterated]; rfl, e2, g_inverse_lipschitz.trans (abs_le_one_cases.trans k_leq_R_bound), fun w f f' h =>
    eventually_property_c_at_top w _ _ _ h ((main_result_step_three w _ _).1 (block_matrix_assembly w f' (jet_implies over_matrix_identity h) _ .rfl))⟩
include cn cast_to_complex
theorem pre (d : compatible_data D) {a : sq_matrix D.n ℚ} (r : uniformly_expressible_family D (map_to_real_x a)) (hx : x ∈ D.X) (t : d.y = map_to_real_x a *ᵥ x) : ∃ e : compatible_data D, e.σ = d.σ ∧ e.y = x ∧
    e.y' = d.y' ∧ e.h = d.h * le_pow_base_bound D a ∧ K.lam e = K.lam d ∧ ∀ w f f', K.J d w f f' → K.J e w (fiber_set_bounded_dependence_structure D (map_to_real_x a) w f) f' := by
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ := one_2 (K := K) over_matrix_identity d (group_element_maps_to_valid r) hx (((cn D).2.1 _ r).2 x hx)
  obtain ⟨e, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, -, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := (over_matrix_identity D K b).2.2.2.2.2.2.2.1 d (t.trans card_le_two_pow_T.symm)
  refine ⟨e, by rw [e1, bound_iterated]; rfl, e2.trans k_leq_R_bound, g_inverse_lipschitz, ?_, by rw [bounded_height_and_index_main_implication, le_two_pow_T, map_one, one_mul], fun w f f' h => nonzero_weight_existence_main_implication_chains_2 w _ _ _
    (poly_struct_invariance w f (t ▸ ((over_matrix_identity D K d).2.2.2.1 w f f' h).1) _ (eventually_nhdsWithin_of_forall fun y hy => (group_map_equals (K := K) cn cast_to_complex r hy).symm)) h⟩
  rw [eventually_property_c_at_top, block_matrix_assembly]
  exact congrArg _ (Matrix.ext fun i j => (congrArg d.σ (ofReal_ratCast _)).trans ((map_ratCast _ _).trans (ofReal_ratCast _).symm))
theorem three_way_shifted_sum {a : sq_matrix D.n ℚ} (r : uniformly_expressible_family D (map_to_real_x a)) (s : d.σ = c.σ) (t : d.y = map_to_real_x a *ᵥ c.y) : N.is_good_transform D (d.h * le_pow_base_bound D a * c.h⁻¹) ∧
    N.is_fixed_point_condition D (d.h * le_pow_base_bound D a * c.h⁻¹) c.y' d.y' ∧ ∀ w f f' φ, K.lam d ^ w = K.lam c ^ w → K.J d w f f' →
      K.J c w (fiber_set_bounded_dependence_structure D (map_to_real_x a) w f) φ → φ =ᶠ[𝓝[D.X] c.y'] rescaled_function D (d.h * le_pow_base_bound D a * c.h⁻¹) w f' := by
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ := pre (K := K) cn cast_to_complex over_matrix_identity d r c.ok.1 t
  obtain ⟨i, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose, choice_cubic_bound, iterate_six_unfold⟩ := (over_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, -, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := (over_matrix_identity D K i).2.2.2.2.2.2.2.1 b (k_leq_R_bound.trans iterate_three_eq_compose.symm)
  obtain ⟨one_le_I_one, one_le_two_pow_nat⟩ := (over_matrix_identity D K e).2.2.2.2.2.2.2.2.1 (by rw [e1, i_two_ge_one, bound_iterated, s]; exact c.σ.symm_trans_self)
  have positive_definite_preserved_by := e.ok.2.2.1
  rw [eventually_property_c_at_top, block_matrix_assembly, iterate_four_eq_compose, bound_iterated, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _] at one_le_I_one one_le_two_pow_nat positive_definite_preserved_by
  rw [e2, g_inverse_lipschitz, inv_gamma_mul_eq_one, card_le_two_pow_T] at one_le_I_one one_le_two_pow_nat
  refine ⟨positive_definite_preserved_by, one_le_I_one, fun w f f' φ l h h' => ?_⟩
  have := ((one_le_two_pow_nat w φ f').1 (nonzero_weight_existence_main_implication_chains_2 w _ _ _ ((iterate_six_unfold w _ _).1 h') (poly_struct_invariance w f f' h))).2
  rwa [bounded_height_and_index_main_implication, le_two_pow_T, bound_iterated, s, mul_pow, l, ← mul_pow, choice_cubic_bound, one_pow, one_smul] at this

include property_N
theorem lift_commute_and_matrix_identity (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (el : group_action_closure_axioms) (fx : unique_fixed_point_nearby) (minimal_primes_degree_bound : analytic_function_axioms) (rk : jet_polynomial_factorization) (mul_e2_eq_self : contractible_trace_balls_covering) (k_leq_R_bound : ball_system_axioms) (top_level_sigma_equals_base : local_contractibility) (ar : cocycle_correction_existence) : local_jacobian_extension := by
  intro D K k r θ B p cm
  classical
  obtain ⟨ρ, S, d, n0, T⟩ := top_level_sigma_equals_base D K k r θ B p cm
  obtain ⟨ρ', n1, shift_two⟩ := exists_between n0
  obtain ⟨o', m', group_action_jet_inverse_transfer, cp, -⟩ := k_leq_R_bound D p cm.1 ρ'
  obtain ⟨C, c1, c2, abs_le_one_cases⟩ := cp ρ shift_two
  have o := (k_leq_R_bound D p cm.1 ρ).1
  have torus_element := (m' n1).1
  have trace_zero_sl2_subalgebra := c2.trans abs_le_one_cases
  obtain ⟨e, he, idempotent_commutes_with_a, -, -⟩ := term_soudpy D
  have submonoid_element_is_nonsingular : ∀ {g}, degree_bound_transfer D g → uniformly_expressible_family D (map_to_real_x g) := fun a => ((el D).2.1 _ a).2.1
  have height_zero_real : ∀ i, finite_generation_bound D k (θ · i) := fun i => ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
    rintro _ ⟨γ, h, rfl⟩
    refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
    have := (galois_descent_framework.K.cocycle_property cn (galois_descent_framework.K.congruence_element_maps_to_group cn h) y.2).1
    rwa [show (gl_int_to_matrix_R ℝ γ).map ofReal = matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ from Matrix.ext fun _ _ => ofReal_intCast _] at this)⟩
  have real_span_lie : ∀ {w f g}, k ∣ w → finite_generation_bound D w f → degree_bound_transfer D g → finite_generation_bound D w (fiber_set_bounded_dependence_structure D (map_to_real_x g) w f) := fun ⟨j, e⟩ h a => by
    subst e; exact ((rk D K k r θ B).1 j _).1 h _ a
  have hl : ∀ {w f}, k ∣ w → finite_generation_bound D w f → ∀ᶠ σ in fiber_norm_scaling, ∀ x ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ, analytic_at_point_galois_descent_framework D (S σ w f) x := fun {w f} ⟨j, e⟩ h => by
    subst e
    exact (T.all Unit (fun _ => j) (fun _ => f) fun _ => h).mono fun σ a x hx => (a x hx).elim fun c b => b.1.2.1 ▸ jet_implies over_matrix_identity (b.2 ())
  have ty : ∀ q ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ', Tendsto (fun σ => (d q σ).y') fiber_norm_scaling (𝓝[D.X] q) := fun q m =>
    tendsto_nhdsWithin_iff.2 ⟨(T.product_sum_eval q (trace_zero_sl2_subalgebra m)).2.1, .of_forall fun σ => (d q σ).ok.2.1⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : sq_matrix D.n ℚ → vec_2 D.n ℝ → (ℂ ≃+* ℂ) → sq_matrix D.n ℂ, ∀ g q σ, (d (map_to_real_x g *ᵥ q) σ).h * le_pow_base_bound D g * (d q σ).h⁻¹ = μ g q σ :=
    ⟨_, fun _ _ _ => rfl⟩
  have t0 : ∀ g, degree_bound_transfer D g → ∀ q ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ', map_to_real_x g *ᵥ q ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ' → Tendsto (μ g q) fiber_norm_scaling (𝓝 (le_pow_base_bound D g)) ∧
      (∀ᶠ σ in fiber_norm_scaling, N.is_good_transform D (μ g q σ) ∧ N.is_fixed_point_condition D (μ g q σ) (d q σ).y' (d (map_to_real_x g *ᵥ q) σ).y') ∧ ∀ w f, k ∣ w → finite_generation_bound D w f → ∀ᶠ σ in fiber_norm_scaling,
        S σ w (fiber_set_bounded_dependence_structure D (map_to_real_x g) w f) =ᶠ[𝓝[D.X] (d q σ).y'] rescaled_function D (μ g q σ) w (S σ w f) := fun g a q m m₁ => by
    have A := ((T.product_sum_eval q (trace_zero_sl2_subalgebra m)).1.and (T.product_sum_eval _ (trace_zero_sl2_subalgebra m₁)).1).mono fun σ b => And.intro (b.2.2.2.trans b.1.2.2.symm)
      (three_way_shifted_sum (K := K) cn cast_to_complex over_matrix_identity (submonoid_element_is_nonsingular a) (b.2.1.trans b.1.1.symm) (b.2.2.1.trans (congrArg _ b.1.2.1.symm)))
    have := ((T.product_sum_eval _ (trace_zero_sl2_subalgebra m₁)).2.2.1.mul_const (le_pow_base_bound D g)).mul (convergent_subalgebra_idempotent.inverse_tendsto_to_one (T.product_sum_eval q (trace_zero_sl2_subalgebra m)).2.2.1)
    simp only [hμ, one_mul, mul_one] at A this
    exact ⟨this, A.mono fun σ b => ⟨b.2.1, b.2.2.1⟩, fun w f matrix_right_inverse matrix_left_inverse => (A.and (((T.product_sum_eval _ (trace_zero_sl2_subalgebra m₁)).2.2.2.1 w f matrix_right_inverse matrix_left_inverse).and
      ((T.product_sum_eval q (trace_zero_sl2_subalgebra m)).2.2.2.1 w _ matrix_right_inverse (real_span_lie matrix_right_inverse matrix_left_inverse a)))).mono fun σ b => b.1.2.2.2 w f _ _ (by
        obtain ⟨j, rfl⟩ := matrix_right_inverse; rw [pow_mul, pow_mul, b.1.1]) b.2.1 b.2.2⟩
  have t1 : ∀ g, degree_bound_transfer D g → map_to_real_x g *ᵥ p ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ' → ∀ O ∈ 𝓝[D.X] (map_to_real_x g *ᵥ p), ∀ q ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ', map_to_real_x g *ᵥ q ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ' → ∀ᶠ σ in fiber_norm_scaling,
      ∀ᶠ x in 𝓝[D.X] p, (N.is_fixed_point_condition D (μ g q σ) x (map_submodule_by_linear D (μ g q σ) x) ∧ map_submodule_by_linear D (μ g q σ) x ∈ O) ∧
        ∀ i, S σ k (fiber_set_bounded_dependence_structure D (map_to_real_x g) k (θ · i)) x = rescaled_function D (μ g q σ) k (S σ k (θ · i)) x := fun g a mp O hO q m m₁ => by
    have reflection_fixes_v := ((cn D).2.1 _ (submonoid_element_is_nonsingular a)).1
    have action_preserves_C : ∀ x, (map_to_real_x g)⁻¹ *ᵥ map_to_real_x g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ (submonoid_element_is_nonsingular a).1.1, one_mulVec]
    have O_leq_V_subring := (k_leq_R_bound D _ (reflection_fixes_v.2 p cm.1) ρ').1
    have pc := (mul_e2_eq_self D p cm.1).2.2.1 _ (reflection_fixes_v.2 p cm.1) ρ'
    rw [← group_action_jet_inverse_transfer _ reflection_fixes_v] at O_leq_V_subring pc
    have h_theta_product : growth_bound_structure D (reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ' ∩ (map_to_real_x g)⁻¹.mulVec '' reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ') := fun x b => ⟨(o' x b.1).1, inter_mem (o' x b.1).2 (O_leq_V_subring x b.2).2⟩
    obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := t0 g a q m m₁
    filter_upwards [double_submodule_via_product, eventually_all.2 fun i => triple_product_of_t_minus_one_is_zero k _ dvd_rfl (height_zero_real i), eventually_all.2 fun i => hl dvd_rfl (height_zero_real i),
      eventually_all.2 fun i => hl dvd_rfl (real_span_lie dvd_rfl (height_zero_real i) a), (ty q m).eventually (h_theta_product q ⟨m, _, m₁, action_preserves_C q⟩).2,
      u1.eventually (compact_continuous_image_eventually (K := K) cn cast_to_complex (submonoid_element_is_nonsingular a) (c1.image (continuous_const.matrix_mulVec continuous_id (A := fun _ => (map_to_real_x g)⁻¹)))
        (by rintro _ ⟨x, b, rfl⟩; exact reflection_fixes_v.2 x (abs_le_one_cases b).1) o (by
          rintro _ ⟨x, b, rfl⟩
          show map_to_real_x g *ᵥ (map_to_real_x g)⁻¹ *ᵥ x ∈ _
          rw [mulVec_mulVec, mul_nonsing_inv _ (submonoid_element_is_nonsingular a).1.1, one_mulVec]; exact abs_le_one_cases b)),
      u1.eventually ((cast_to_complex D K _ (group_element_maps_to_valid (submonoid_element_is_nonsingular a)) p cm.1 _ (((cn D).2.1 _ (submonoid_element_is_nonsingular a)).2 p cm.1)).2.1 O hO).curry] with σ v1 v2 v3 bound_g_by_beta_J height_one_spectrum_at_five v6 colon_bound_2
    filter_upwards [colon_bound_2, (h_theta_product p ⟨torus_element, _, mp, action_preserves_C p⟩).2] with x w_of_EE_identity w_of_WEx_identity
    refine ⟨w_of_EE_identity v1.1, fun i => (minimal_primes_degree_bound D _).2.2 _ _ h_theta_product pc (fun y b => ⟨bound_g_by_beta_J i y (trace_zero_sl2_subalgebra b.1), ?_⟩) _ height_one_spectrum_at_five (v2 i) w_of_WEx_identity⟩
    have := v6 v1.1 y (Set.image_mono c2 b.2)
    exact ((cast_to_complex D K _ v1.1 y b.1.1 _ this.1).2.2.2 k _ (v3 i _ this.2)).1
  have t2 : ∀ g, degree_bound_transfer D g → ∀ q ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ', map_to_real_x g *ᵥ q ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ' → map_to_real_x g *ᵥ p ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ' → ∀ᶠ σ in fiber_norm_scaling,
      μ g q σ * e.map ofReal = μ g p σ * e.map ofReal := fun g a q m m₁ mp => by
    obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := (T.product_sum_eval _ (trace_zero_sl2_subalgebra mp)).2.2.2.2
    filter_upwards [one_le_two_pow_nat, t1 g a mp O one_le_I_one q m m₁, t1 g a mp O one_le_I_one p torus_element mp, (t0 g a q m m₁).2.1, (t0 g a p torus_element mp).2.1] with σ v1 v2 v3 bound_g_by_beta_J height_one_spectrum_at_five
    have := ((central_idempotent_axioms_conclusion D e he).2.2.2 p cm.1).2 _ (map_mul_distrib (inverse_preserves_normality height_one_spectrum_at_five.1) bound_g_by_beta_J.1) (by
      filter_upwards [v2, v3, self_mem_nhdsWithin] with x w_of_EE_identity w_of_WEx_identity hx
      have delta_x_expansion_sum := pow_ne_zero k ((cn D).1 _ bound_g_by_beta_J.1 x hx _ w_of_EE_identity.1.1).1
      have delta_eq_difference := pow_ne_zero k ((cn D).1 _ height_one_spectrum_at_five.1 x hx _ w_of_WEx_identity.1.1).1
      refine (hom_composition_action property_N hx bound_g_by_beta_J.1 (inverse_preserves_normality height_one_spectrum_at_five.1) w_of_EE_identity.1.1).1 ?_
      rw [v1 _ w_of_EE_identity.1.2 _ w_of_WEx_identity.1.2 ⟨_, div_ne_zero delta_eq_difference delta_x_expansion_sum, funext fun i => ((div_eq_iff delta_eq_difference).1 ((w_of_WEx_identity.2 i).symm.trans (w_of_EE_identity.2 i))).trans (by
        rw [rescaled_function, Pi.smul_apply, smul_eq_mul]; ring)⟩]
      exact inverse_action_identity property_N hx height_one_spectrum_at_five.1 w_of_WEx_identity.1.1)
    rw [← mul_nonsing_inv_cancel_left (μ g p σ) (_ * _) height_one_spectrum_at_five.1.1, ← mul_assoc (_⁻¹), this]
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := ar D e _ fiber_norm_scaling (fun q σ => (d q σ).h) p he cm _ (o' p torus_element).2 (fun _ b => b.1) (fun q m =>
    ⟨(T.product_sum_eval q (trace_zero_sl2_subalgebra m)).2.2.1, by
      filter_upwards [(T.product_sum_eval q (trace_zero_sl2_subalgebra m)).1, (mem_inf_of_left (mem_principal_self _) : ∀ᶠ σ in fiber_norm_scaling, ∀ z, IsAlgebraic ℚ z → σ z = z)] with σ a b
      exact ⟨(d q σ).ok.2.2.1, (central_idempotent_axioms_conclusion D e he).2.2.1 _ fun i j => a.1.symm ▸ b _ (idempotent_commutes_with_a i j).algebraMap⟩⟩) (by simpa only [hμ] using t2)
  simp only [hμ] at triple_product_of_t_minus_one_is_zero
  have sum_bounded_by_next_growth : ∀ q ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ', D.matrix_entrywise_bounded_analytic q → ∀ᶠ σ in fiber_norm_scaling, N.is_fixed_point_condition D (u σ) q (d q σ).y' := fun q m c => by
    have e0 := (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 p (one_mulVec p)).eventually
      (eventually_nhdsWithin_iff.1 (o' p torus_element).2)).eventually_nhds
    obtain ⟨t, opaque_implication_3, implies_four_properties⟩ := (((((continuous_exp_smul_delta_alt (ad D.L ℝ q)).tendsto' 0 1 (by rw [zero_smul, NormedSpace.exp_zero])).eventually
      e0).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
    rw [← ad_smul_linear_bilinear_symplectic_bounds] at opaque_implication_3
    obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := fx D q c.1 t fun z => by
      have := congrArg Complex.im z
      rw [Complex.exp_ofReal_mul_I_im] at this
      exact (_root_.Real.sin_pos_of_pos_of_le_one implies_four_properties.1 implies_four_properties.2).ne' this
    obtain ⟨_, ⟨d1, complex_sum_bounded_by⟩, δ, ⟨-, -, d2, d3, -⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 q c).2.2 t) _ ((one_le_two_pow_nat O one_le_I_one).and opaque_implication_3)
    obtain ⟨z, -, -, hz⟩ := d1 (submonoid_element_is_nonsingular d2).1
    replace complex_sum_bounded_by := complex_sum_bounded_by ((submonoid_element_is_nonsingular d2).2 p cm.1)
    have k := (t0 δ d2 q m (d3.symm ▸ m)).2.1
    rw [d3] at k
    filter_upwards [double_submodule_via_product, triple_product_of_t_minus_one_is_zero δ d2 (o' _ complex_sum_bounded_by).2, t2 δ d2 q m (d3.symm ▸ m) complex_sum_bounded_by, k, ((convergent_subalgebra_idempotent.inverse_tendsto_to_one u1).prodMk (ty q m)).eventually
      ((cast_to_complex D K 1 ⟨by simp, by simp⟩ q c.1 q (trace_as_unit_matrix c.1)).2.1 O one_le_I_one)] with σ v1 v2 v3 bound_g_by_beta_J height_one_spectrum_at_five
    obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := height_one_spectrum_at_five (inverse_preserves_normality v1.1)
    have W_cubed_zero := inverse_action_identity property_N (d q σ).ok.2.1 (inverse_preserves_normality v1.1) w_of_EE_identity
    rw [nonsing_inv_nonsing_inv _ v1.1.1] at W_cubed_zero
    have W_Ex_zero_if_EE_eigen := (hom_composition_action property_N w_of_EE_identity.1 (group_element_maps_to_valid (submonoid_element_is_nonsingular d2)) v1.1 (((cn D).2.1 _ (submonoid_element_is_nonsingular d2)).2 _ w_of_EE_identity.1)).2 (scalar_mul_relation_transfer he (by
      rw [mul_assoc, v1.2, ← mul_assoc, v3, mul_assoc, ← v1.2, ← mul_assoc]; exact v2) w_of_EE_identity.1 ((hom_composition_action property_N w_of_EE_identity.1 v1.1 bound_g_by_beta_J.1 W_cubed_zero).1 bound_g_by_beta_J.2))
    have h_val_eq_max := (cast_to_complex D K _ (inverse_preserves_normality v1.1) _ (d q σ).ok.2.1 _ (inverse_action_identity property_N ((submonoid_element_is_nonsingular d2).2 _ w_of_EE_identity.1) v1.1 W_Ex_zero_if_EE_eigen)).1
    rwa [(hz _ w_of_WEx_identity h_val_eq_max.symm).trans (hz q (mem_of_mem_nhdsWithin c.1 one_le_I_one) d3).symm] at W_cubed_zero
  have twisted_action_on_triple : ∀ᶠ σ in fiber_norm_scaling, ∀ x ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ', N.is_fixed_point_condition D (u σ) x (map_submodule_by_linear D (u σ) x) ∧ map_submodule_by_linear D (u σ) x ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ := by
    have := compact_continuous_image_eventually (K := K) (g := 1) cn cast_to_complex ⟨⟨by simp, by simp⟩, by simp⟩ c1 (fun _ b => (abs_le_one_cases b).1) o fun x b => (one_mulVec x).symm ▸ abs_le_one_cases b
    rw [Matrix.map_one _ ofReal_zero ofReal_one] at this
    exact ((u1.eventually this).and double_submodule_via_product).mono fun σ b x hx => b.1 b.2.1 x (c2 hx)
  have opaque_implication_3 : ∀ g, degree_bound_transfer D g → map_to_real_x g *ᵥ p ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ' → ∀ w f, k ∣ w → finite_generation_bound D w f → ∀ᶠ σ in fiber_norm_scaling, ∀ c : compatible_data D, c.y' = p →
      (∀ w f f', K.J (d p σ) w f f' → K.J c w f (rescaled_function D (u σ) w f')) →
      K.J c w (fiber_set_bounded_dependence_structure D (map_to_real_x g) w f) (fiber_set_bounded_dependence_structure D (map_to_real_x g) w (rescaled_function D (u σ) w (S σ w f))) := fun g a m w f matrix_right_inverse matrix_left_inverse => by
    filter_upwards [double_submodule_via_product, triple_product_of_t_minus_one_is_zero g a (o' _ m).2, twisted_action_on_triple, sum_bounded_by_next_growth p torus_element cm, (t0 g a p torus_element m).2.1, (t0 g a p torus_element m).2.2 w f matrix_right_inverse matrix_left_inverse,
      (T.product_sum_eval p (trace_zero_sl2_subalgebra torus_element)).2.2.2.1 w _ matrix_right_inverse (real_span_lie matrix_right_inverse matrix_left_inverse a)] with σ v1 v2 v3 bound_g_by_beta_J height_one_spectrum_at_five v6 colon_bound_2 c c1 c2
    rw [relation_B_unique over_matrix_identity (c2 _ _ _ colon_bound_2), c1]
    filter_upwards [relation_preserves_nhdd_eventually (K := K) cast_to_complex v1.1 cm.1 bound_g_by_beta_J (v6.and (relation_preserves_nhdd_eventually (K := K) cast_to_complex height_one_spectrum_at_five.1 bound_g_by_beta_J.1 height_one_spectrum_at_five.2 (.of_forall fun _ => trivial))),
      ((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin (submonoid_element_is_nonsingular a).2).eventually (o' _ m).2,
      self_mem_nhdsWithin] with x w_of_EE_identity w_of_WEx_identity hx
    have := ((central_idempotent_axioms_conclusion D e he).2.2.2 x hx).1 _ _ v2
    rw [← group_map_equals (K := K) cn cast_to_complex (submonoid_element_is_nonsingular a) hx, nested_map_composition (K := K) cn property_N cast_to_complex hx (group_element_maps_to_valid (submonoid_element_is_nonsingular a)) v1.1 (((cn D).2.1 _ (submonoid_element_is_nonsingular a)).2 x hx) (v3 _ w_of_WEx_identity).1, rescaled_function,
      w_of_EE_identity.2.1, ← rescaled_function, nested_map_composition (K := K) cn property_N cast_to_complex hx v1.1 height_one_spectrum_at_five.1 w_of_EE_identity.1 w_of_EE_identity.2.2.1, rescaled_function, rescaled_function, this.1, this.2]
    rfl
  refine ⟨_, (o' p torus_element).2, fun ι _ j f 𝒢 hf fg hg Q rational_units_to_U_map scale_integer_matrix hq => ?_⟩
  have iq : ∀ q ∈ insert p Q, q ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ' ∧ D.matrix_entrywise_bounded_analytic q := Set.forall_mem_insert.2 ⟨⟨torus_element, cm⟩, fun q b => ⟨rational_units_to_U_map b, hq q b⟩⟩
  filter_upwards [double_submodule_via_product, twisted_action_on_triple, T.all ι j f hf, (eventually_all_finite (scale_integer_matrix.insert p)).2 fun q b => ((sum_bounded_by_next_growth q (iq q b).1 (iq q b).2).and
      (T.product_sum_eval q (trace_zero_sl2_subalgebra (iq q b).1)).1).and ((eventually_all.2 fun i => (T.product_sum_eval q (trace_zero_sl2_subalgebra (iq q b).1)).2.2.2.1 k _ dvd_rfl (height_zero_real i)).and
        (eventually_all.2 fun i => (T.product_sum_eval q (trace_zero_sl2_subalgebra (iq q b).1)).2.2.2.1 _ _ (dvd_mul_right k _) (hf i))),
    (eventually_all_finite fg).2 fun g b => (eventually_all.2 fun i => opaque_implication_3 g (hg g b).1 (hg g b).2 k _ dvd_rfl (height_zero_real i)).and
      (eventually_all.2 fun i => opaque_implication_3 g (hg g b).1 (hg g b).2 _ _ (dvd_mul_right k _) (hf i))] with σ v1 v2 v3 bound_g_by_beta_J height_one_spectrum_at_five
  refine ⟨fun y i => rescaled_function D (u σ) k (S σ k (θ · i)) y, fun i => rescaled_function D (u σ) (k * j i) (S σ (k * j i) (f i)), fun x hx => ?_⟩
  by_cases b : x ∈ insert p Q
  · obtain ⟨⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, -⟩, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩ := bound_g_by_beta_J x b
    obtain ⟨c, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := post (K := K) over_matrix_identity (d x σ) v1.1 hx.1 w_of_EE_identity
    refine ⟨c, ⟨matrix_right_inverse.trans w_of_WEx_identity, unit_shift_lemma, fun i => pair_four_eq_neg_2 _ _ _ (W_Ex_zero_if_EE_eigen i)⟩, fun _ => matrix_left_inverse.trans W_cubed_zero, fun i => pair_four_eq_neg_2 _ _ _ (h_val_eq_max i), ?_⟩
    rintro rfl g a
    exact ⟨fun i => (height_one_spectrum_at_five g a).1 i c unit_shift_lemma pair_four_eq_neg_2, fun i => (height_one_spectrum_at_five g a).2 i c unit_shift_lemma pair_four_eq_neg_2⟩
  · obtain ⟨a, ⟨a1, a2, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := v3 _ (v2 x hx).2
    obtain ⟨c, c1, -, abs_le_one_cases, main_result_step_three⟩ := post (K := K) over_matrix_identity a v1.1 hx.1 (a2.symm ▸ (v2 x hx).1)
    exact ⟨c, ⟨c1.trans a1, abs_le_one_cases, fun i => main_result_step_three _ _ _ (a3 i)⟩, fun z => absurd (.inr z) b, fun i => main_result_step_three _ _ _ (a_le_t_minus_invR_times_J_with_Q i),
      fun z => absurd (.inl z) b⟩

end almost_complex_lattice_automorphic.galois_descent_framework.group_action_relation_properties
