import Proofs.homogeneous_closure_proportional
import Proofs.group_action_composition
import Proofs.coprod_block_matrix
import Proofs.polynomial_growth_subring
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.M
open MvPolynomial almost_complex_lattice_automorphic automorphic_transfer_framework.T automorphic_transfer_framework.L augmented_filter_structure
open Finsupp (degree mapDomain)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (ring_like_structure_on_relation homogeneous_poly_eval_set_irreducible_component_dimension_3 theta_specialization)
open theta_series_lie_algebra (Over over_subfield_iff_liftable over_X over_C eval_bind_eval pair_action_identity co)
open theta_series_lie_algebra.C (over_preserved_by_rename monomial_over_subfield monomial_to_poly eval_monomial_symmetric_algebra_coefficients min_gap_nnreal complement_level_set_sup)
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}

theorem membership_in_transformed_set_iff (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (witt_trunc_lift : ∀ S ∈ 𝔲, S.IsSymm) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) x ↔ z.1 ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  obtain ⟨S, -, e⟩ := (theta_series_lie_algebra.C.orbit_under_symmetric_subspace a.l witt_trunc_lift h.1).le w
  have g_inverse_lipschitz : theta_series_lie_algebra.delta_i z.1 = theta_series_lie_algebra.delta_i x.1 := by rw [e]; ext i j; simp [theta_series_lie_algebra.delta_i, theta_series_lie_algebra.corner_pair]
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (coprod_map_apply_inr i).symm.trans ((congrFun (sub_eq_zero.1 (orbit_closure_of_bot.le u.2)) _).trans (coprod_map_apply_inr i))
  · rw [show B.shifted_value z = B.shifted_value x from congrArg₂ (transfer_structure_congruence.probability_x B.e) (congrArg B.π g_inverse_lipschitz) e]; exact ⟨maps_into_E_X h, by simp⟩
theorem predicate_holds_for_all_naturals (a : main_hypotheses_bundle_automorphic_transfer_framework_3) : property_existence_and_separation := fun _ => ⟨1, one_pos, fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(slice_by_index _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := proportional_components_decompose p (univariate_slice_nonzero (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (membership_in_transformed_set_iff a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    pairwise_product_proportional_integrality_embedding_bounded ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (multiplicative_action_instance δ) ((membership_in_transformed_set_iff a D.symm u).1 t).2)⟩)⟩⟩⟩

theorem hensel_lemma_style {A ι : Type} {X W : Set A} {K : Subfield ℂ} (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (t : A → triplet_structure (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ theta_series_lie_algebra.extended_siegel_domain g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 (fun p => top_level_sigma_equals_base (co M (t p)) (ψ p)) K) W) :
    ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 (fun p => top_level_sigma_equals_base (D.θ (t p)) (ψ p)) K) W := by
  classical
  obtain ⟨s, c⟩ := tendsto_pow_zero_of_eps.1 c
  refine bilinear_form_definable (fun p m => ⟨D.model.ne _ (ht p m).1, (ht p m).2⟩) s fun p m u v u0 v0 h => c p m ?_
  rintro _ ⟨n, P, hP, o, rfl⟩ z
  refine (eval_as_sum_monomials _ _).trans ((Finset.sum_fiberwise_of_maps_to (fun d => Finset.mem_image_of_mem fun d =>
    min_gap_nnreal 𝔲 (mapDomain Prod.fst d)) _).symm.trans (Finset.sum_eq_zero fun f auxiliary_complex_matrix_G_result => ?_))
  obtain ⟨δ, e, n0, hj⟩ := D.gen _ (ht p m).1 ((P.support.filter fun d => min_gap_nnreal 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => theta_series_lie_algebra.C.equal_degree_and_hom_implies_equivalence (by rw [map_domain_degree_preserved, map_domain_degree_preserved, mv_poly_monomial_degree_bound hP u.1, mv_poly_monomial_degree_bound hP u'.1]) (u.2.trans u'.2.symm))
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 (D.model.ne _ (ht p m).1)).nonempty
  choose! j hj using hj
  have e1 : ∀ q (u v : ℂ), eval (Sum.elim (u • D.θ (t q)) (v • ψ q)) (∑ d ∈ P.support with min_gap_nnreal 𝔲 (mapDomain Prod.fst d) = f,
      C (P.coeff d) * (∏ i, .X (.inl (j (mapDomain Prod.fst d) i))) * rename Sum.inr (monomial (mapDomain Prod.snd d) 1)) =
      u ^ e * v ^ n * monomial_to_poly (co M (t q)) δ * ∑ d ∈ P.support with min_gap_nnreal 𝔲 (mapDomain Prod.fst d) = f,
        P.coeff d * monomial_to_poly (top_level_sigma_equals_base (co M (t q)) (ψ q)) d := fun q u v => by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d w => ?_
    have : ∏ i, D.θ (t q) (j (mapDomain Prod.fst d) i) = monomial_to_poly (co M (t q)) (mapDomain Prod.fst d) * monomial_to_poly (co M (t q)) δ := by
      rw [← theta_series_lie_algebra.C.S_multiplicative, hj _ (Finset.mem_image_of_mem _ w), theta_series_lie_algebra.C.monomial_eval_finset_sum]; rfl
    rw [map_mul, map_mul, eval_C, map_prod, eval_rename, eval_monomial_symmetric_algebra_coefficients, Sum.elim_comp_inr, theta_series_lie_algebra.C.monomial_eval_smul, map_domain_degree_preserved,
      mv_poly_monomial_degree_bound hP (Finset.mem_filter.1 w).1, monomial_factorization_pairwise]
    simp only [eval_X, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const, this]
    ring
  refine (mul_eq_zero.1 ((e1 p u v).symm.trans (h _ (over_sum_closed fun d _ => ((over_C (o d)).mul (over_prod_closed fun _ _ => over_X _ _)).mul
    (over_preserved_by_rename (monomial_over_subfield K _) _)) fun q w u v _ _ => (e1 q u v).trans (mul_eq_zero_of_right _ (theta_series_lie_algebra.C.homogeneous_multivariate_integer_lift _ _ _ (fun S => ?_) f auxiliary_complex_matrix_G_result))))).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ v0)) (theta_series_lie_algebra.C.monomial_eval_ne_zero_iff.2 n0))
  have m := (ht q (s w)).1
  obtain ⟨q', w', e1, e2⟩ := st q w _ ((theta_series_lie_algebra.C.orbit_under_symmetric_subspace a.l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
  refine .trans ?_ ((eval_as_sum_monomials _ _).symm.trans (z q' w'))
  beta_reduce
  rw [e1, e2]
  exact Finset.sum_congr rfl fun d _ => by
    rw [monomial_factorization_pairwise, monomial_factorization_pairwise, theta_series_lie_algebra.C.weight_function_shift_multiplicative a.l a.b.hB1 m (theta_series_lie_algebra.C.symm_from_span_membership D.symm S.toAdd.2), mul_assoc, mul_assoc (matrix_quadratic_form_bounds.ex _), mul_comm (_ * _)]; rfl

theorem linear_combination_of_evaluations (x : full_theorem_hypotheses) {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) {δ : gl_int D.n} (d : δ ∈ D.tag_of 1) :
    ∃ G : κ → MvPolynomial κ ℂ, (∀ j, (G j).IsHomogeneous 1) ∧ ∀ y ∈ D.X, valid_params_probabilistic_independence_bounds (θ y) fun j => eval (θ (multiplicative_action_instance δ y)) (G j) := by
  obtain ⟨k, -, triple_y_one_one_y_inv⟩ := b.full
  choose G g1 g2 using fun j => (triple_y_one_one_y_inv 1 _).1 (((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.chart_existence_implies_algebra_closure x.cone x.chart_data_nonempty x.lv D).2.2 _ _ _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property x.lv (inv_mem d))).2.1 M
    ((triple_y_one_one_y_inv 1 fun y => θ y j).2 ⟨.X j, isHomogeneous_X ℂ j, fun _ _ => (eval_X j).symm⟩))
  exact ⟨G, g1, fun y u => ⟨_, inv_ne_zero (pow_ne_zero (k * 1) (((good_tuple_structure_polynomial_representation_and_determinant_solvers.rational_num_bound x.lv x.cone x.congruence_lift_step D).2 _ le_rfl).nonvanishing_of_jacobian ⟨_, inv_mem d⟩
    (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset x.lv d u))), funext fun j => by rw [← g2 j _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset x.lv d u), matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, good_tuple_structure_polynomial_representation_and_determinant_solvers.action_inv_right]; exact div_eq_inv_mul _ _⟩⟩
theorem mono (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {𝒯} (b : theta_series_lie_algebra.main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) {γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)} (h : theta_series_lie_algebra.fixes_low_vectors γ) :
    ∃ (c : Fin D.n → ℂ) (ι : Fin D.n → Fin D.n), ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (D.θ T) fun i => c i * D.θ (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T) (ι i) := by
  obtain ⟨N, hN⟩ := theta_series_lie_algebra.C.exists_uniform_degree D
  obtain ⟨e, e0, m⟩ := b.mono
  obtain ⟨π, ζ, h1, h2, h3⟩ := m γ h
  choose ι hι using D.perm (π none)
  refine ⟨fun i => (monomial_to_poly ζ (D.α i))⁻¹, ι, fun T hT => ?_⟩
  obtain ⟨s, -, hs⟩ := h3 T hT
  refine ⟨s ^ N, pow_ne_zero _ fun z => complement_level_set_sup b (theta_series_lie_algebra.group_action_preserves_subset a.G a.l h hT) (funext fun i => by
    simpa [z] using hs (i.1, (π i.1).symm i.2)), funext fun i => ?_⟩
  rw [inv_mul_eq_iff_eq_mul₀ (theta_series_lie_algebra.C.monomial_eval_ne_zero_iff.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
  change monomial_to_poly _ _ = _ * (_ * monomial_to_poly _ _)
  rw [hι, theta_series_lie_algebra.C.monomial_eval_map_domain, ← hN i, ← theta_series_lie_algebra.C.monomial_eval_smul, ← theta_series_lie_algebra.C.monomial_eval_mul_symmetric_algebra_coefficients]
  congr 1
  funext k
  rw [← h2 k.1]
  exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)

theorem combined_triangulation_field_degree_condition (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) : rank_comparison_and_fiber_condition := fun g => theta_series_lie_algebra.chain_threshold_structure.mono (a.b.base_data_prop g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.exists_reduction_family_2 g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := theta_series_lie_algebra.C.exists_uniform_degree D
  have mm : ∀ {γ δ}, theta_series_lie_algebra.fixes_low_vectors γ → δ ∈ B.D.tag_of 3 → ∀ p ∈ B.X r, map_submodule_by_linear γ δ p ∈ B.X r := fun u v p h =>
    ⟨theta_series_lie_algebra.group_action_preserves_subset a.G a.l u h.1, good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset x.lv v h.2⟩
  have fwd : ∀ {γ δ}, theta_series_lie_algebra.fixes_low_vectors γ → δ ∈ B.D.tag_of 3 → ∀ f ∈ theta_specialization (augmented_filter_structure.slice_by_index D.θ θ), ∃ f' ∈ theta_specialization (augmented_filter_structure.slice_by_index D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (map_submodule_by_linear γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a graded_alg_hom_iterated D u
    obtain ⟨G, g1, g2⟩ := linear_combination_of_evaluations x b (good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one x.lv (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (trivial_parameters hP (pairwise_product_proportional_integrality_embedding_bounded (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((eval_bind_eval _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, top_level_sigma_equals_base, mul_assoc]
    exact congrArg _ ((eval_rename_row_scaling (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(slice_by_index _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨epsilon_ratio_multiplicative (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => monomial_over_subfield K _) (over_X K)
      (fun p w => ⟨⟨complement_level_set_sup graded_alg_hom_iterated w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, nonvanishing_scaled_variable _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      hensel_lemma_style a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((membership_in_transformed_set_iff a D.symm ((tendsto_pow_zero_of_eps.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (theta_series_lie_algebra.units_inv a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (inverse_cancels a (theta_series_lie_algebra.units_inv a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (theta_series_lie_algebra.units_inv a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), inverse_cancels a u δ h.1]⟩⟩⟩
  · simp only [eval_monomial_symmetric_algebra_coefficients, one_mul]
    exact theta_series_lie_algebra.C.weighted_degree_preservation hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := tendsto_pow_zero_of_eps.1 h
    obtain ⟨u1, double_submodule_via_product⟩ := (membership_in_transformed_set_iff a D.symm (s w)).1 u
    exact h z ⟨u1.1, double_submodule_via_product ▸ (s w).2⟩ fun f y e => (theta_series_lie_algebra.relation_at_zero y (pairwise_product_proportional_integrality_embedding_bounded ((D.sep _ (s w).1 _ u1.1).2 (theta_series_lie_algebra.element_in_closure _ u1))
      ⟨1, one_ne_zero, by rw [double_submodule_via_product, one_smul]⟩)).2 (e p w)
  · have e1 : theta_series_lie_algebra.rank_in_subset K (augmented_filter_structure.slice_by_index D.θ θ p) = _ := dimension_of_sum_pair a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : theta_series_lie_algebra.rank_in_subset K (augmented_filter_structure.slice_by_index (co M) θ p) = _ := dimension_of_sum_pair a.k.hRK (complement_level_set_sup graded_alg_hom_iterated w.1) (b.model.ne _ w.2)
    obtain ⟨q_bracket_bound, pm_identity, -, four_arg_typed_product⟩ := ((a.b.transc_rank_props g r M c 𝒮 hg 𝔲 D).2.1 (pair_action_identity K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left q_bracket_bound _, Nat.add_le_add_left pm_identity _, fun s => congrArg _ (four_arg_typed_product fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact homogeneous_vanishing_transfer_polynomial_evaluation_and_transfer_bounds (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((membership_in_transformed_set_iff a D.symm w).2 ⟨u, rfl⟩)) rfl
      (univariate_slice_nonzero (complement_level_set_sup graded_alg_hom_iterated u.1) (b.model.ne _ w.2)) hP o
end automorphic_transfer_framework.M
