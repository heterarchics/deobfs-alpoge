import Proofs.minimal_hull_decomposition
import Proofs.weighted_separating_set

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (bounded_field_degree)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level shift_le_out)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {ι : Type} [Fintype ι] {u : vec_2 D.n ℝ → ι → ℂ} {k : ℕ}

theorem d_plus_two_pow_le_d_plus_one_pow {K d} {x : ι → ℂ} (h : compatible_data K d x) (e : ℕ) : (d + 2) ^ e ≤ (d + 1) ^ (2 * e) := by
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨w, c, -⟩ := b (RingEquiv.refl ℂ) fun _ _ => rfl
  have := (Finset.card_pos.2 ⟨w, c⟩).trans_le a
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) e
theorem conj_map_sylvester {K d} {x y : ι → ℂ} (h : compatible_data K d x) (h' : compatible_data K d y) : compatible_data K (d * d) fun p : ι × ι => x p.1 * y p.2 := by
  classical
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨R, a', b'⟩ := h'
  refine ⟨(Q ×ˢ R).image fun w p => w.1 p.1 * w.2 p.2, Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
    (Nat.mul_le_mul a a')), fun σ f => ?_⟩
  obtain ⟨_, c, s, s0, rfl⟩ := b σ f
  obtain ⟨_, c', t, t0, rfl⟩ := b' σ f
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product c c'), s * t, mul_ne_zero s0 t0, funext fun p => by
    simp [mul_mul_mul_comm]⟩
variable (v : p_adic_data_structure)
include v
omit [Fintype ι] in
theorem equiv_under_embedding {E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : is_product_embedding e) {Δ} (g : subgroup_pairing_condition e Γ Γ Δ) (c : separated_family_structure D Γ k u) :
    separated_family_structure E Δ k (slice_by_index e u u) := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ product_height E from left_inclusion_preserves_class h v.ch (c.product_height p.1).1) (right_inclusion_preserves_class h v.ch (c.product_height p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := sumElimReindex_surjective e z <;>
    obtain ⟨a, b⟩ := (product_domain_iff h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [action_pair_decompose, tensor_product_evaluation_formula, integer_cast_bound_at_level, unit_pair_map_cast, product_map_multiplicative h v.ch a b]
    exact (congrArg₂ _ ((c.product_height p.1).2 α i x a) ((c.product_height p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c.ne y b)
    exact mul_ne_zero p q ((tensor_product_evaluation_formula u u (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := sumElimReindex_surjective e z'
    obtain ⟨a', b'⟩ := (product_domain_iff h x' y').1 a'
    have o : ∀ i j, u x' i * u y' j = s * (u x i * u y j) := fun i j => by simpa only [tensor_product_evaluation_formula, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (relation_from_cross_product (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c.sep y b y' b' (relation_from_cross_product (c.ne y b) (c.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u y i * o i₀ j - u y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (action_pair_decompose _ _ _ _).symm⟩
theorem lift_map_ring_equiv_compat (fiber_norm_scaling : m_def_14) (ms : prop_diophantine_approximation_bound) (product_at_index_definition : evaluation_range_property) {S : zeta_measure_structure} (cast_to_complex : trivial_spectrum S) (ar : galois_scheme_definitions D.L D.y₀ Γ) (c : separated_family_structure D Γ k u)
    (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ x ∈ D.X, ∀ φ, morphism_compatibility_almost_complex_lattice_automorphic D.L D.L (D.minimal_sub_object x) φ → map_to_real_x φ *ᵥ x ∈ D.X → compatible_data s d (u x) →
      compatible_data s d (u (map_to_real_x φ *ᵥ x)) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 2) ^ e ∧ ∀ a, cast_vec_int_to_rat a ∈ D.minimal_sub_object x → ∃ b, (N : ℚ) • φ *ᵥ cast_vec_int_to_rat a = cast_vec_int_to_rat b := by
  obtain ⟨E, e, h⟩ := prime_span_is_prime D D
  obtain ⟨Δ, g, b⟩ := product_extension_exists h v ar ar
  obtain ⟨m, ga⟩ := p_adic_main_theorem v fiber_norm_scaling b (equiv_under_embedding v h g c) ms cast_to_complex s
  obtain ⟨l, product_at_index_definition⟩ := product_at_index_definition D D E e h
  obtain ⟨r, hr⟩ := integral_lift_result.polynomial_nat_bounded_by_power (((Polynomial.X * Polynomial.X + 2) ^ m + 2) ^ l)
  refine ⟨r, fun d x i φ p j q q' => ?_⟩
  have z := (product_domain_iff h _ _).2 ⟨i, j⟩
  obtain ⟨γ, o, t⟩ := ga (d * d) _ z ((funext (tensor_product_evaluation_formula u u)).symm ▸ conj_map_sylvester q q')
  rw [equivariance_of_module_map v (congruent_implies_filtration_one v.lv (b.1 γ o)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (g γ).1 o
  have matrix_right_inverse : E.minimal_sub_object (vec_concat e x (map_to_real_x φ *ᵥ x)) ≤ (D.minimal_sub_object x).map ((matrix_sum_linear_map ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := point_stabilizer_le_submodule ⟨z, by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, (L.projection_satisfies_relation i).2.1 a w a' w', (congrArg (vec_concat e _) (p a w a' w')).trans (product_adjoint_mul_compat h _ _ _ _).symm⟩,
    L.toR_mem_span_toR.2 fun ψ => ⟨_, L.toR_mem_span_toR.1 (L.projection_satisfies_relation i).2.2 ψ, (congrArg (vec_concat e _) (L.qlinear_map_matrix_vecMul_commute ψ φ x).symm).trans (linear_map_commutes_with_pairing ψ).symm⟩⟩
  have matrix_left_inverse : ∀ a b, int_vec_to_rat (pair_height_add e α β) *ᵥ vec_concat e a b = vec_concat e (int_vec_to_rat α *ᵥ a) (int_vec_to_rat β *ᵥ b) := fun a b => by rw [int_vec_to_rat, unit_pair_map_cast, block_diag_mul_vec]; rfl
  have unit_shift_lemma : ∀ (γ : gl_int D.n) a, int_vec_to_rat γ⁻¹ *ᵥ int_vec_to_rat γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  have pair_four_eq_neg_2 : ∀ b, probability_x e 0 b ∈ (E.minimal_sub_object (vec_concat e x (map_to_real_x φ *ᵥ x))).map (int_vec_to_rat (pair_height_add e α β)).mulVecLin → b = 0 := fun b ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ => by
    obtain ⟨a, -, rfl⟩ := matrix_right_inverse w_of_EE_identity
    obtain ⟨one_le_y_x, y2⟩ := (sum_embedding_injective _ _ _ _).1 ((matrix_left_inverse a (φ *ᵥ a)).symm.trans w_of_WEx_identity)
    rw [← y2, ← unit_shift_lemma α a, one_le_y_x, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, shift_two⟩ := product_at_index_definition _ _ t fun b w _ => pair_four_eq_neg_2 b w
  refine ⟨N, n0, n1.trans (by simpa using hr d), fun a w => ?_⟩
  obtain ⟨y, one_le_y_x⟩ := mem_proj_first_iff_exists.1 (point_stabilizer_le_submodule (first_component_preserves_property h (L.projection_satisfies_relation z)) w)
  obtain ⟨a', -, y2⟩ := matrix_right_inverse one_le_y_x
  obtain ⟨rfl, rfl⟩ : a' = cast_vec_int_to_rat a ∧ φ *ᵥ a' = y := (sum_embedding_injective _ _ _ _).1 y2
  obtain ⟨f, h_zero_set_cover⟩ := shift_two (α.1 *ᵥ a) (int_vec_to_rat β *ᵥ φ *ᵥ cast_vec_int_to_rat a) ⟨_, one_le_y_x, (matrix_left_inverse _ _).trans (congrArg (vec_concat e · _) (bounded_lattice_approximation.embedding_mul_vec _ a).symm)⟩
    fun b w => by simp [pair_four_eq_neg_2 b w, fixed_subfield_def]
  exact ⟨β⁻¹.1 *ᵥ f, by rw [bounded_lattice_approximation.embedding_mul_vec, ← h_zero_set_cover, mulVec_smul]; exact congrArg _ (unit_shift_lemma β _).symm⟩

theorem exists_with_subfield_closure (col_dot_symm : submodule_correspondence_property) (g : Γ ≤ D.tag_of 1) (c : separating_tuple D.L D.y₀ Γ) : ∃ u : vec_2 D.n ℝ → Fin c.r → ℂ, separated_family_structure D Γ c.k u ∧
    ∀ s d y, c.filtered_ring_structure_witt_verschiebung_filtration s d y ↔ y ∈ D.X ∧ bounded_field_degree (Subfield.closure (s : Set ℂ)) d (u y) := by
  obtain ⟨B, d1, d2, d3⟩ := col_dot_symm D
  refine ⟨fun y i => c.f i (B y), ⟨fun i => let ⟨a, b, t⟩ := (d3 Γ g _).1 _ (c.form i); ⟨membership_in_function_space v.nu a t, b⟩,
    fun y m z => (c.ne y _ (d1 y m)).elim fun i w => w (congrFun z i), fun x m y m' ⟨s, _, e⟩ =>
      (c.sep x _ y _ (d1 x m) (d1 y m') fun i j => ?_).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩, fun s d y => and_congr_right fun m =>
    exists_congr fun K => and_congr_right fun _ => and_congr_right fun _ => ⟨fun t i j => t _ (d1 y m) j i, fun t F f i j => ?_⟩⟩
  · rw [show c.f j (B y) = s * c.f j (B x) from congrFun e j, show c.f i (B y) = s * c.f i (B x) from congrFun e i]
    ring
  · obtain ⟨r, height_zero_real, e⟩ := d2 y F f
    rw [e Γ _ _ (c.form i), e Γ _ _ (c.form j), mul_div_mul_left _ _ (pow_ne_zero _ height_zero_real)]
    exact t j i
theorem good_parameters_existence (fiber_norm_scaling : m_def_14) (col_dot_symm : submodule_correspondence_property) (cr : existence_of_approximation_bounded_dependence_structure) (S : zeta_measure_structure) (ar : galois_scheme_definitions D.L D.y₀ Γ) : separation_with_field_bound D.L D.y₀ Γ := by
  have h := compatible_structure_canonical_family v ar
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨r, k, u, c, b⟩ := cr D Γ ar
    obtain ⟨B, -, d2, d3⟩ := col_dot_symm D
    choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.product_height i).1.1 (c.product_height i).2 (b i)
    have q : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → valid_params_probabilistic_independence_bounds (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
      ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
    have n : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
      e ▸ smul_ne_zero s0 (c.ne y t.1)
    exact ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (n y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (relation_trans_bounded_dependence_structure (q x F t)
      (relation_trans_bounded_dependence_structure (relation_from_cross_product (n x F t) (n y G t') m) (frac_ring_poly_relation_is_symmetric (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩⟩
  · obtain ⟨u, a, b⟩ := exists_with_subfield_closure v col_dot_symm h.g1 c
    obtain ⟨s, t⟩ := ratio_of_theta_values_in_field v fiber_norm_scaling ar a S
    unfold dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3
    rw [h.e]
    exact ⟨s, fun T i d J j => have m := automorphic_forms.complex_factorization.filter_set_subset_of_base ((h.snd v).1 T i).1 j
      (t J m (Nat.le_zero.1 ((h.sd_bounded_by_dim v i j).trans_eq d))).imp fun d w => (b s d J).2 ⟨m, w⟩⟩
omit v in
theorem is_least {y} (m : y ∈ D.X) : IsLeast {U | admissible_tree_pullback_submodule D.L U y} (D.minimal_sub_object y) := ⟨(L.projection_satisfies_relation m).2, fun _ a => point_stabilizer_le_submodule ⟨m, a⟩⟩

theorem all (fb : pushout_property) (sc : finite_irreducible_components_conjecture) (matrix_map_subtype : function_growth_property) (fiber_norm_scaling : m_def_14) (col_dot_symm : submodule_correspondence_property) (product_at_index_definition : evaluation_range_property) (ms : prop_diophantine_approximation_bound) (cr : existence_of_approximation_bounded_dependence_structure) (dg : cocycle_vanishing) (c2 : group_action_zero_set_transfer)
    (quarter_min : bounded_intersection_zero_set) (zp : main_subgroup_property) (cast_to_complex : ∃ S, trivial_spectrum S) : main_theorem_almost_complex_lattice_automorphic := fun n L J Γ m ar => by
  obtain ⟨S, cast_to_complex⟩ := cast_to_complex
  have h := compatible_structure_canonical_family v (D := ⟨n, L, J, m⟩) ar
  refine ⟨(reflexive_relation_implies_property v zp h).1, (reflexive_relation_implies_property v zp h).2, domain_implies_target v zp h, uniform_bounded_ratio_finite v zp fb sc matrix_map_subtype fiber_norm_scaling col_dot_symm dg c2 quarter_min S h.ar, good_parameters_existence v fiber_norm_scaling col_dot_symm cr S h.ar,
    fun c s => ?_, fun c s => ?_⟩ <;> obtain ⟨u, a, b⟩ := exists_with_subfield_closure v col_dot_symm h.g1 c
  · obtain ⟨e, t⟩ := p_adic_main_theorem v fiber_norm_scaling h.ar a ms cast_to_complex s
    refine ⟨2 * e, fun d y w => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    have q := conjugate_subalgebra_exists (a.ne y i) j
    obtain ⟨γ, g, o⟩ := t d y i q
    have z := group_action_preserves_subset v.lv (h.g1 g) i
    obtain ⟨⟨l1, choice_q_H_pi_bound⟩, m_divisible_by_three⟩ := h.orbit_is_least_element v z
    refine ⟨γ, g, _, is_least z, integral_lift_result.mono o (d_plus_two_pow_le_d_plus_one_pow q e), (congrFun (congrFun (y0_map_eq_fun_comp (D := ⟨n, L, J, m⟩)) _) _).symm ▸
      ⟨⟨l1, (congrArg (· ∈ _) (action_inv_right γ y)).mp (h.action_preserves_membership ((h.snd v).1 _ l1).1 (inv_mem g) choice_q_H_pi_bound)⟩, fun T w =>
        m_divisible_by_three ⟨w.1, h.action_preserves_membership ((h.snd v).1 T w.1).1 g w.2⟩⟩⟩
  · obtain ⟨e, t⟩ := lift_map_ring_equiv_compat v fiber_norm_scaling ms product_at_index_definition cast_to_complex h.ar a s
    refine ⟨2 * e, fun d y U φ l p w w' => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    obtain ⟨i', j'⟩ := (b s d _).1 w'
    obtain rfl := l.unique (is_least i)
    exact (t d y i φ p i' (conjugate_subalgebra_exists (a.ne y i) j) (conjugate_subalgebra_exists (a.ne _ i') j')).imp fun N o =>
      ⟨o.1, o.2.1.trans (d_plus_two_pow_le_d_plus_one_pow (conjugate_subalgebra_exists (a.ne y i) j) e), o.2.2⟩

end almost_complex_lattice_automorphic.derivation_basis_structure
