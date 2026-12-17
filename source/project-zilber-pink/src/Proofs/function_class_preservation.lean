import Proofs.block_diagonal_reindex
import Proofs.homogeneous_bilinear_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open Matrix almost_complex_lattice_automorphic.L MvPolynomial
open matrix_quadratic_form_bounds.F (theta_specialization)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : is_product_embedding e) (ch : N.arc_relation_property) {f : vec_2 E.n ℝ → ℂ}
  {x : vec_2 D.n ℝ} {x' : vec_2 D'.n ℝ}

theorem tensor_product_evaluation_formula {κ κ' : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (θ' : vec_2 D'.n ℝ → κ' → ℂ) (p : κ × κ') :
    slice_by_index e θ θ' (vec_concat e x x') p = θ x p.1 * θ' x' p.2 := by rw [slice_by_index, sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime]
theorem scalar_mult_eval_in_domain {κ : Type} {s : vec_2 E.n ℝ → κ → ℂ} (m : ∀ i, (fun z => s z i) ∈ E.tempered_analytic_functions) (P : MvPolynomial κ ℂ) :
    (fun z => eval (s z) P) ∈ E.tempered_analytic_functions := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition E).algebraMap_mem a
  | add p q a b => simp only [map_add]; exact (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition E).add_mem a b
  | mul_X p i a => simp only [map_mul, eval_X]; exact (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition E).mul_mem a (m i)
theorem pull {F : data_bundle_almost_complex_lattice_automorphic} (j : Fin F.n → Fin E.n) (k : ∀ z ∈ E.X, (fun i => z (j i)) ∈ F.X ∧
    F.co F.y₀ (fun i => z (j i)) = fun i => E.co E.y₀ z (j i)) {g : vec_2 F.n ℝ → ℂ} (m : g ∈ F.tempered_analytic_functions) :
    (fun z : vec_2 E.n ℝ => g fun i => z (j i)) ∈ E.tempered_analytic_functions := by
  obtain ⟨⟨φ, d, q⟩, C, w, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ i => ξ (j i), d.comp (differentiable_pi.2 fun i => differentiable_apply (j i)).differentiableOn ?_,
    fun z b => (q _ (k z b).1).trans (congrArg φ (k z b).2)⟩, |C|, w, fun z b => (c _ (k z b).1).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (add_le_add le_rfl
        ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => norm_le_pi_norm z (j i))) w)
      (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) w) (abs_nonneg C))⟩
  rintro _ ⟨z, b, rfl⟩
  exact ⟨_, (k z b).1, (k z b).2⟩
include h
theorem grow_function {C : ℝ} {k : ℕ} (c : ∀ y ∈ E.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    ‖f (vec_concat e x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (c _ ((product_domain_iff h x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (one_plus_norm_pairing_bound x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
include ch
theorem left_inclusion_preserves_class {g : vec_2 D.n ℝ → ℂ} (m : g ∈ D.tempered_analytic_functions) : (fun z : vec_2 E.n ℝ => g fun i => z (e (.inl i))) ∈ E.tempered_analytic_functions :=
  pull (fun i => e (.inl i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := sumElimReindex_surjective e z
    have := (product_domain_iff h u v).1 b
    rw [product_map_co_with_basepoint h ch this.1 this.2, sumElimReindex_inl_recovers_x, sumElimReindex_inl_recovers_x]
    exact ⟨this.1, rfl⟩) m
theorem right_inclusion_preserves_class {g : vec_2 D'.n ℝ → ℂ} (m : g ∈ D'.tempered_analytic_functions) : (fun z : vec_2 E.n ℝ => g fun i => z (e (.inr i))) ∈ E.tempered_analytic_functions :=
  pull (fun i => e (.inr i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := sumElimReindex_surjective e z
    have := (product_domain_iff h u v).1 b
    rw [product_map_co_with_basepoint h ch this.1 this.2, sumElimReindex_inr_recovers_xprime, sumElimReindex_inr_recovers_xprime]
    exact ⟨this.2, rfl⟩) m
theorem partial_fix_preserves_space_D (m : f ∈ E.tempered_analytic_functions) (b' : x' ∈ D'.X) : (fun x => f (vec_concat e x x')) ∈ D.tempered_analytic_functions := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => vec_concat e ξ (D'.co D'.y₀ x'), d.comp (pairing_is_differentiable.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (q _ ((product_domain_iff h x x').2 ⟨b, b'⟩)).trans (congrArg φ (product_map_co_with_basepoint h ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (grow_function h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨vec_concat e x x', (product_domain_iff h x x').2 ⟨b, b'⟩, product_map_co_with_basepoint h ch b b'⟩
theorem partial_fix_preserves_space_Dprime (m : f ∈ E.tempered_analytic_functions) (b : x ∈ D.X) : (fun x' => f (vec_concat e x x')) ∈ D'.tempered_analytic_functions := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => vec_concat e (D.co D.y₀ x) ξ, d.comp (pairing_is_differentiable.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (q _ ((product_domain_iff h x x').2 ⟨b, b'⟩)).trans (congrArg φ (product_map_co_with_basepoint h ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (grow_function h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨vec_concat e x x', (product_domain_iff h x x').2 ⟨b, b'⟩, product_map_co_with_basepoint h ch b b'⟩
variable (lv : F.theta_abelian_variety_heights) {M k : ℕ} (h3 : 3 ∣ M) (m : E.symplectic_change_of_basis M k f)
include lv h3 m
theorem transform_under_sections {γ δ} (g : γ ∈ D.tag_of M) (g' : δ ∈ D'.tag_of M) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (vec_concat e (multiplicative_action_instance γ x) (multiplicative_action_instance δ x')) = (D.twisted_determinant (gl_int_to_matrix_R ℂ γ) x * D'.twisted_determinant (gl_int_to_matrix_R ℂ δ) x') ^ k * f (vec_concat e x x') := by
  rw [← action_pair_decompose, ← product_map_multiplicative h ch b b', ← unit_pair_map_cast]
  exact m.2 _ ((mem_special_subset_iff_pair h lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((product_domain_iff h x x').2 ⟨b, b'⟩)
theorem fiberwise_class_left (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (b' : x' ∈ D'.X) : D.symplectic_change_of_basis M k fun x => f (vec_concat e x x') :=
  ⟨partial_fix_preserves_space_D h ch m.1 b', fun γ g x b => by
    have := transform_under_sections h ch lv h3 m g (one_mem _) b b'
    rwa [bounded_lattice_approximation.gl_rep_one, gl_int_to_matrix_R_one, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn b', mul_one] at this⟩
theorem fiberwise_class_right (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (b : x ∈ D.X) : D'.symplectic_change_of_basis M k fun x' => f (vec_concat e x x') :=
  ⟨partial_fix_preserves_space_Dprime h ch m.1 b, fun γ g x' b' => by
    have := transform_under_sections h ch lv h3 m (one_mem _) g b b'
    rwa [bounded_lattice_approximation.gl_rep_one, gl_int_to_matrix_R_one, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn b, one_mul] at this⟩
omit h ch lv h3 m

theorem main_result_function_class_preservation_and_block_diagonal_maps (ch : N.arc_relation_property) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lv : F.theta_abelian_variety_heights) (base : divisibility_base_property) (weight_ker_subgroup : approximate_eigenvector_condition) : direct_sum_preserves_base_change := by
  intro D D' E e h M κ κ' _ _ θ 𝒯 θ' hl_bound m0 ad_J_is_idempotent_cubed B B' W
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 ad_J_is_idempotent_cubed
    obtain ⟨T, hT, rfl⟩ := (weight_ker_subgroup E M _ Θ 𝒮 m0 ad_J_is_idempotent_cubed A W).2 cl
    obtain ⟨k, kappa_injective, triple_y_one_one_y_inv⟩ := B.full
    obtain ⟨k', n_drop_first_var, finite_step_range⟩ := B'.full
    obtain ⟨l, -, lift_to_zmod_p_pow⟩ := A.full
    have key : ∀ F ∈ T, ∀ p : κ × κ', ∃ G ∈ theta_specialization (slice_by_index e θ θ'), ∀ x ∈ D.X, ∀ x' ∈ D'.X, (F (vec_concat e x x') = 0 → G (vec_concat e x x') = 0) ∧
        (θ x p.1 ≠ 0 → θ' x' p.2 ≠ 0 → G (vec_concat e x x') = 0 → F (vec_concat e x x') = 0) := fun F hF p => by
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have theta_specialization : E.symplectic_change_of_basis M (l * (j * (k * k'))) fun u => eval (Θ u) (P ^ (k * k')) := (lift_to_zmod_p_pow _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩
      have f1 := theta_specialization
      have f2 := theta_specialization
      rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
      rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
      obtain ⟨N, Q, R, ho, q⟩ := solution_constraints.interpolation_on_finset D.X D'.X θ θ' (fun p q => eval (Θ (vec_concat e p q)) (P ^ (k * k'))) (l * j * k') (l * j * k)
        (fun q hq => (triple_y_one_one_y_inv _ _).1 (fiberwise_class_left h ch lv ad_J_is_idempotent_cubed f1 cn hq))
        fun p hp => (finite_step_range _ _).1 (fiberwise_class_right h ch lv ad_J_is_idempotent_cubed f2 cn hp)
      refine ⟨_, ⟨l * j * k' + l * j * k, ∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i),
        IsHomogeneous.sum _ _ _ fun i _ => (ho i).1.rename_isHomogeneous.mul (ho i).2.rename_isHomogeneous,
        fun _ => trivial, rfl⟩, fun x b x' b' => ?_⟩
      have : eval (slice_by_index e θ θ' (vec_concat e x x')) (∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i)) =
          θ' x' p.2 ^ (l * j * k') * θ x p.1 ^ (l * j * k) * eval (Θ (vec_concat e x x')) P ^ (k * k') := by
        rw [← map_pow, show eval (Θ (vec_concat e x x')) (P ^ (k * k')) = _ from q x b x' b', map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, eval_rename, eval_rename, show (slice_by_index e θ θ' (vec_concat e x x') ∘ fun a => (a, p.2)) = θ' x' p.2 • θ x from
          funext fun a => (tensor_product_evaluation_formula θ θ' _).trans (mul_comm _ _), show (slice_by_index e θ θ' (vec_concat e x x') ∘ fun a => (p.1, a)) = θ x p.1 • θ' x' from
          funext fun a => tensor_product_evaluation_formula θ θ' _, solution_constraints.hom_preserves_smul (ho i).1, solution_constraints.hom_preserves_smul (ho i).2]
        ring
      simp only [this]
      exact ⟨fun z => by rw [z, zero_pow (mul_pos kappa_injective n_drop_first_var).ne', mul_zero], fun u v z =>
        eq_zero_of_pow_eq_zero ((mul_eq_zero.1 z).resolve_left (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)))⟩
    choose! G hG gb_result using key
    refine ⟨{g | ∃ F ∈ T, ∃ p, g = G F p}, by rintro _ ⟨F, a, p, rfl⟩; exact hG F a p, Set.ext fun z => and_congr_right fun b => ?_⟩
    obtain ⟨x, x', rfl⟩ := sumElimReindex_surjective e z
    obtain ⟨c, c'⟩ := (product_domain_iff h x x').1 b
    refine ⟨by rintro t _ ⟨F, a, p, rfl⟩; exact (gb_result F a p x c x' c').1 (t F a), fun t F a => ?_⟩
    obtain ⟨i, u⟩ := Function.ne_iff.1 (B.model.ne x c)
    obtain ⟨i', u'⟩ := Function.ne_iff.1 (B'.model.ne x' c')
    exact (gb_result F a (i, i') x c x' c').2 u u' (t _ ⟨F, a, _, rfl⟩)
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F a => ?_, rfl⟩, Set.Subset.antisymm ?_ (bounded_lattice_approximation.subset_of_saturation _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT a
      refine scalar_mult_eval_in_domain (s := slice_by_index e θ θ') (fun p => ?_) P
      have u := left_inclusion_preserves_class h ch (B.jet_implies p.1)
      have v := right_inclusion_preserves_class h ch (B'.jet_implies p.2)
      exact matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition E).mul_mem (x := fun z => θ (fun i => z (e (.inl i))) p.1)
        (y := fun z => θ' (fun i => z (e (.inr i))) p.2) u v) fun _ _ => rfl
    · rintro _ ⟨γ, g, z, ⟨b, t⟩, rfl⟩
      obtain ⟨α, a, β, a', rfl⟩ := (mem_special_subset_iff_pair h lv ad_J_is_idempotent_cubed γ).1 g
      obtain ⟨x, x', rfl⟩ := sumElimReindex_surjective e z
      obtain ⟨c, c'⟩ := (product_domain_iff h x x').1 b
      have d := bounded_lattice_approximation.action_preserves_parabolic (((lv D M).1 α).1 a).1 c
      have d' := bounded_lattice_approximation.action_preserves_parabolic (((lv D' M).1 β).1 a').1 c'
      obtain ⟨s, -, hs⟩ := (B.sep x c _ d).2 ⟨α, a, rfl⟩
      obtain ⟨s', -, hs'⟩ := (B'.sep x' c' _ d').2 ⟨β, a', rfl⟩
      rw [action_pair_decompose]
      refine ⟨(product_domain_iff h _ _).2 ⟨d, d'⟩, fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have : slice_by_index e θ θ' (vec_concat e (multiplicative_action_instance α x) (multiplicative_action_instance β x')) = (s * s') • slice_by_index e θ θ' (vec_concat e x x') := funext fun p => by
        rw [Pi.smul_apply, tensor_product_evaluation_formula, tensor_product_evaluation_formula, hs, hs']
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp only [this, solution_constraints.hom_preserves_smul hP]
      exact mul_eq_zero_of_right _ (t _ hF)

end almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
