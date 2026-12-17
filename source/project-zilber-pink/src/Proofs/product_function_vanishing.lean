import Proofs.evaluation_adjoin_invariance
import Proofs.mat_intertwining_invariance
import Proofs.homogeneous_vanishing_lattice
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.B
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex MvPolynomial almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.existence_large_set (product_sum_eval aeval_scaled_homogeneous_subring_filter_adjoin deriv_coefficient_vanishing)
open matrix_degree_bounded (multiplier_structure transpose_2 map_int_to_rat le_pow_base_bound)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)
variable {T : structure_equiv_lift} {D D' : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.galois_descent_data_approximation_admissibility} {m : T.main_structure_graded_algebra_evaluation_complex} {x x' : T.X} {g : T.G}
  {γ : gl_int D'.n} {d M N a : ℕ} {A : Subgroup T.G} {κ : Type}

def is_product_function (ξ : (Fin (a + 1) → κ) → ℂ) (θ : κ → ℂ) : Prop := ∃ s ≠ 0, ∀ I, ξ I = s * ∏ l, θ (I l)
theorem is_product_function.spectrum_ncard {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : is_product_function ξ θ) (i) : ξ (fun _ => i) ≠ 0 ↔ θ i ≠ 0 := by
  obtain ⟨s, n, e⟩ := h; simp [e, n]
theorem is_product_function.eq {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : is_product_function ξ θ) {i} (n : θ i ≠ 0) (I) : ξ I = ξ (fun _ => i) * ∏ l, θ (I l) / θ i := by
  obtain ⟨s, -, e⟩ := h
  rw [e, e, mul_assoc, ← Finset.prod_mul_distrib]; simp only [mul_div_cancel₀ _ n]
theorem ev_product_implies_relation {e : m.κ ≃ (Fin (a + 1) → κ)} {θ : κ → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) :
    is_product_function (fun I => T.ev x (m.z (e.symm I))) θ :=
  h.imp fun _ q => ⟨fun z => let ⟨i, n⟩ := m.zeta_one_nonzero x; n (by rw [q, z, zero_mul]), fun I => (q _).trans (by rw [e.apply_symm_apply])⟩
theorem pr_maps_to_D_X (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem equivariant_evaluation_under_action (h : α * o.mat g = map_int_to_rat γ.1 * α) (x : T.X) : scaled_y0 o α (g • x) = multiplicative_action_instance γ (scaled_y0 o α x) := (equiv_relation_under_group_action h x).trans (hom_group_action_equiv _ _)
theorem zero_product_on_domain_valuation_subgroup_factorization (le_H_plus_one_times_pi : F.gram_matrix_determinant) {ι : Type} (s : Finset ι) (f : ι → vec_2 D.n ℝ → ℂ) (h : ∀ i, f i ∈ symplectic_family_condition D) (z : ∀ y ∈ D.X, ∏ i ∈ s, f i y = 0) :
    ∃ i, ∀ y ∈ D.X, f i y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using z _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  | insert i s n ih =>
    exact ((transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.element_in_top_level D.y₀ ▸ (le_H_plus_one_times_pi D ⊤ _ (transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.top_contains_X matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)).2.2.2.2.2.2.2.1) _ _ (h i).1 (prod_mem fun i (_ : i ∈ s) => h i).1
      fun y k => by rw [← z y k, Finset.prod_insert n, Finset.prod_apply]).elim (⟨i, ·⟩) fun q => ih fun y k => by rw [← q y k, Finset.prod_apply]
theorem vanishing_on_dense_subset (field_special_element_in_closure : F.special_element_in_closure) (hx : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) {f} (h : f ∈ symplectic_family_condition D) (z : ∀ y, D.matrix_entrywise_bounded_analytic y → f y = 0) : ∀ y ∈ D.X, f y = 0 := fun y k =>
  isClosed_singleton.closure_subset_iff.2 (Set.forall_mem_image.2 fun _ q => z _ q.2) (((((hx D).2.1 f h.1).1 y k).mono fun _ q =>
    q.2.1).mem_closure_image ((field_special_element_in_closure D).2.2 ⊤ y ⟨k, fun _ _ _ _ => trivial, L.mem_real_span_top⟩))
variable (h : multiplier_structure D D' d α)
include h
theorem properties_conjunction (x : T.X) : scaled_y0 o α x ∈ D'.X := h.2.1.2 _ (pr_maps_to_D_X x)
theorem evaluation_surjective (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {y} (k : y ∈ D'.X) : ∃ x, scaled_y0 o α x = y := by
  obtain ⟨β, hb, -, b⟩ := scaled_hom_has_inverse h
  exact (o.im.1.ge (hb.2.1.2 y k)).imp fun x q => (congrArg (transpose_2 α) q).trans ((hom_composition_action α β y).symm.trans (by rw [b, hom_identity_action]))
theorem evaluation_fiber_scalar (q : scaled_y0 o α x = scaled_y0 o α x') : ∃ s : ℂˣ, x' = s • x := by
  obtain ⟨β, -, b, -⟩ := scaled_hom_has_inverse h
  exact (o.im.2 _ _).1 (by simpa only [scaled_y0, ← hom_composition_action, b, hom_identity_action] using congrArg (transpose_2 β) q)
theorem lift (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (k : γ ∈ D'.tag_of M) : ∃ g, α * o.mat g = map_int_to_rat γ.1 * α := by
  obtain ⟨β, hb, -, b⟩ := scaled_hom_has_inverse h
  exact ((o.inj.2 _).2 (mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 h (set_member_has_divisor k).choose_spec).choose_spec hb)).imp fun g q => by
    rw [q, ← Matrix.mul_assoc, b, Matrix.one_mul]
theorem gamma_injectivity {γ' : gl_int D'.n} (e : map_int_to_rat γ.1 * α = map_int_to_rat γ'.1 * α) : γ = γ' := by
  obtain ⟨β, -, -, b⟩ := scaled_hom_has_inverse h
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by simpa only [Matrix.mul_assoc, b, Matrix.mul_one] using congrArg (· * β) e))
theorem operator_membership_valuation_subgroup_factorization (p : 0 < N) (l : filtration_pair o α N A) : A ∈ T.Op :=
  let ⟨M, a, _, b⟩ := (transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.special_perm_commutes_with_product D D' α (scaled_hom_implies_lattice_hom h)).2 N p
  (o.op A).2 ⟨M, a, fun g γ k q => (l g).2 ((b γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩)⟩
theorem existence_with_ratio_condition (p : 0 < M) (t : 3 ∣ M) (is : Is o α C M m) {y} (k : y ∈ D'.X) (r : ∀ i j, C.θ M y i / C.θ M y j ∈ algebraic_closure_Q_in_C) :
    ∃ x, scaled_y0 o α x = y ∧ m.rational_point_def algebraic_closure_Q_in_C x := by
  obtain ⟨x, rfl⟩ := evaluation_surjective h o k
  obtain ⟨a, e, v, -⟩ := is.deriv_coefficient_vanishing
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne _ k)
  have n' := ((ev_product_implies_relation (v x)).spectrum_ncard j).2 n
  refine ⟨(Units.mk0 _ n')⁻¹ • x, homogeneous_in_weights _ _, e.symm.surjective.forall.2 fun I => ?_⟩
  rw [ev_smul_eq_mul_valuation_integral_closure_galois, (ev_product_implies_relation (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']
  exact prod_mem fun k _ => r _ _
theorem eigenvalue_decomposition_valuation_subgroup_factorization (dim_implies_structural_property : transfer_bounded_covering) (m : T.main_structure_graded_algebra_evaluation_complex) (p : 0 < M) (l : filtration_pair o α M A) : ∃ μ : T.X → ℂ, (∀ x, μ x ≠ 0) ∧ ∀ n,
    (∀ f ∈ T.span_implies A, T.cyclic_vector_property_cartan_subalgebra_spectral n f → ∃ G, D'.symplectic_change_of_basis M (T.k * n) G ∧ ∀ x, T.ev x f = μ x ^ n * G (scaled_y0 o α x)) ∧ ∀ G, D'.symplectic_change_of_basis M (T.k * n) G →
      ∀ Λ : ℂ →ₗ[algebraic_closure_Q_in_C] algebraic_closure_Q_in_C, ∃ f ∈ T.span_implies A, T.cyclic_vector_property_cartan_subalgebra_spectral n f ∧ ∀ x, m.rational_point_def algebraic_closure_Q_in_C x → T.ev x f = Λ (μ x ^ n * G (scaled_y0 o α x)) := by
  obtain ⟨β, hb, bound_iterated, -⟩ := scaled_hom_has_inverse h
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference, h_main_implication, -, commutator_prop_imp, h_exponential_bound, -⟩ := dim_implies_structural_property D D' d α h
  obtain ⟨-, -, -, -, -, h_mul_le_14, -⟩ := dim_implies_structural_property D' D d β hb
  obtain ⟨N, p', q⟩ := (o.op A).1 (operator_membership_valuation_subgroup_factorization h p l)
  choose τ e using fun x => (o.im.2 _ x).1 (o.sc _ (pr_maps_to_D_X x)).1
  have ev : ∀ {n f}, T.cyclic_vector_property_cartan_subalgebra_spectral n f → ∀ x, T.ev x f = (τ x).1 ^ n * T.ev (o.sec (o.pr x)) f := fun k x => (congrArg (T.ev · _) (e x)).trans (k _ _)
  have zc : ∀ {n} (γ : gl_int n), le_pow_base_bound (map_int_to_rat γ.1) = γ.1.map Int.cast := fun γ => Matrix.ext fun _ _ => Rat.cast_intCast _
  replace h_exponential_bound := fun g γ (k : γ ∈ D'.tag_of M) => h_exponential_bound (o.mat g) (map_int_to_rat γ.1) (scaled_hom_implies_lattice_hom ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec) (scaled_hom_implies_lattice_hom (set_member_has_divisor k).choose_spec)
  have mu : ∀ g, ∀ γ ∈ D'.tag_of M, α * o.mat g = map_int_to_rat γ.1 * α → ∀ x, τ x / j (o.pr x) ^ T.k =
      τ (g • x) / j (o.pr (g • x)) ^ T.k * D'.twisted_determinant (γ.1.map Int.cast) (scaled_y0 o α x) ^ T.k := fun g γ k r x => by
    obtain ⟨s, s1, s2⟩ := (o.sc _ (pr_maps_to_D_X x)).2 g
    have : (τ x)⁻¹ * (τ (g • x) * s) = 1 := unit_trivial_if_ev_invariant (m := m) (x := g • o.sec (o.pr x)) fun i => by
      rw [mul_smul, mul_smul, ← s1, ← o.eqv, ← e, ← T.mapped_G_satisfies_condition, ← eq_inv_smul_iff.2 (e x).symm]
    rw [inv_mul_eq_one.1 this, Units.val_mul, s2, ← zc, scaled_y0, eq_div_of_mul_eq (h_main_implication _ (pr_maps_to_D_X x)) (h_exponential_bound g γ k r _ (pr_maps_to_D_X x)), ← o.eqv]
    have := h_main_implication _ (pr_maps_to_D_X (o := o) (g • x))
    rw [div_pow, mul_pow]; field_simp
  have n0 : ∀ x, τ x / j (o.pr x) ^ T.k ≠ 0 := fun x => div_ne_zero (τ x).ne_zero (pow_ne_zero _ (h_main_implication _ (pr_maps_to_D_X x)))
  refine ⟨_, n0, fun n => ⟨fun f k dg => ?_, fun G k Λ => ?_⟩⟩
  · have e : ∀ x, T.ev x f = (τ x / j (o.pr x) ^ T.k) ^ n * (T.ev (o.sec (transpose_2 β (scaled_y0 o α x))) f * j (transpose_2 β (scaled_y0 o α x)) ^ (T.k * n)) := fun x => by
      have := h_main_implication _ (pr_maps_to_D_X (o := o) x)
      rw [scaled_y0, ← hom_composition_action, bound_iterated, hom_identity_action, ev dg x, div_pow, pow_mul]; field_simp
    refine ⟨_, ⟨h_mul_le_14 _ ((symplectic_family_condition D).mul_mem ((o.theta_specialization N n (fun y => T.ev (o.sec y) f) p').2 ⟨1, fun _ => 1, fun _ => f, fun _ =>
      ⟨dg, fun a γ s t => k a (q a γ s t)⟩, by simp⟩).1 ((symplectic_family_condition D).pow_mem delta_x_expansion_sum (T.k * n))), fun γ s y t => ?_⟩, e⟩
    obtain ⟨x, rfl⟩ := evaluation_surjective h o t
    obtain ⟨g, r⟩ := lift h o s
    refine mul_left_cancel₀ (pow_ne_zero n (n0 (g • x))) ?_
    rw [← equivariant_evaluation_under_action r, ← mul_assoc _ (_ ^ _), pow_mul (D'.twisted_determinant _ _), ← mul_pow, ← mu g γ s r]
    exact (e _).symm.trans ((evaluation_group_action_invariant_valuation_subgroup_factorization k ((l g).2 ⟨γ, s, r⟩) x).trans (e x))
  · obtain ⟨r, c, g, i_two_ge_one, inv_gamma_mul_eq_one⟩ := (o.theta_specialization N n _ p').1 ⟨(symplectic_family_condition D).mul_mem (commutator_prop_imp G k.1) ((symplectic_family_condition D).pow_mem delta_eq_difference (T.k * n)), fun γ s y t => by
      obtain ⟨g, r⟩ := (o.inj.2 _).2 (set_member_has_divisor s)
      obtain ⟨γ', s', r'⟩ := (l g).1 (q g γ s r)
      obtain ⟨x, rfl⟩ := o.im.1.ge t
      have a := h_exponential_bound g γ' s' r' _ t
      have b := k.2 γ' s' _ (properties_conjunction (o := o) h x)
      have c := h_main_implication _ (pr_maps_to_D_X (o := o) (g • x))
      rw [← equivariant_evaluation_under_action r', ← zc, scaled_y0, scaled_y0, eq_div_of_mul_eq (h_main_implication _ t) a] at b
      rw [← zc, ← hom_group_action_equiv, show map_int_to_rat γ.1 = o.mat g from r.symm, show transfer_structure_congruence.map_int_to_rat γ.1 = o.mat g from r.symm]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, ← o.eqv, b, div_pow, mul_pow, inv_pow]; field_simp⟩
    have e : ∀ x, (τ x / j (o.pr x) ^ T.k) ^ n * G (scaled_y0 o α x) = ∑ i, c i * T.ev x (g i) := fun x => by
      simp only [fun i => ev (i_two_ge_one i).1 x, mul_left_comm (c _), ← Finset.mul_sum, ← inv_gamma_mul_eq_one _ (pr_maps_to_D_X x), Pi.mul_apply, Pi.pow_apply,
        Pi.inv_apply, scaled_y0, pow_mul]; ring
    refine ⟨_, invariant_function_in_span e (fun a s x => ?_) Λ, vanishing_sum _ fun i => (i_two_ge_one i).1, fun x t => ?_⟩
    · obtain ⟨γ, s, r⟩ := (l a).1 s
      rw [equivariant_evaluation_under_action r, k.2 γ s _ (properties_conjunction h x), mu a γ s r x, mul_pow, pow_mul, mul_assoc]
    · rw [e, map_sum, map_sum, AddSubmonoidClass.coe_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, mul_comm (c i)]
      exact (mul_comm _ _).trans (congrArg Subtype.val (Λ.map_smul ⟨_, mem_algebraicClosure_iff.2 (ev_is_algebraic_dense_approximation_module_transfer t (g i))⟩ (c i))).symm
omit h
theorem main_result_assembly_valuation_subgroup_factorization (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (hx : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (dim_implies_structural_property : transfer_bounded_covering) : morphism_transfer_property := by
  classical
  rintro T D D' o α C M₀ m M w ⟨d, h⟩ p₀ t₀ is p t wt A l
  obtain ⟨μ, mu_is_nonzero, mu⟩ := eigenvalue_decomposition_valuation_subgroup_factorization h dim_implies_structural_property m p l
  let v : vec_2 D'.n ℝ → (Fin T.k → Fin (C.r M)) → ℂ := fun y I => ∏ i, C.θ M y (I i)
  have theta_specialization : ∀ I, D'.symplectic_change_of_basis M (T.k * w) (v · I) := fun I => mul_comm w _ ▸ (wt.2 _ _).2 ⟨_, hasDerivAt_product_scaled ℂ I, fun y _ => by simp [v]⟩
  have v0 : ∀ y ∈ D'.X, ∃ J, v y J ≠ 0 ∧ (D'.matrix_entrywise_bounded_analytic y → ∀ I, v y I / v y J ∈ algebraic_closure_Q_in_C) := fun y k =>
    let ⟨i, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne y k)
    ⟨fun _ => i, Finset.prod_ne_zero_iff.2 fun _ _ => n, fun c I => Finset.prod_div_distrib (G := ℂ) _ _ ▸
      prod_mem fun _ _ => transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result C p t c _ _⟩
  have scaling_factor_existence := fun y (c : D'.matrix_entrywise_bounded_analytic y) => existence_with_ratio_condition h p₀ t₀ is c.1 (transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result C p₀ t₀ c)
  obtain ⟨y₀, c₀⟩ : ∃ y, D'.matrix_entrywise_bounded_analytic y := by_contra fun n =>
    one_ne_zero (vanishing_on_dense_subset field_special_element_in_closure hx (one_mem (symplectic_family_condition D')) (fun y c => (n ⟨y, c⟩).elim) _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
  obtain ⟨x₀, rfl, r₀⟩ := scaling_factor_existence y₀ c₀
  obtain ⟨I₀, n₀, -⟩ := v0 _ c₀.1
  obtain ⟨Λ, n₁⟩ := Module.Projective.exists_dual_ne_zero algebraic_closure_Q_in_C (mul_ne_zero (pow_ne_zero w (mu_is_nonzero x₀)) n₀)
  choose b bound_iterated k_leq_R_bound card_le_two_pow_T using fun I => (mu w).2 _ (theta_specialization I) Λ
  choose G h_main_conjunction G2 using fun I => (mu w).1 _ (bound_iterated I) (k_leq_R_bound I)
  have par : ∀ I J, ∀ y ∈ D'.X, G I y * v y J - G J y * v y I = 0 := fun I J => vanishing_on_dense_subset field_special_element_in_closure hx
    (sub_mem ((symplectic_family_condition D').mul_mem (h_main_conjunction I).1 (theta_specialization J).1) ((symplectic_family_condition D').mul_mem (h_main_conjunction J).1 (theta_specialization I).1)) fun y c => by
      obtain ⟨x, rfl, r⟩ := scaling_factor_existence y c
      obtain ⟨K, n, q⟩ := v0 _ c.1
      have e : ∀ I, μ x ^ w * G I (scaled_y0 o α x) = v (scaled_y0 o α x) I / v (scaled_y0 o α x) K * Λ (μ x ^ w * v (scaled_y0 o α x) K) := fun I => by
        rw [← G2, card_le_two_pow_T I x r]
        refine (congrArg (fun s => (Λ s).1) ?_).trans (congrArg Subtype.val (Λ.map_smul ⟨_, q c I⟩ _))
        change _ = _ / _ * _
        field_simp
      refine mul_left_cancel₀ (pow_ne_zero w (mu_is_nonzero x)) ?_
      simp only [Pi.sub_apply, Pi.mul_apply, mul_sub, ← mul_assoc, e]; ring
  choose a ha using fun I => show ∃ a : _ → ℂ, ∀ y ∈ D'.X, a ⬝ᵥ v y = G I y by
    obtain ⟨P, k, e⟩ := (wt.2 _ _).1 (mul_comm w _ ▸ h_main_conjunction I)
    obtain ⟨ι, _, c, J, rfl⟩ := product_sum_eval k
    exact ⟨∑ i, Pi.single (J i) (c i), fun y q => by simp [e y q, sum_dotProduct, v]⟩
  obtain ⟨s, hs⟩ : ∃ s, ∀ I, ∀ y ∈ D'.X, G I y - s * v y I = 0 := by_contra fun n => by
    choose I hI using fun s => not_forall.1 (not_exists.1 n s)
    obtain ⟨s, q⟩ := zero_product_on_domain_valuation_subgroup_factorization le_H_plus_one_times_pi (Module.End.finite_hasEigenvalue (Matrix.of a).mulVecLin).toFinset _ (fun s =>
      sub_mem (h_main_conjunction (I s)).1 ((symplectic_family_condition D').smul_mem (theta_specialization (I s)).1 s)) fun y k => by
        obtain ⟨J, n, -⟩ := v0 y k
        have e : ∀ I, G I y = G J y / v y J * v y I := fun I => by rw [div_mul_eq_mul_div, eq_div_iff n, ← sub_eq_zero, par I J y k]
        exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2
          (_root_.funext fun I => (ha I y k).trans (e I)), fun z => n (congrFun z J)⟩)) (sub_eq_zero.2 (e _))
    exact hI s q
  have e : ∀ x I, T.ev x (b I) = v (scaled_y0 o α x) I * (s * μ x ^ w) := fun x I => by
    rw [G2, sub_eq_zero.1 (hs I _ (properties_conjunction h x))]; ring
  have s0 : s ≠ 0 := fun z => n₁ (Subtype.ext ((card_le_two_pow_T I₀ x₀ r₀).symm.trans (by simp [e, z])))
  refine ⟨b, fun x => s * μ x ^ w, fun I => ⟨k_leq_R_bound I, bound_iterated I, fun x => ⟨mul_ne_zero s0 (pow_ne_zero _ (mu_is_nonzero x)), (e x I).trans (mul_comm _ _)⟩⟩,
    fun j f k dg => ?_⟩
  obtain ⟨G, g1, g2⟩ := (mu _).1 f k dg
  obtain ⟨P, k, q⟩ := (wt.2 (j * T.k) G).1 (by rwa [← mul_assoc, mul_comm])
  obtain ⟨Q, k', q'⟩ := deriv_coefficient_vanishing k
  have : (T.ev · f) = (s ^ j)⁻¹ • aeval (fun I x => T.ev x (b I)) Q := _root_.funext fun x => by
    simp only [Pi.smul_apply, aeval_pointwise_evaluation, e, aeval_scaled_homogeneous_subring_filter_adjoin k', g2, q _ (properties_conjunction h x), v, q', smul_eq_mul, mul_pow, pow_mul, coe_aeval_eq_eval, aeval_eq_eval]
    field_simp
  obtain ⟨ι, _, c, J, rfl⟩ := product_sum_eval k'
  obtain ⟨P, i_two_ge_one, inv_gamma_mul_eq_one⟩ := (Submodule.span_eq ((homogeneousSubmodule _ algebraic_closure_Q_in_C j).map (aeval b).toLinearMap)).le (evaluation_span_membership_power_series_valuation_galois (f := f) (by
    rw [this, map_sum]
    refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
    rw [← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, hasDerivAt_product_scaled algebraic_closure_Q_in_C (J i), rfl⟩, by ext x; simp⟩)))
  exact ⟨P, i_two_ge_one, inv_gamma_mul_eq_one.symm⟩

end almost_complex_lattice_automorphic.galois_analytic_division_framework.B
