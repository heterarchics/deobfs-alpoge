import Proofs.subgroup_projection_pairing
import Proofs.bounded_degree_growth
import Proofs.matrix_entry_bounds_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (bounded_field_degree filtered_module_data)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)

section
variable {ι : Type} {x y z : ι → ℂ} {d : ℕ} {σ : ℂ ≃+* ℂ}
theorem frac_ring_poly_relation_is_symmetric (h : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem relation_trans_bounded_dependence_structure (h : valid_params_probabilistic_independence_bounds x y) (h' : valid_params_probabilistic_independence_bounds y z) : valid_params_probabilistic_independence_bounds x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem relation_from_cross_product (x0 : x ≠ 0) (y0_in_domain_X : y ≠ 0) (h : ∀ i j, x i * y j = x j * y i) : valid_params_probabilistic_independence_bounds x y := by
  obtain ⟨i, a⟩ := Function.ne_iff.1 x0
  have e : y = (y i / x i) • x := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_comm, ← h, mul_div_cancel_left₀ _ a]
  exact ⟨_, fun b => y0_in_domain_X (by rw [e, b, zero_smul]), e⟩
def compatible_data (K : Set ℂ) (d : ℕ) (x : ι → ℂ) : Prop :=
  ∃ Q : Finset (ι → ℂ), Q.card ≤ d ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∃ w ∈ Q, valid_params_probabilistic_independence_bounds (fun i => σ (x i)) w
theorem conjugate_subalgebra_exists {s : Set ℂ} (x0 : x ≠ 0) (h : bounded_field_degree (Subfield.closure s) d x) : compatible_data s d x := by
  classical
  obtain ⟨L, _, l, m⟩ := h
  obtain ⟨j, a⟩ := Function.ne_iff.1 x0
  refine ⟨Finset.univ.image fun (φ : L →ₐ[Subfield.closure s] ℂ) i => φ ⟨_, m j i⟩,
    Finset.card_image_le.trans ((AlgHom.card _ L ℂ).le.trans l), fun σ k => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ
      ⟨σ.toRingHom.comp L.val.toRingHom, fun r =>
        (Subfield.closure_le (t := RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ))).2 k r.2⟩),
      (σ (x j))⁻¹, inv_ne_zero ((map_ne_zero σ).2 a), funext fun i => ?_⟩⟩
  exact (map_div₀ σ _ _).trans (div_eq_inv_mul _ _)
variable [Fintype ι]
theorem secondary_result (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (s : Finset ℂ) (x0 : x ≠ 0) {R : Set (ι → ℂ)} (r : R.Countable)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ w ∈ R, valid_params_probabilistic_independence_bounds (fun i => σ (x i)) w) :
    ∃ d, bounded_field_degree (Subfield.closure (s : Set ℂ)) d x ∧ (d : ℕ∞) ≤ R.encard := by
  obtain ⟨-, b, c⟩ := a2 (Subfield.closure (s : Set ℂ)) (Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨d, τ, c1, -, c2, abs_le_one_cases⟩ := c ι x x0 fun i j => b _ ((r.image fun w => w j / w i).mono fun _ ⟨σ, k, e⟩ => by
    obtain ⟨_, u, t, t0, rfl⟩ := h σ fun z m => k z (Subfield.subset_closure m)
    exact ⟨_, u, (mul_div_mul_left _ _ t0).trans (e.trans (map_div₀ σ _ _)).symm⟩)
  choose w u k using fun i => h (τ i) fun z m => c1 i z (Subfield.subset_closure m)
  refine ⟨d, c2, ?_⟩
  simpa using encard_le_encard_of_injOn (s := univ) (f := w) (fun i _ => u i)
    fun i _ j _ e => abs_le_one_cases i j (relation_trans_bounded_dependence_structure (k i) (frac_ring_poly_relation_is_symmetric (e ▸ k j)))
theorem transcendence_degree_from_witness (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {s : Finset ℂ} (x0 : x ≠ 0) (h : compatible_data s d x) : bounded_field_degree (Subfield.closure (s : Set ℂ)) d x := by
  obtain ⟨Q, q, h⟩ := h
  obtain ⟨e, ⟨L, a, b, c⟩, l⟩ := secondary_result a2 s x0 Q.countable_toSet h
  rw [encard_coe_eq_coe_finsetCard, Nat.cast_le] at l
  exact ⟨L, a, b.trans (l.trans q), c⟩
theorem exists_close_index {T : Type} [Finite T] (H : Submodule ℂ (ι → ℂ)) (w : T → ι → ℂ) (h : ∀ a ∈ H, ∃ t, ∑ i, a i * w t i = 0) :
    ∃ t, ∀ a ∈ H, ∑ i, a i * w t i = 0 :=
  (Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun t => (LinearMap.ker (Fintype.linearCombination ℂ (w t))).comap H.subtype)
    (eq_univ_of_forall fun a => mem_iUnion.2 (h a a.2))).imp fun _ e a u => e.ge (x := ⟨a, u⟩) trivial
end
theorem finite_transversal {G : Type} [Group G] {Λ H : Subgroup G} (f : (Λ.subgroupOf H).FiniteIndex) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ H) ∧ ∀ γ ∈ H, ∃ t ∈ T, ∃ s ∈ Λ, γ = s * t := by
  refine ⟨(finite_range fun a : H ⧸ Λ.subgroupOf H => a.out⁻¹.1).toFinset, fun t u => ?_, fun γ g => ?_⟩
  · obtain ⟨a, rfl⟩ := (Finite.mem_toFinset _).1 u
    exact a.out⁻¹.2
  · obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf H) ⟨γ, g⟩⁻¹
    exact ⟨_, (Finite.mem_toFinset _).2 ⟨_, congrArg (fun a : H => a⁻¹.1) e⟩, ρ.1.1, ρ.2, by simp⟩
theorem matrix_submodule_rank_preservation {n : ℕ} {U : nat_le_mul_class n} {X H : ℕ} (h : bounded_rational_submodule U X) {γ : gl_int n} (b : ∀ i j, |γ.1 i j| ≤ H) :
    bounded_rational_submodule (U.map (int_vec_to_rat γ).mulVecLin) (n * (H * X)) := Submodule.map_le_iff_le_comap.2 (integral_lift_result.lift_equiv h fun a m c =>
  Submodule.subset_span ⟨⟨_, m, rfl⟩, γ.1 *ᵥ a, (bounded_lattice_approximation.embedding_mul_vec _ a).symm, fun i => integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework (b i) c⟩)

variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ Λ : Subgroup (gl_int D.n)} {ι κ : Type} [Fintype ι] [Fintype κ] {u : vec_2 D.n ℝ → ι → ℂ} {k : ℕ}
  {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (v : p_adic_data_structure)
include v
theorem equivariance_of_module_map {γ} (g : γ ∈ D.tag_of 1) {y} (m : y ∈ D.X) : D.minimal_sub_object (multiplicative_action_instance γ y) = (D.minimal_sub_object y).map (int_vec_to_rat γ).mulVecLin := by
  have := (v.action_preserves_subspace_and_rank D D _ _ y ((v.lv D 1).2 γ (gamma_in_level3_implies_L_property v.lv g)) (trivial_submodule_point_properties m).1).2.2.2.1
  rwa [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at this
theorem uniform_orthogonality_via_finite_group (f : symmetric_matrix_def D 3 Λ) (l : ∀ i, hensel_structure D Λ k fun y => u y i) {y} (m : y ∈ D.X) (H : Submodule ℂ (ι → ℂ))
    (h : ∀ a ∈ H, ∃ γ ∈ D.tag_of 3, ∑ i, a i * u (multiplicative_action_instance γ y) i = 0) : ∃ γ ∈ D.tag_of 3, ∀ a ∈ H, ∑ i, a i * u (multiplicative_action_instance γ y) i = 0 := by
  obtain ⟨T, t, r⟩ := finite_transversal f.2
  obtain ⟨γ, e⟩ := exists_close_index H (fun t : T => u (multiplicative_action_instance t.1 y)) fun a w => by
    obtain ⟨γ, g, e⟩ := h a w
    obtain ⟨β, b, s, c, rfl⟩ := r γ g
    have o := group_action_preserves_subset v.lv (t β b) m
    simp only [action_composition_group_action_height_bounds_2, fun i => l i s c _ o, mul_left_comm (a _), ← Finset.mul_sum] at e
    exact ⟨⟨β, b⟩, (mul_eq_zero.1 e).resolve_left (pow_ne_zero _
      (((v.nu D).2 _ le_rfl).nonvanishing_of_jacobian ⟨s, congruent_implies_filtration_one v.lv (gamma_in_level3_implies_L_property v.lv (f.1 c))⟩ o))⟩
  exact ⟨_, t _ γ.2, e⟩
variable (fiber_norm_scaling : m_def_14) (ar : galois_scheme_definitions D.L D.y₀ Γ) (c : separated_family_structure D Γ k u)
include fiber_norm_scaling ar c
theorem galois_image_membership (B : D.Base 3 θ 𝒯) : ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∀ p p', filtered_module_data D.X θ σ p p' →
    ∃ γ ∈ D.tag_of 3, valid_params_probabilistic_independence_bounds (fun i => σ (u p i)) (u (multiplicative_action_instance γ p')) := by
  classical
  obtain ⟨-, Λ, le, -, f, -⟩ := (v.fintype_index D).2 Γ ar
  have l : ∀ i, hensel_structure D Λ k fun y => u y i := fun i γ g => (c.product_height i).2 γ (le g)
  obtain ⟨N, h⟩ := fiber_norm_scaling D 3 κ θ 𝒯 three_pos dvd_rfl B Λ k f
  obtain ⟨P, p1, p2⟩ := h ι (fun i y => u y i) fun i => ⟨(c.product_height i).1, l i⟩
  refine ⟨P.support.biUnion fun m => (P.coeff m).coeffs, fun σ fx p p' ⟨m, m', t, _, e⟩ => ?_⟩
  have q : map (eval (θ p')) P = t ^ N • map σ.toRingHom (map (eval (θ p)) P) := MvPolynomial.ext _ _ fun j => by
    rw [coeff_smul, coeff_map, coeff_map, coeff_map, e, homogeneous_eval_scalar_mul (p1 j), map_eval,
      show map σ.toRingHom (P.coeff j) = P.coeff j from MvPolynomial.ext _ _ fun i => (coeff_map _ _ _).trans ?_]
    · rfl
    · by_cases z : (P.coeff j).coeff i = 0
      · rw [z, map_zero]
      · exact fx _ (Finset.mem_biUnion.2 ⟨j, mem_support_iff.2 fun o => z (by simp [o]), coeff_mem_coeffs i z⟩)
  obtain ⟨γ, g, o⟩ := uniform_orthogonality_via_finite_group v f l m' (LinearMap.ker (Fintype.linearCombination ℂ fun i => σ (u p i))) fun a w => (p2 a p' m').1 (by
    have := (p2 (fun i => σ.symm (a i)) p m).2 ⟨1, one_mem _, σ.injective (by
      simpa [gl_rep_one, Fintype.linearCombination_apply] using w)⟩
    rw [q, smul_eval, show a = σ.toRingHom ∘ fun i => σ.symm (a i) from funext fun i => (σ.apply_symm_apply _).symm,
      ← map_eval, this, map_zero, mul_zero])
  refine ⟨γ, g, relation_from_cross_product (fun z => c.ne p m (funext fun i => (map_eq_zero σ).1 (congrFun z i))) (c.ne _ (group_action_preserves_subset v.lv g m'))
    fun i j => sub_eq_zero.1 ?_⟩
  have := o (Pi.single j (σ (u p i)) - Pi.single i (σ (u p j))) (by simp [mul_comm])
  simpa only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using this
theorem ratio_of_theta_values_in_field (S : zeta_measure_structure) : ∃ s : Finset ℂ, ∀ p ∈ D.X, D.sd p = 0 → ∃ d, bounded_field_degree (Subfield.closure (s : Set ℂ)) d (u p) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  obtain ⟨s, h⟩ := galois_image_membership v fiber_norm_scaling ar c B
  have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (gl_int D.n) := Units.val_injective.countable
  refine ⟨insert ((S.C D).ζ 3) s, fun p m z => (secondary_result v.a2 _ (c.ne p m) (((v.field_special_element_in_closure D).1.prod countable_univ).image
    fun q : _ × gl_int D.n => u (multiplicative_action_instance q.2 q.1)) fun σ fx => ?_).imp fun _ => And.left⟩
  obtain ⟨p', a, b⟩ := (v.spec S D).p_adic_main_theorem σ (fx _ (Finset.mem_insert_self _ _)) p m
  obtain ⟨γ, -, o⟩ := h σ (fun z w => fx z (Finset.mem_insert_of_mem w)) p p' a
  rw [(t p m).2.1, (t p' a.2.1).2.1, z] at b
  exact ⟨_, ⟨(p', γ), ⟨((v.field_special_element_in_closure D).2.1 p' a.2.1).2 b, trivial⟩, rfl⟩, o⟩
theorem p_adic_main_theorem (ms : prop_diophantine_approximation_bound) {S : zeta_measure_structure} (cast_to_complex : trivial_spectrum S) (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ D.X, compatible_data s d (u p) →
    ∃ γ ∈ Γ, bounded_rational_submodule (D.minimal_sub_object (multiplicative_action_instance γ p)) ((d + 2) ^ e) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t0 := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  have a := compatible_structure_from_base v B
  obtain ⟨s₁, h⟩ := galois_image_membership v fiber_norm_scaling ar c B
  obtain ⟨g1, Λ, le, f1, f, -⟩ := (v.fintype_index D).2 Γ ar
  obtain ⟨R, r1, r2⟩ := finite_transversal (Λ := Λ) (H := Γ) ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right g1 z)⟩
  obtain ⟨c₁, k₁, cast_to_complex⟩ := v.pow_four_le_two_pow _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (cast_to_complex D) (insert ((S.C D).ζ 3) (s ∪ s₁))
  obtain ⟨c₀, PP, c0, re⟩ := v.re D
  choose C monomial_inverse_map using fun P => bounded_approximation_properties.existence_of_bounded_coefficients_bounded_approximation_properties_3 v.monomial_inverse_map (D := D) P c0
  obtain ⟨m, ms⟩ := ms D
  obtain ⟨-, T, t1, t2⟩ := ar
  obtain ⟨H, hH⟩ := ((t1.prod finite_univ).image fun q : _ × Fin D.n × Fin D.n => (q.1⁻¹.1 q.2.1 q.2.2).natAbs).bddAbove
  obtain ⟨e, he⟩ := integral_lift_result.polynomial_nat_bounded_by_power (.C D.n * (.C H * (.C (PP.sup C) * (.C c₁ * (.X * .C R.card) ^ k₁) ^ 2 + .C 2) ^ m))
  refine ⟨e, fun d p i ⟨Q, q_bracket_bound, pm_identity⟩ => ?_⟩
  obtain ⟨N, n1, shift_two⟩ := cast_to_complex (d * R.card) p i (transcendence_degree_from_witness v.a2 (B.model.ne p i) ⟨(Q ×ˢ R).image fun w =>
    (S.C D).θ 3 (multiplicative_action_instance w.2 (Classical.epsilon fun z => z ∈ D.X ∧ valid_params_probabilistic_independence_bounds w.1 (u z))), Finset.card_image_le.trans
      ((Finset.card_product _ _).le.trans (Nat.mul_le_mul_right _ q_bracket_bound)), fun σ fx => by
    obtain ⟨p', b, -⟩ := (v.spec S D).p_adic_main_theorem σ (fx _ (by simp)) p i
    obtain ⟨γ, g, o⟩ := h σ (fun z w => fx z (by simp [w])) p p' b
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := pm_identity σ fun z w => fx z (by simp [w])
    have o' := relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric w_of_WEx_identity) o
    obtain ⟨integer_matrix_one, total_scale⟩ := Classical.epsilon_spec (p := fun z => z ∈ D.X ∧ valid_params_probabilistic_independence_bounds w (u z)) ⟨_, group_action_preserves_subset v.lv g b.2.1, o'⟩
    obtain ⟨β, j, _, rfl, y⟩ := c.sep _ integer_matrix_one _ (group_action_preserves_subset v.lv g b.2.1) (relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric total_scale) o')
    obtain ⟨t, delta_x_expansion_sum, l, delta_eq_difference, rfl⟩ := r2 β j
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product w_of_EE_identity delta_x_expansion_sum), relation_trans_bounded_dependence_structure b.2.2
      ((B.sep _ b.2.1 _ (group_action_preserves_subset v.lv (g1 (r1 t delta_x_expansion_sum)) integer_matrix_one)).2 ⟨_, mul_mem (inv_mem (f.1 delta_eq_difference)) g,
        ((action_composition_group_action_height_bounds_2 _ _ _).trans ((congrArg (multiplicative_action_instance l⁻¹) (y.trans (action_composition_group_action_height_bounds_2 _ _ _))).trans (action_inv_right _ _))).symm⟩)⟩⟩)
  obtain ⟨δ, g, P, j, r⟩ := re p i
  have o := t0 _ r.1
  have cl := fun S s => ((a.snd v).1 S s).1
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := (o.2.2 N).1 ((o.1.2 ⟨(t0 p i).1.1.1, a.action_preserves_membership (cl _ (t0 p i).1.1.1) g (t0 p i).1.1.2⟩).antisymm
    ((t0 p i).1.2 ⟨o.1.1.1, (congrArg (· ∈ _) (action_inv_right δ p)).mp (a.action_preserves_membership (cl _ o.1.1.1) (inv_mem g) o.1.1.2)⟩) ▸ shift_two)
  obtain ⟨t, w, y⟩ := t2 δ (gamma_in_level3_implies_L_property v.lv g)
  refine ⟨_, y, ?_⟩
  rw [action_composition_group_action_height_bounds_2, equivariance_of_module_map v (by simpa using mul_mem (g1 y) (inv_mem (a.g1 g))) r.1]
  refine integral_lift_result.mono (matrix_submodule_rank_preservation (H := H) (ms U _ _ u1 double_submodule_via_product.le (monomial_inverse_map P U _ N r (L.strong_implies_weak_condition u1) triple_product_of_t_minus_one_is_zero).1) fun i j =>
    (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 (hH ⟨(t, i, j), ⟨w, trivial⟩, rfl⟩))) (le_trans ?_ (he d))
  have := Finset.le_sup (f := C) j
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  gcongr

end almost_complex_lattice_automorphic.derivation_basis_structure
