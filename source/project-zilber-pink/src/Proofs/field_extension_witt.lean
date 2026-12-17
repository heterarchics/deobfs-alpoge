import Proofs.denominator_clearing_lifting
import Proofs.integral_element_curry
import Proofs.theta_function_bounds
import Proofs.block_diagonal_reindex
import Proofs.submodule_height_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.G
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure Matrix MvPolynomial Set fast_growing_bounds_algebraic.U.minimal_idempotent_structure
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization filtered_module_data)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {M R d δ : ℕ} {K : IntermediateField ℚ ℂ} {κ : Type} [Fintype κ]

section
omit [Fintype κ]
variable {x y z : κ → ℂ}
theorem frac_ring_poly_relation_is_symmetric (h : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem relation_trans_bounded_dependence_structure (h : valid_params_probabilistic_independence_bounds x y) (h' : valid_params_probabilistic_independence_bounds y z) : valid_params_probabilistic_independence_bounds x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem iff_decomposition {c} (a : x c ≠ 0) (y0_in_domain_X : y ≠ 0) : valid_params_probabilistic_independence_bounds x y ↔ ∀ i, eval y (X i - C (x i / x c) * X c) = 0 := by
  simp only [map_sub, map_mul, eval_X, eval_C, sub_eq_zero]
  refine ⟨fun ⟨s, _, e⟩ i => by simp only [e, Pi.smul_apply, smul_eq_mul]; field_simp, fun h => ?_⟩
  have e : y = (y c / x c) • x := funext fun i => by rw [h i, Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨_, fun b => y0_in_domain_X (by rw [e, b, zero_smul]), e⟩
theorem aeval_linear {S : Subfield ℂ} {a : ℂ} (h : a ∈ S) (i c : κ) : complex_structure_matrix S 1 (X i - C a * X c) := by
  classical
  have k : ∀ (i : κ) m, (X i : MvPolynomial κ ℂ).coeff m ∈ S := fun i m => by
    rw [X, coeff_monomial]
    split_ifs
    exacts [one_mem _, zero_mem _]
  exact ⟨⟨1, le_rfl, (isHomogeneous_X ℂ i).sub (isHomogeneous_C_mul_X a c)⟩, fun m => by
    rw [coeff_sub, coeff_C_mul]; exact sub_mem (k i m) (mul_mem h (k c m))⟩
end
theorem field_automorphism_preserves_V {B : Type} {Y V : Set B} {θ : B → κ → ℂ} {S : Set ℂ} (h : definable_set_via_polynomials Y θ S δ V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ S, σ z = z)
    {a b} (u : a ∈ V) (w : b ∈ Y) (p : valid_params_probabilistic_independence_bounds (fun i => σ (θ a i)) (θ b)) : b ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := p
  refine ⟨w, fun P m => ?_⟩
  obtain ⟨⟨k, -, q⟩, c⟩ := t P m
  have := (map_eval σ.toRingHom _ P).symm.trans ((congrArg _ (u.2 P m)).trans (map_zero _))
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (f _ (c n))] at this
  rw [e]
  exact (homogeneous_eval_scalar_mul q s _).trans (mul_eq_zero_of_right _ this)
theorem intermediate_field_countable (h : graded_finite_generation d K) : Countable K.toSubfield ∧ 0 < d := by
  obtain ⟨m, t, L, -, h1, h2, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact ⟨this, Module.finrank_pos.trans_le h2⟩
theorem extend_field_containing_R (fl : fast_growing_bounds_algebraic.K.bounded_set_finiteness) (b : growth_param_conditions R) (h : graded_finite_generation d K) : ∃ K', graded_finite_generation (d * A 1 R) K' ∧ K ≤ K' ∧ ∀ z, vanishing_ideal_cone_geometry R z → z ∈ K' := by
  obtain ⟨-, -, ζ, ⟨P, p0, p1, -, p2⟩, i, e, -⟩ := fl R {z | vanishing_ideal_cone_geometry R z} b fun _ => id
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  have j : IsIntegral (IntermediateField.adjoin ℚ (range t)) ζ := i.tower_top
  have := IntermediateField.adjoin.finiteDimensional j
  exact ⟨_, ⟨m, t, L ⊔ IntermediateField.adjoin _ {ζ}, a1, IntermediateField.finiteDimensional_sup _ _,
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul a3 ((IntermediateField.adjoin.finrank j).trans_le
      ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ ((Polynomial.aeval_map_algebraMap _ ζ P).trans p2))
        (Polynomial.map_ne_zero_iff (RingHom.injective_int _) |>.2 p0)).trans (Polynomial.natDegree_map_le.trans p1)))), rfl⟩,
    fun _ u => le_sup_left (a := L) u, fun z u => (IntermediateField.adjoin_simple_le_iff
      (K := (L ⊔ IntermediateField.adjoin _ {ζ}).restrictScalars ℚ)).2 (le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self _ ζ)) (e.ge (IntermediateField.subset_adjoin ℚ _ u))⟩
theorem pow_le_pow_bound {x y n m a : ℕ} (h_zero_set_cover : 3 ≤ y) (h : x ≤ y ^ n) (l : m ≤ a) : (x + 2) ^ m ≤ y ^ ((n + 1) * a) := by
  have := Nat.one_le_pow n y (by omega)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (by rw [pow_succ]; nlinarith) m).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) l)
theorem base_implies_approximation_property {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (lv : F.theta_abelian_variety_heights) (B : D.Base M θ 𝒯) {p} (u : p ∈ D.X) : definable_set_via_polynomials D.X θ univ 1 (jet_universe_contains_special_set (D.tag_of M) {p}) := by
  obtain ⟨c, a⟩ := Function.ne_iff.1 (B.model.ne p u)
  refine ⟨_, forall_mem_range.2 fun i => aeval_linear (S := ⊤) (a := θ p i / θ p c) trivial i c, Set.ext fun y => ⟨?_, fun w =>
    ((B.sep p u y w.1).1 ((iff_decomposition a (B.model.ne y w.1)).2 (forall_mem_range.1 w.2))).imp fun _ k => ⟨k.1, p, rfl, k.2⟩⟩⟩
  rintro ⟨γ, g, _, rfl, rfl⟩
  have w := group_action_preserves_subset lv g u
  exact ⟨w, forall_mem_range.2 ((iff_decomposition a (B.model.ne _ w)).1 ((B.sep _ u _ w).2 ⟨γ, g, rfl⟩))⟩
theorem over_implies_approximation_property (lv : F.theta_abelian_variety_heights) (fr : realization_and_frame_condition) (ho : automorphic_function_algebra) {r : ℕ} {θ : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {ζ} (m : presentation_data_descent_data_frobenius_lifting D.L D.y₀ θ M R ζ) {p}
    (h : Over D.L D.y₀ θ K p) : polynomially_defined_subset D.L D.y₀ θ K (1 : ℕ) (jet_universe_contains_special_set (D.tag_of M) {p}) := by
  obtain ⟨e, e0, e1, e2, -⟩ := main_structure_graded_algebra_evaluation_complex.exists_with_subfield_closure (Γ := D.tag_of M) lv fr ho fun _ u => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv u)
  obtain ⟨k, -, -, f, -⟩ := m.form
  choose φ f1 f2 using fun i => e2 _ k (f i)
  have q : ∀ y ∈ D.X, ∀ x, x ∈ span_membership_set D.L D.y₀ θ {y} ↔ valid_params_probabilistic_independence_bounds (fun i => φ i y) x := fun y u x =>
    have o : ∀ G, matrix_factorization_of_submodule D.L D.y₀ y G → valid_params_probabilistic_independence_bounds (fun i => θ i G) fun i => φ i y := fun G g =>
      ⟨_, pow_ne_zero k (e0 y G g), funext fun i => (f2 i y G g).symm.trans (mul_comm _ _)⟩
    ⟨fun ⟨_, a, G, g, s⟩ => relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric (o G (a ▸ g))) s, fun s => (e1 y u).elim fun G g => ⟨y, rfl, G, g, relation_trans_bounded_dependence_structure (o G g) s⟩⟩
  have r : ∀ x : Fin r → ℂ, valid_params_probabilistic_independence_bounds x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have n : ∀ y ∈ D.X, ∀ x ∈ span_membership_set D.L D.y₀ θ {y}, x ≠ 0 := fun y u x ⟨_, a, b⟩ z => m.ne ⟨_, a ▸ u, z ▸ b⟩
  have n' := fun y u => n y u _ ((q y u _).2 (r _))
  obtain ⟨c, a⟩ := Function.ne_iff.1 (n' p h.1)
  replace a := fun {y} => iff_decomposition (x := fun i => φ i p) (y := y) a
  refine ⟨_, forall_mem_range.2 fun i => let t := aeval_linear (S := K.toSubfield) (h.2 _ ((q p h.1 _).2 (r _)) i c) i c
    ⟨Nat.cast_le.2 (t.1.elim fun _ w => w.2.totalDegree_le.trans w.1), t.2⟩, Set.ext fun y => ⟨?_, fun w => ?_⟩⟩
  · rintro ⟨γ, g, _, rfl, rfl⟩
    have w := group_action_preserves_subset lv g h.1
    have o := funext fun i => (f1 i).2.1 γ g _ h.1
    exact ⟨w, forall_mem_range.2 fun i x t => (a (n _ w x t)).1 (relation_trans_bounded_dependence_structure ⟨_, fun z => n' _ w (o.trans
      (funext fun i => mul_eq_zero_of_left z _)), o⟩ ((q _ w x).1 t)) i⟩
  · have o := (a (n' y w.1)).2 fun i => w.2 _ ⟨i, rfl⟩ _ ((q y w.1 _).2 (r _))
    exact (m.sep p h.1 y w.1 (Set.ext fun x => (q p h.1 x).trans (Iff.trans ⟨relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric o), relation_trans_bounded_dependence_structure o⟩
      (q y w.1 x).symm))).imp fun _ t => ⟨t.1, p, rfl, t.2⟩
theorem exists_galois_intermediate_field (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (lv : F.theta_abelian_variety_heights) (main_bounded_result : approximate_eigenvector_condition) (embed_to_r_vector : automorphic_form_invariance_equiv) (fr : analytic_torsor_property) (al : master_axioms) (ms : prop_diophantine_approximation_bound) {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯}
    (l : OpSubgroupStructure M R) (sd : bounded_integral_element_bounded_integrality D R) (B : D.Base M θ 𝒯) {ζ c k} (h : fast_growing_bounds_algebraic.F.field_covering_bound D M θ ζ c k) (f : graded_finite_generation d K) (z : ζ ∈ K) {p}
    (v : definable_set_via_polynomials D.X θ K δ (jet_universe_contains_special_set (D.tag_of M) {p})) : ∃ γ ∈ D.tag_of M, bounded_rational_submodule (D.minimal_sub_object (multiplicative_action_instance γ p)) (((c δ 1 * d) ^ k + 2) ^ A 9 R) := by
  have g : D.tag_of M ≤ D.tag_of 1 := fun _ u => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv u)
  have cl := fun W => (fr D _ g W).trans ((embed_to_r_vector D _ g).2.1 W)
  have w := (cl _).2 ((main_bounded_result D M _ θ 𝒯 l.1 l.2.1 B _).1 (restrict_field_and_universe v).1)
  have o : p ∈ jet_universe_contains_special_set (D.tag_of M) {p} := subset_of_saturation _ _ rfl
  have i : ∀ Y, jet_universe_contains_special_set (D.tag_of M) Y = Y → p ∈ Y → jet_universe_contains_special_set (D.tag_of M) {p} ⊆ Y := fun Y a b _ ⟨γ, u, _, s, t⟩ => t ▸ closure_eq_invariant_set.1 a γ u _ (s ▸ b)
  obtain ⟨-, _, -, -, h⟩ := (h _ le_rfl g _ w).2 δ d 1 K one_pos f z v
  obtain ⟨-, _, s, T, t1, t2, rfl⟩ := h _ ⟨⟨w, ⟨p, o⟩, fun Y Z a b u => (u o).imp (i Y ((cl Y).1 a).2) (i Z ((cl Z).1 b).2)⟩,
    subset_rfl, fun _ _ a b => (a.2 b).elim⟩
  obtain ⟨γ, u, x, m, rfl⟩ := s.1.2 o
  have a : D.good_sequence_properties _ x := ⟨m.1, t2, m.2⟩
  have b := L.projection_satisfies_relation m.1
  refine ⟨_, inv_mem u, (action_inv_right γ x).symm ▸ ms D R sd.1 sd.2.1 _ x _ a ?_ (Submodule.span_mono (forall_mem_image.2 fun y j =>
    ⟨Submodule.subset_span ⟨y, j, rfl⟩, y, rfl, fun i => by exact_mod_cast t1 y j i⟩))⟩
  rw [← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.strong_implies_weak_condition a)).2, data_bundle_almost_complex_lattice_automorphic.sd, ← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.strong_implies_weak_condition b)).2, ← (membership_gives_decomposition a).2,
    ← (membership_gives_decomposition b).2]
  exact (n1 _ _ _ (proj_second_component _ _ _ θ 𝒯 B.model).1).2.2.2.1 _ _ (s.2 ⟨⟨_, b.2.1, ⟨x, b.1, b.2.2⟩, rfl⟩,
    i _ (hull_idempotent_subset le_rfl _) ⟨γ, u, x, ⟨b.1, b.2.2⟩, rfl⟩⟩)
theorem algebra_map_preserves_structure (f : Fin D.n → Fin E.n) (commutator_x : ∀ x y, (fun a => (ad E.L ℚ x *ᵥ y) (f a)) = ad D.L ℚ (fun a => x (f a)) *ᵥ fun a => y (f a))
    (m : ∀ z ∈ E.X, (fun a => z (f a)) ∈ D.X) (b : growth_param_conditions R) : ∃ α, neighborhood_structure R α ∧ compatible_embedding_structure E D α 0 ∧ ∀ z, map_to_real_x α *ᵥ z + 0 = fun a => z (f a) := by
  have k : ∀ z : vec_2 E.n ℚ, (of fun a k => if f a = k then 1 else 0) *ᵥ z = fun a => z (f a) := fun z => funext fun a => by
    simp [mulVec, dotProduct]
  have k' : ∀ z, map_to_real_x (of fun a k => if f a = k then 1 else 0) *ᵥ z + 0 = fun a => z (f a) := fun z => funext fun a => by
    simp [map_to_real_x, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨_, fun a k => idempotent_is_integral b (by simp only [of_apply]; split_ifs <;> simp), ⟨fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, commutator_x], ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩,
    fun z u => k' z ▸ m z u⟩, k'⟩
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(bounded_lattice_approximation.trivial_submodule_point_properties (lift_to_extended_index D)).2.1, zero_mem _⟩ : D.minimal_sub_object 0 ≤ ⊥) u), mulVec_zero]
theorem exists_doubling_with_embedding (h : bounded_integral_element_bounded_integrality D R) : ∃ (E : data_bundle_almost_complex_lattice_automorphic) (e : Fin D.n ⊕ Fin D.n ≃ Fin E.n), is_product_embedding e ∧ bounded_integral_element_bounded_integrality E (R + R) := by
  have a := monotone_in_rank_bound h (le_self_add (b := R))
  refine ⟨solution_constraints.diag_combine D D, solution_constraints.exp_decay_factor _ _, ⟨fun _ _ x x' => solution_constraints.ad_blockDiag_decomp x x', solution_constraints.product_domain_iff, rfl⟩, a.1, ⟨add_le_add h.2.1.1 h.2.1.1, fun i j k => ?_⟩,
    fun ⟨i, _⟩ => ?_⟩ <;> obtain ⟨i, rfl⟩ := (solution_constraints.exp_decay_factor D.n D.n).surjective i
  · obtain ⟨j, rfl⟩ := (solution_constraints.exp_decay_factor D.n D.n).surjective j
    obtain ⟨k, rfl⟩ := (solution_constraints.exp_decay_factor D.n D.n).surjective k
    have z : |(0 : ℤ)| ≤ (R + R : ℕ) := Int.natCast_nonneg _
    change |solution_constraints.vec_concat (α := sq_matrix (D.n + D.n) ℤ) _ _ _ _ _| ≤ _
    rw [solution_constraints.sum_elim_inl_inr]
    rcases i with i | i <;> refine (congrArg abs (solution_constraints.blockDiagAlgHom_entry _ j k)).trans_le ?_ <;> rcases j with j | j <;> rcases k with k | k <;>
      first | exact z | exact a.2.1.2 i j k
  · change vanishing_ideal_cone_geometry _ (solution_constraints.vec_concat _ _ (solution_constraints.exp_decay_factor D.n D.n i))
    rw [solution_constraints.sum_elim_inl_inr]
    rcases i with i | i <;> exact a.2.2 (i, ())
theorem den (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) (product_at_index_definition : evaluation_range_property) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : is_product_embedding e) (sd : bounded_integral_element_bounded_integrality E R) {x} {φ : sq_matrix D.n ℚ}
    (p : ∀ a ∈ D.minimal_sub_object x, ∀ b ∈ D.minimal_sub_object x, φ *ᵥ (ad D.L ℚ a *ᵥ b) = ad D.L ℚ (φ *ᵥ a) *ᵥ (φ *ᵥ b)) (z : vec_concat e x (map_to_real_x φ *ᵥ x) ∈ E.X) {α β Y}
    (g : pair_height_add e α β ∈ E.tag_of M) (t : bounded_rational_submodule (E.minimal_sub_object (multiplicative_action_instance (pair_height_add e α β) (vec_concat e x (map_to_real_x φ *ᵥ x)))) Y) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (Y + 2) ^ A 9 R ∧ ∀ a, cast_vec_int_to_rat a ∈ D.minimal_sub_object x → ∃ b, (N : ℚ) • φ *ᵥ cast_vec_int_to_rat a = cast_vec_int_to_rat b := by
  have i := L.projection_satisfies_relation ((product_domain_iff h _ _).1 z).1
  have q : ∀ ψ : ℝ →ₗ[ℚ] ℚ, vec_concat e (ψ ∘ x) (φ *ᵥ (ψ ∘ x)) = ψ ∘ vec_concat e x (map_to_real_x φ *ᵥ x) := fun ψ =>
    (congrArg (vec_concat e _) (L.qlinear_map_matrix_vecMul_commute ψ φ x).symm).trans (sum_embedding_map_commutes x _ ψ).symm
  have r := fun a w a' w' => (congrArg (vec_concat e (ad D.L ℚ a *ᵥ a')) (p a w a' w')).trans (product_adjoint_mul_compat h _ _ _ _).symm
  rw [← bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, (action_preserves_subspace_and_rank E E _ _ _ ((lv E 1).2 _ (gamma_in_level3_implies_L_property lv g)) (bounded_lattice_approximation.trivial_submodule_point_properties z)).2.2.2.1] at t
  have matrix_right_inverse : E.minimal_sub_object (vec_concat e x (map_to_real_x φ *ᵥ x)) ≤ (D.minimal_sub_object x).map ((matrix_sum_linear_map ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le ⟨by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, i.2.1 a w a' w', r a w a' w'⟩, L.toR_mem_span_toR.2 fun ψ => ⟨_, L.toR_mem_span_toR.1 i.2.2 ψ, q ψ⟩⟩
  have kappa_injective : D.minimal_sub_object x ≤ D.minimal_sub_object x ⊓ (E.minimal_sub_object (vec_concat e x (map_to_real_x φ *ᵥ x))).comap ((matrix_sum_linear_map ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le
    ⟨fun a w a' w' => ⟨i.2.1 a w.1 a' w'.1, (congrArg (· ∈ E.minimal_sub_object _) (r a w.1 a' w'.1)).mpr ((L.projection_satisfies_relation z).2.1 _ w.2 _ w'.2)⟩,
      L.toR_mem_span_toR.2 fun ψ => ⟨L.toR_mem_span_toR.1 i.2.2 ψ, (congrArg (· ∈ E.minimal_sub_object _) (q ψ)).mpr (L.toR_mem_span_toR.1 (L.projection_satisfies_relation z).2.2 ψ)⟩⟩
  have matrix_left_inverse : ∀ a b, int_vec_to_rat (pair_height_add e α β) *ᵥ vec_concat e a b = vec_concat e (int_vec_to_rat α *ᵥ a) (int_vec_to_rat β *ᵥ b) := fun a b => by rw [int_vec_to_rat, unit_pair_map_cast, block_diag_mul_vec]; rfl
  have unit_shift_lemma : ∀ (γ : gl_int D.n) a, int_vec_to_rat γ⁻¹ *ᵥ int_vec_to_rat γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  obtain ⟨N, n0, n1, shift_two⟩ := product_at_index_definition D D E e h R sd.1 sd.2.1.1 _ _ t fun b ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ => by
    obtain ⟨a, -, rfl⟩ := matrix_right_inverse w_of_EE_identity
    obtain ⟨one_le_y_x, y2⟩ := (sum_embedding_injective _ _ _ _).1 ((matrix_left_inverse a (φ *ᵥ a)).symm.trans w_of_WEx_identity)
    rw [← y2, ← unit_shift_lemma α a, one_le_y_x, mulVec_zero, mulVec_zero, mulVec_zero]
  refine ⟨N, n0, n1, fun a w => ?_⟩
  obtain ⟨f, h_zero_set_cover⟩ := shift_two (α.1 *ᵥ a) (int_vec_to_rat β *ᵥ φ *ᵥ cast_vec_int_to_rat a) ⟨_, (kappa_injective w).2, (matrix_left_inverse (cast_vec_int_to_rat a) _).trans (congrArg (vec_concat e · _) (bounded_lattice_approximation.embedding_mul_vec _ a).symm)⟩
  exact ⟨β⁻¹.1 *ᵥ f, by rw [bounded_lattice_approximation.embedding_mul_vec, ← h_zero_set_cover, mulVec_smul]; exact congrArg _ (unit_shift_lemma β _).symm⟩

end fast_growing_bounds_algebraic.G
