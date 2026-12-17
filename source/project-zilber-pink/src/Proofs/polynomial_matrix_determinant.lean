import Proofs.algebraic_closure_countability_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open Matrix Complex MvPolynomial automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.H
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant SL determinant_cross_symmetry nonvanishing_jacobian_condition relation_M_transitive relation_M_symmetric congruent_mod_N_refl)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (eval_pair_in)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (fromBlocks_2 det_border_extension)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)

section
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : derivation_eval_structure A N) {ψ : A →ₐ[ℂ] A} {T T' P : sq_matrix N ℂ}
def quarter_min (P : sq_matrix N ℂ) : derivation_eval_structure A N := ⟨fun a => ∑ b, P b a • R.d b, R.ev⟩
theorem evaluation_of_linear_combination (P : sq_matrix N ℂ) (a : Fin N) (x : A) : (quarter_min R P).d a x = ∑ b, P b a • R.d b x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := A) (M := A)) _ _) x).trans (Finset.sum_apply _ _ _)
def embed_single_slice (f : Fin (N + 1) → A) : sq_matrix (N + 1) ℂ := (R.ideal_map_preservation f).map R.ev
theorem ev_of_matrix_det_eq_det (f : Fin (N + 1) → A) : R.ev (R.ideal_map_preservation f).det = (embed_single_slice R f).det := R.ev.map_det _
theorem scaled_matrix_decomposition (P : sq_matrix N ℂ) (f : Fin (N + 1) → A) : (quarter_min R P).ideal_map_preservation f = R.ideal_map_preservation f * (fromBlocks_2 1 0 P).map (algebraMap ℂ A) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [derivation_eval_structure.ideal_map_preservation, fromBlocks_2, evaluation_of_linear_combination, Algebra.smul_def, mul_comm]
theorem scaled_matrix_det_scalar (P : sq_matrix N ℂ) (f : Fin (N + 1) → A) : ((quarter_min R P).ideal_map_preservation f).det = P.det • (R.ideal_map_preservation f).det := by
  rw [scaled_matrix_decomposition, det_mul, ← (algebraMap ℂ A).mapMatrix_apply, ← RingHom.map_det, det_border_extension, one_mul, Algebra.smul_def, mul_comm]
theorem scaled_factorization (P : sq_matrix N ℂ) (f : Fin (N + 1) → A) : embed_single_slice (quarter_min R P) f = embed_single_slice R f * fromBlocks_2 1 0 P := by
  rw [embed_single_slice, scaled_matrix_decomposition, Matrix.map_mul, Matrix.map_map]
  exact congrArg _ (Matrix.ext fun _ _ => R.ev.commutes _)
theorem matrix_smul_linearity (z : ℂ) (f : Fin (N + 1) → A) : (R.ideal_map_preservation fun i => z • f i) = z • R.ideal_map_preservation f :=
  Matrix.ext fun i j => Fin.cases rfl (fun a => (R.d a).map_smul z (f i)) j
theorem det_divides_d_power_n (f : Fin (N + 1) → A) (g : A) : (R.ideal_map_preservation f).det * g = ∑ r, (R.ideal_map_preservation (Function.update f r g)).det * f r ∧
    ∀ a, (R.ideal_map_preservation f).det * R.d a g = ∑ r, (R.ideal_map_preservation (Function.update f r g)).det * R.d a (f r) := by
  have := fun j => congrFun (mulVec_cramer (R.ideal_map_preservation f)ᵀ (Fin.cons g fun p => R.d p g)) j
  simp only [mulVec, dotProduct, cramer_transpose_apply, det_transpose, Pi.smul_apply, smul_eq_mul, transpose_apply,
    show ∀ r, (R.ideal_map_preservation f).updateRow r (Fin.cons g fun p => R.d p g) = R.ideal_map_preservation (Function.update f r g) from fun r =>
      (Function.comp_update (fun g => (Fin.cons g fun p => R.d p g : Fin (N + 1) → A)) f r g).symm, mul_comm (R.ideal_map_preservation f _ _)] at this
  exact ⟨(this 0).symm, fun a => (this a.succ).symm⟩
theorem smul_linearity_diagonalization_polynomial_relations (z : ℂ) : ∀ w x, R.cons_vector w (z • x) = z * R.cons_vector w x
  | [], x => map_smul R.ev z x
  | a :: w, x => (congrArg (R.cons_vector w) ((R.d a).map_smul z x)).trans (smul_linearity_diagonalization_polynomial_relations z w _)
variable {R}
theorem sub_preservation_under_conjugation (h : R.Sub ψ T) (e : T * P = P * T') : (quarter_min R P).Sub ψ T' := fun x => ⟨(h x).1, fun a => by
  simp only [evaluation_of_linear_combination, (h x).2, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b l => (T' b a * P l b) • ψ (R.d l x))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  exact congrArg (· • _) (by simpa only [mul_apply, mul_comm] using congrFun₂ e l a)⟩
theorem sub_composition (h : R.Sub ψ T) (f : Fin (N + 1) → A) : (embed_single_slice R fun i => ψ (f i)) = embed_single_slice R f * fromBlocks_2 1 0 T := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [embed_single_slice, derivation_eval_structure.ideal_map_preservation, fromBlocks_2, (h _).1, (h _).2, mul_comm]
theorem diagonal_sub_formula {Λ : Fin N → ℂ} (h : R.Sub ψ (diagonal Λ)) : ∀ w x, R.cons_vector w (ψ x) = (w.map Λ).prod * R.cons_vector w x
  | [], x => (h x).1.trans (one_mul _).symm
  | a :: w, x => by
    rw [derivation_eval_structure.cons_vector, derivation_eval_structure.cons_vector, (h x).2, Finset.sum_eq_single a (fun b _ n => by rw [diagonal_apply_ne _ n, zero_smul]) (by simp),
      smul_linearity_diagonalization_polynomial_relations, diagonal_sub_formula h w, diagonal_apply_eq, List.map_cons, List.prod_cons, mul_assoc]
theorem aeval_map_subtype_eq_aeval {A' σ : Type} [CommRing A'] [Algebra ℂ A'] (φ : A →ₐ[ℂ] A') (f : σ → A) (p : MvPolynomial σ ℂ) :
    φ (aeval f p) = aeval (fun i => φ (f i)) p := by
  induction p using MvPolynomial.induction_on <;> simp [*]
end

theorem proj (κ : Type) {n : ℂ} (n0 : n ≠ 0) : ∃ (l : ℂ → ℂ) (Λ : MvPolynomial κ ℂ → MvPolynomial κ algebraic_closure_Q_in_C), l n = 1 ∧
    (∀ x a, vanishing_ideal_cone_geometry a → l (x * a) = l x * a) ∧ ∀ P, (∀ e, P.IsHomogeneous e → (map algebraic_closure_Q_in_C.subtype (Λ P)).IsHomogeneous e) ∧
      ∀ v : κ → ℂ, (∀ i, vanishing_ideal_cone_geometry (v i)) → eval v (map algebraic_closure_Q_in_C.subtype (Λ P)) = l (eval v P) := by
  classical
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton algebraic_closure_Q_in_C ℂ n).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton algebraic_closure_Q_in_C n0)
  have m : ∀ x a, vanishing_ideal_cone_geometry a → (l (x * a) : ℂ) = l x * a := fun x a h => by
    rw [mul_comm, mul_comm _ a]; exact congrArg Subtype.val (l.map_smul ⟨a, iff_is_algebraic.2 h⟩ x)
  refine ⟨fun x => l x, fun P => ∑ ν ∈ P.support, monomial ν (l (P.coeff ν)),
    congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l n = 1), m, fun P => ⟨fun e h => .map (.sum _ _ _ fun ν a =>
      isHomogeneous_monomial _ (h.degree_eq_sum_deg_support a).symm) _, fun v h => ?_⟩⟩
  beta_reduce
  rw [eval_eq v P, map_sum, map_sum, map_sum l, AddSubmonoidClass.coe_finset_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_monomial, eval_monomial, m _ _ (iff_is_algebraic.1 (prod_mem fun i _ => _root_.pow_mem (iff_is_algebraic.2 (h i)) _))]
  rfl

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} (c : chart_data_structure D) {k k' M : ℕ} {α : sq_matrix D.n ℚ} {x y : vec_2 D.n ℝ} {ζ z : ℂ}
  (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : image_density_property) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (combined_symplectic_specialization_result : almost_complex_lattice_automorphic.F.product_ideal_membership_ideal_membership_bounds)
  (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (wz : nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : determinant_cross_symmetry) (sl : SL) (pc : transfer_structure_congruence.expressible_by_small_circuit) (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility)
include field_special_element_in_closure
include c le_H_plus_one_times_pi in
theorem den {f d : vec_2 D.n ℝ → ℂ} (a : f ∈ symplectic_family_condition D) (b : d ∈ symplectic_family_condition D) (hy : y ∈ D.X) (n : d y ≠ 0)
    (h : ∀ p, D.matrix_entrywise_bounded_analytic p → d p ≠ 0 → f p = 0) : ∀ x ∈ D.X, f x = 0 :=
  (divisor_x_is_variable le_H_plus_one_times_pi f a d b fun _ hx => Set.EqOn.of_subset_closure (s := {x | D.matrix_entrywise_bounded_analytic x}) (g := fun _ => 0)
    (fun p q => mul_eq_zero.2 (or_iff_not_imp_right.2 (h p q))) (analytic_implies_continuous_galois_analytic_approximation c (mul_mem a b).1) continuousOn_const
    (fun _ q => q.1) (fun x hx => closure_mono (fun _ => And.right)
      ((field_special_element_in_closure D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, L.mem_real_span_top⟩)) hx).resolve_right fun q => n (q y hy)
include a2 combined_symplectic_specialization_result pc hk
theorem algebraicity_transfer (p : 0 < M) (d : 3 ∣ M) (h : D.matrix_entrywise_bounded_analytic x) (a : D.matroid_isomorphism D α) (Ψ : sq_matrix D.n ℚ → vec_2 D.n ℝ → ℂ) (H : ∀ σ x' u β M',
    (∀ a, vanishing_ideal_cone_geometry a → σ a = a) → C.is_Galois_equivariant_pair σ x x' u → congruent_mod_n M (u M) 1 → D.matroid_isomorphism D β → 0 < M' →
    (∀ y y', C.transfer_relation_at_N σ u M' y y' → ∃ v, C.is_Galois_equivariant_pair σ (map_submodule_by_linear D α y) (map_submodule_by_linear D β y') v) → σ (Ψ α x) = Ψ β x') : vanishing_ideal_cone_geometry (Ψ α x) := by
  haveI : Countable (sq_matrix D.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℚ))
  refine element_is_algebraic_over_integers ((a2 algebraic_closure_Q_in_C algebraic_closure_is_countable).2.1 _ (((Set.countable_univ.prod (field_special_element_in_closure D).1).image fun q => Ψ q.1 q.2).mono ?_))
  rintro _ ⟨σ, e, rfl⟩
  obtain ⟨x', u, m, g⟩ := (C.ex M σ p d (e _ (iff_is_algebraic.2 (C.base M p d).2))).1 x h.1
  obtain ⟨x'', v, m', -⟩ := (transfer_structure_congruence.transfer_from_class C).tot M _ _ _ _ p d m _ (eval_preserves_domain a h.1)
  obtain ⟨β, b, -, -, U⟩ := hk D D (transfer_structure_congruence.transfer_from_class C) (transfer_structure_congruence.transfer_from_class C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨M', p', U⟩ := U 3 three_pos
  exact ⟨(β, x'), ⟨trivial, (combined_symplectic_specialization_result D C σ x x' u m h).1⟩, (H σ x' u β M' (fun a q => e a (iff_is_algebraic.2 q)) m g b p'
    fun y y' r => (U y y' r).imp fun _ => And.left).symm⟩
theorem theta_entry_algebraicity (p : 0 < M) (d : 3 ∣ M) (h : D.matrix_entrywise_bounded_analytic x) (a : D.matroid_isomorphism D α) (i j : Fin (C.r M)) : vanishing_ideal_cone_geometry (proportional_entries_from (C.θ M) i x j) :=
  algebraicity_transfer (C := C) a2 field_special_element_in_closure combined_symplectic_specialization_result pc hk p d h a (fun _ x => proportional_entries_from (C.θ M) i x j) fun σ x' u _ _ e m g _ _ _ => by
    obtain ⟨-, -, s, s0, hs⟩ := (C.ex M σ p d (e _ (C.base M p d).2)).2 x x' u m g
    simp only [proportional_entries_from, hs, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0]

include lv le_H_plus_one_times_pi wo wz disjoint_complement_and_subgroup in
theorem theta_power_homogeneous_poly (p : 0 < M) (d : 3 ∣ M) (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M (C.θ M) k) : ∃ a : ℂ, a ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous ((c.N + 1) * k + 1) ∧ (∀ ν, vanishing_ideal_cone_geometry (Q.coeff ν)) ∧
      ∀ y ∈ D.X, taylor_determinant c (fun i x => C.θ M x (I i)) y ^ k = a * eval (C.θ M y) Q := by
  obtain ⟨ζ, z, i_two_ge_one, -, z0, H⟩ := integral_element_with_power_relation C c a2 le_H_plus_one_times_pi wo wz disjoint_complement_and_subgroup p d w
  obtain ⟨l, Λ, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := proj (Fin (C.r M)) (inv_ne_zero z0)
  have o := (lv D 1).2 1 (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (D.tag_of 1).one_mem)
  refine ⟨z⁻¹, inv_ne_zero z0, fun I => ?_⟩
  have twist_map := power_preserves_property_diagonalization_polynomial_relations (iterated_product_property c wo (F := witt_vector_twist C M ∘ I) fun _ => componentwise_preserves_property w _) k
  obtain ⟨R, r1, r2⟩ := (w.2 _ _).1 twist_map
  obtain ⟨i, hi⟩ : ∃ i, witt_vector_twist C M i D.y₀ ≠ 0 := Function.ne_iff.1 ((C.base M p d).1.model.ne _ zero_mem_V)
  refine ⟨_, (m_divisible_by_three R).1 _ r1, fun ν => by rw [coeff_map]; exact iff_is_algebraic.1 (Subtype.prop _), fun y hy => sub_eq_zero.1
    (den c le_H_plus_one_times_pi field_special_element_in_closure (f := fun x => taylor_determinant c (witt_vector_twist C M ∘ I) x ^ k - z⁻¹ * eval (C.θ M x) (map algebraic_closure_Q_in_C.subtype (Λ R))) (d := witt_vector_twist C M i)
      (sub_mem twist_map.1 ((symplectic_family_condition D).smul_mem (eval_pair_in (C.base M p d).1.jet_implies _) z⁻¹)) (componentwise_preserves_property w i).1 zero_mem_V hi (fun x h n => ?_) y hy)⟩
  have al := algebraicity_transfer (C := C) a2 field_special_element_in_closure combined_symplectic_specialization_result pc hk p d h o (fun _ x => z * taylor_determinant c (witt_vector_twist C M ∘ I) x ^ k / witt_vector_twist C M i x ^ ((c.N + 1) * k + 1))
    fun σ x' u _ _ e m g _ _ _ => by
      obtain ⟨s, r, q, q'⟩ := H σ x x' (e _ (i_two_ge_one.isAlgebraic.extendScalars Int.cast_injective)) ⟨u, m, g⟩
      simp only [q.2.2.1, q.2.2.2, map_div₀, map_mul, map_pow, mul_pow]
      rw [← mul_assoc, q', mul_comm (σ z) (s ^ _), mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ q.1)]
  have e : C.θ M x = C.θ M x i • proportional_entries_from (C.θ M) i x := funext fun j => (mul_div_cancel₀ _ n).symm
  have e1 : taylor_determinant c (witt_vector_twist C M ∘ I) x ^ k = _ := r2 x h.1
  refine sub_eq_zero.2 (e1.trans ?_)
  replace n : C.θ M x i ≠ 0 := n
  beta_reduce at al
  have hs := fun Q (q : IsHomogeneous Q ((c.N + 1) * k + 1)) => show eval (C.θ M x) Q = _ from
    (congrArg (eval · Q) e).trans (solution_constraints.hom_preserves_smul q _ _)
  rw [e1, hs _ r1, mul_div_assoc, witt_vector_twist, mul_div_cancel_left₀ _ (pow_ne_zero _ n)] at al
  have := choice_q_H_pi_bound z⁻¹ _ al
  rw [inv_mul_cancel_left₀ z0] at this
  rw [hs _ r1, hs _ ((m_divisible_by_three R).1 _ r1), (m_divisible_by_three R).2 _ (theta_entry_algebraicity a2 field_special_element_in_closure combined_symplectic_specialization_result pc hk p d h o i), this, l1]
  field_simp

variable (C k) in
def h_lift_zmod (α : sq_matrix D.n ℚ) : Fin (C.r 3) ⊕ Fin (C.r 3) → vec_2 D.n ℝ → ℂ := Sum.elim (coefficient_true_branch C) fun i => e_is_idempotent α k (coefficient_true_branch C i)
variable (C k M) in
def real_to_complex (α : sq_matrix D.n ℚ) (p : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) (x : vec_2 D.n ℝ) : ℂ := witt_vector_twist C M p.1 x * h_lift_zmod C k α p.2 x
theorem ratio_nonvanishing_and_growth_bound (g : diophantine_approximation_condition_form_preservation_diophantine C c k ζ z) (h : D.matrix_entrywise_bounded_analytic x) (a : D.matroid_isomorphism D α) (i : Fin (C.r 3)) : (∀ j, vanishing_ideal_cone_geometry (h_lift_zmod C k α j x / coefficient_true_branch C i x)) ∧
    ∀ j, vanishing_ideal_cone_geometry (z * sign_form C c k α j x / coefficient_true_branch C i x ^ ((c.N + 1) * k + 1)) := by
  have az : vanishing_ideal_cone_geometry ζ := g.1.1.isAlgebraic.extendScalars Int.cast_injective
  refine ⟨fun j => algebraicity_transfer (C := C) a2 field_special_element_in_closure combined_symplectic_specialization_result pc hk three_pos dvd_rfl h a (fun α x => h_lift_zmod C k α j x / coefficient_true_branch C i x) ?_, fun j =>
    algebraicity_transfer (C := C) a2 field_special_element_in_closure combined_symplectic_specialization_result pc hk three_pos dvd_rfl h a (fun α x => z * sign_form C c k α j x / coefficient_true_branch C i x ^ ((c.N + 1) * k + 1)) ?_⟩ <;>
    intro σ x' u β M' e m _ b p U <;> obtain ⟨s, s0, t, t'⟩ := g.2.2 σ u α β M' (e _ az) a b p U x x' ⟨u, m, congruent_mod_N_refl⟩
  · have : h_lift_zmod C k β j x' = s * σ (h_lift_zmod C k α j x) := Sum.rec (fun j => (t j).1) (fun j => (t j).2) j
    simp only [this, (t i).1, map_div₀, mul_div_mul_left _ _ s0]
  · simp only [t', (t i).1, map_div₀, map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
omit field_special_element_in_closure a2 combined_symplectic_specialization_result pc hk in
include hc ce cn in
theorem product_function_factorization (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k) (w' : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M (C.θ M) k') (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (hx : x ∈ D.X) :
    taylor_determinant c (real_to_complex C k M α ∘ fun r => (t, .inl (I r))) x = witt_vector_twist C M t x ^ (c.N + 1) * taylor_determinant c (witt_vector_twist C 3 ∘ I) x :=
  scalar_factor_pulls_from_vandermonde c hc ce cn (F := witt_vector_twist C 3 ∘ I) hx (componentwise_preserves_property w' t).1.1 fun _ => (componentwise_preserves_property w _).1.1
include hc ce cn lv wo wz disjoint_complement_and_subgroup sl
theorem ratio_of_products_nonvanishing (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k) (p : 0 < M) (d : 3 ∣ M) (w' : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M (C.θ M) k') (g : diophantine_approximation_condition_form_preservation_diophantine C c k ζ z) (h : D.matrix_entrywise_bounded_analytic x)
    (a : D.matroid_isomorphism D α) (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (J : Fin (c.N + 1) → _) :
    vanishing_ideal_cone_geometry (taylor_determinant c (real_to_complex C k M α ∘ J) x / taylor_determinant c (real_to_complex C k M α ∘ fun r => (t, .inl (I r))) x) := by
  refine algebraicity_transfer (C := C) a2 field_special_element_in_closure combined_symplectic_specialization_result pc hk p d h a (fun α x => taylor_determinant c (real_to_complex C k M α ∘ J) x / taylor_determinant c (real_to_complex C k M α ∘ fun r => (t, .inl (I r))) x)
    fun σ x' u β M' e m g' b p' U => ?_
  have e' := e _ (C.base M p d).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := existence_of_divisibility_bound c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := existence_of_divisibility_bound c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * (M * M') := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * (M * M') := (d₁.mul_right _).mul_right _
  have h_dvd_trans : M ∣ M₁ * M₂ * (M * M') := (dvd_mul_right _ _).mul_left _
  have f₀ := fun i => divisibility_preserves_modular_property lv d₃ (componentwise_preserves_property w i)
  have E := disjoint_complement_and_subgroup D C c σ x x' u _ (k' + k) _ (real_to_complex C k M α) (real_to_complex C k M β) p₃ d₃ m (fun q => ⟨bounded_fn_mul (divisibility_preserves_modular_property lv h_dvd_trans (componentwise_preserves_property w' _))
    (Sum.rec (motive := fun j => D.symplectic_change_of_basis _ k (h_lift_zmod C k α j)) f₀ (fun i => divisibility_preserves_modular_property lv ((dvd_mul_right M₁ M₂).mul_right _) (f₁ i)) q.2),
    bounded_fn_mul (divisibility_preserves_modular_property lv h_dvd_trans (componentwise_preserves_property w' _)) (Sum.rec (motive := fun j => D.symplectic_change_of_basis _ k (h_lift_zmod C k β j)) f₀
      (fun i => divisibility_preserves_modular_property lv ((dvd_mul_left M₂ M₁).mul_right _) (f₂ i)) q.2)⟩) fun y y' r => by
      have bounded_of_succ := ((transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class C) σ x x' u m).2.2.2 _ y y' p₃ d₃ r).1
      obtain ⟨v, m₁, g₁⟩ := bounded_of_succ M h_dvd_trans
      obtain ⟨s, r, q⟩ := scaled_matrix C c wz disjoint_complement_and_subgroup p d w' e' ⟨v, m₁, relation_M_transitive g₁ g'⟩
      obtain ⟨s', s0, t, -⟩ := g.2.2 σ u α β M' (e _ (g.1.1.isAlgebraic.extendScalars Int.cast_injective)) a b p' U y y'
        (bounded_of_succ M' ((dvd_mul_left _ _).mul_left _))
      refine ⟨s * s', mul_ne_zero q.1 s0, funext fun j => ?_⟩
      have : h_lift_zmod C k β j.2 y' = s' * σ (h_lift_zmod C k α j.2 y) := Sum.rec (motive := fun j => h_lift_zmod C k β j y' = s' * σ (h_lift_zmod C k α j y))
        (fun j => (t j).1) (fun j => (t j).2) j.2
      rw [Pi.smul_apply, smul_eq_mul, real_to_complex, real_to_complex, this, q.2.2.1, map_mul, mul_mul_mul_comm]
  obtain ⟨s, -, s0, -, q, -⟩ := scaled_matrix C c wz disjoint_complement_and_subgroup p d w' e' ⟨u, m, g'⟩
  obtain ⟨-, r, -, height_zero_real, -, q'⟩ := scaled_matrix C c wz disjoint_complement_and_subgroup three_pos dvd_rfl w (e _ (C.base 3 three_pos dvd_rfl).2) ⟨u, m, (C.wf _ _ _ _ m).2.2.1⟩
  have e0 : taylor_determinant c (real_to_complex C k M β ∘ fun r => (t, .inl (I r))) x' =
      s ^ (c.N + 1) * r * σ (taylor_determinant c (real_to_complex C k M α ∘ fun r => (t, .inl (I r))) x) := by
    rw [product_function_factorization c hc ce cn w w' t I h.1, product_function_factorization c hc ce cn w w' t I (C.wf _ _ _ _ m).2.1, q, q', map_mul, map_pow]; ring
  beta_reduce
  by_cases n : taylor_determinant c (real_to_complex C k M α ∘ fun r => (t, .inl (I r))) x = 0
  · rw [e0, n, map_zero, mul_zero, div_zero, div_zero, map_zero]
  · rw [exists_beta_commutation E n e0 J, e0, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ s0) height_zero_real), map_div₀]

end almost_complex_lattice_automorphic.transcendence_flatness_framework.P
