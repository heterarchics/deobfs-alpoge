import Proofs.scaled_factorization_equivariance
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.pair_factorization_definitions.conjugation_graded_scaling
open almost_complex_lattice_automorphic
open good_tuple_structure_polynomial_representation_and_determinant_solvers (hensel_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level fiber_set_bounded_dependence_structure image_density_property algebra_closure_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (group_action_preserves_subset action_composition_group_action_height_bounds_2 int_matrix_mul_compat_complex vector_x zero_mem_V)

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {w : ℕ} {f : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ} {γ δ : gl_int D.n} (cn : image_density_property)
include cn
theorem slash_cocycle_identity (h : preserves_structure D.L D.y₀ γ) (hy : y ∈ D.X) : fiber_set_bounded_dependence_structure D δ w f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ w * fiber_set_bounded_dependence_structure D (δ * γ) w f y := by
  rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, action_composition_group_action_height_bounds_2, int_matrix_mul_compat_complex, (vector_x cn h hy).2.1, mul_pow, ← mul_div_assoc, mul_comm (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ w),
    mul_div_mul_right _ _ (pow_ne_zero _ (vector_x cn h hy).1)]
theorem twisted_translate_conjugation {Γ : Subgroup (gl_int D.n)} (l : hensel_structure D Γ w f) (m : δ ∈ Γ) (d : preserves_structure D.L D.y₀ δ) (h : preserves_structure D.L D.y₀ γ) (hy : y ∈ D.X) :
    fiber_set_bounded_dependence_structure D (δ * γ) w f y = fiber_set_bounded_dependence_structure D γ w f y := by
  rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, action_composition_group_action_height_bounds_2, int_matrix_mul_compat_complex, (vector_x cn h hy).2.1, mul_pow, l δ m _ (group_action_preserves_subset h hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (vector_x cn d (group_action_preserves_subset h hy)).1)]
end

theorem matrix_image {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem bounded_dimension_reduction_holds (cn : image_density_property) (property_B_monotone_in_R : algebra_closure_property) (lv : F.theta_abelian_variety_heights) : bounded_dimension_reduction_pair_factorization_definitions := fun D M w d Γ le _ fintype_index dim sep => by
  have property_N : ∀ g : D.tag_of M, preserves_structure D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, product_height, f, a, b⟩ := matrix_image D.X (fun φ => φ ∈ D.tempered_analytic_functions ∧ hensel_structure D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.tag_of M)
  let φ : D.tag_of M ⧸ H ≃ Fin (Γ.relIndex (D.tag_of M)) := Nat.equivFinOfCardPos fintype_index
  let U : D.tag_of M → vec_2 D.n ℝ → Fin m → ℂ := fun g y i => fiber_set_bounded_dependence_structure D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.tag_of M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.tag_of M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := sep _ (group_action_preserves_subset (property_N g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.tag_of M, fiber_set_bounded_dependence_structure D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, fiber_set_bounded_dependence_structure, q _ (group_action_preserves_subset (property_N x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := pow_four_le_two_pow _ (g⁻¹ * g').2 n
      rw [← action_composition_group_action_height_bounds_2, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', fiber_set_bounded_dependence_structure, z, zero_div] at r
      exact div_ne_zero two_pow_le_ack_three (pow_ne_zero _ (vector_x cn (property_N g'⁻¹) hy).1) r.symm
    · have := twisted_translate_conjugation cn (a i).2 (δ := (g⁻¹ * g').1) e (property_N _) (property_N g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : vec_2 D.n ℝ → Fin (Γ.relIndex (D.tag_of M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.tag_of M) q, projector_pair_structure D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := slash_cocycle_identity cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (property_N γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have monomial_to_poly : ∀ γ : D.tag_of M, projector_pair_structure D w u γ.1 (φ (1 : D.tag_of M)) (φ (γ⁻¹ : D.tag_of M)) := fun γ => by
    have := mv γ (φ (1 : D.tag_of M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  refine ⟨m, product_height, u, φ (1 : D.tag_of M), ⟨fun q i => ((property_B_monotone_in_R D).2.2 _ w _ (property_N _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.tag_of M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := monomial_to_poly ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.tag_of M)⁻¹ : D.tag_of M) : D.tag_of M ⧸ H) = (1 : D.tag_of M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (vector_x cn (property_N ⟨γ, hγ⟩) zero_mem_V).1) ((monomial_to_poly ⟨γ, hγ⟩ _ zero_mem_V).symm.trans (p _ zero_mem_V))
    have := QuotientGroup.eq.1 (φ.injective (inj _ zero_mem_V e))
    rwa [inv_inv, mul_one] at this
  · have := monomial_to_poly (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

end fast_growing_bounds_algebraic.pair_factorization_definitions.conjugation_graded_scaling
