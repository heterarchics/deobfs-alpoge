import Proofs.teichmuller_matrix_approximation
import Proofs.witt_vector_teichmuller_2
import Proofs.witt_vector_functional_properties
import Proofs.teichmuller_frobenius_bounds

section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (witt_congruence_pair units_to_order_iso filtration_pair)

namespace row_update_property

variable {p : ℕ} [Fact p.Prime]

open elementary_row_addition

theorem witt_vector_distinct_eq_one {σ : Type} [DecidableEq σ] (α γ : σ) :
    elementary_row_addition_matrix α γ (0 : witt_vector_over_Zp p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_row_addition_matrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [elementary_row_addition_matrix, Matrix.updateRow_ne hk]

theorem witt_vector_diagonal_commute {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
    (h : α ≠ γ) (i : ℕ)
    (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i) * Matrix.diagonal
        (Function.update 1 γ (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) *
        elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [elementary_row_addition_matrix, h, mul_comm]
    · simp [elementary_row_addition_matrix, Pi.single_apply, hl, h]
  · simp [elementary_row_addition_matrix, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem witt_vector_map_cast {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (elementary_row_addition_matrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → witt_vector_over_Zp p) =
        elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_row_addition_matrix, Pi.single_apply]
  · simp [elementary_row_addition_matrix, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem elementary_matrix_update_zmod {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → product_finite_type → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((elementary_row_addition_matrix α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [elementary_row_addition_matrix, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [elementary_row_addition_matrix, Matrix.one_apply, hk]

theorem row_operation_preserves_property_elementary_matrix_witt_vector {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {E : σ → product_finite_type → ZMod q}
    (hE : uniform_random_variable fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    uniform_random_variable fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k =>
      E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (probabilistic_independence_bounds.equiv_preserves_independence_probabilistic_independence_bounds f)

end row_update_property

open row_update_property elementary_row_addition in
theorem row_update_property_holds : row_update_property := by
  intro lim h_intro_11 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t kernel_nonzero hE h_pos_zero_two
  show ξ E (elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : witt_vector_over_Zp p, matrix_submodule_retraction (elementary_row_addition_matrix α γ c) := fun c =>
    left_inverse_property.unit_det_implies _ (by rw [transvection_det_eq_one kernel_nonzero]; exact isUnit_one)
  have hU := row_operation_preserves_property_elementary_matrix_witt_vector hE kernel_nonzero ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := elementary_matrix_update_zmod (p := p) kernel_nonzero i E
  have int : ξ E (elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → product_finite_type → ZMod (p ^ n) => uniform_random_variable fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (elementary_row_addition_matrix α γ ((p : ℤ) ^ i)) 1 a hE hU'
        (left_inverse_property.unit_det_implies 1 (by simp))
    have e : 1 * (elementary_row_addition_matrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → witt_vector_over_Zp p) =
        elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i) := by
      rw [Matrix.one_mul, witt_vector_map_cast]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans
          (hR.shear_map E a α γ i 1 kernel_nonzero hE h_pos_zero_two)
  by_cases ht : t = 0
  · subst ht
    have e : elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, witt_vector_distinct_eq_one]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := Units.mk0 t ht
  have unit_type_decidable : WittVector.teichmuller p t = WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := rfl
  have diag : ∀ E' : σ → product_finite_type → ZMod (p ^ n), uniform_random_variable (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))))
          a = ζ E' a := by
    intro E' h_k_exists
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a
        (Function.update (1 : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) γ u) h_k_exists
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) γ u k : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
            probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := h_intro_11 lim p W n ζ ξ κ hn hp hex hR hT _ a
      (diagonal_teichmuller_approximation.det_diag_update_teichmuller_is_unit γ u) diag E _ hE
    (frame ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) *
      elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
      teichmuller_column_update_algebraic_number_theory_minkowski_3 γ u (elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i)) := by
    rw [← witt_vector_diagonal_commute kernel_nonzero i u, diagonal_teichmuller_approximation.matrix_mul_diag_update_eq_column_op]
  obtain ⟨N, keep, tor⟩ := hR.normalized_weyl_element E γ hE
  have h := tor (elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [unit_type_decidable]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| teichmuller_diagonal_matrix.p_adic_limit_unique
      lim N (keep a) _ h

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski

namespace teichmuller_unit_factorization

variable {p : ℕ} [Fact p.Prime]

theorem p_divides_zero_coeff_witt_vector {x : witt_vector_over_Zp p} (hx : x.coeff 0 = 0) : (p : witt_vector_over_Zp p) ∣ x := by
  have existence_of_differentiable_determinant_function : x ∈ RingHom.ker (WittVector.constantCoeff : witt_vector_over_Zp p →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at existence_of_differentiable_determinant_function

def witt_vector_unit_to_ring_unit {u : witt_vector_over_Zp p} (hu : IsUnit u) : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ :=
  (hu.map (WittVector.constantCoeff : witt_vector_over_Zp p →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).unit

theorem unit_lift_coeff_zero_eq_unit_coeff {u : witt_vector_over_Zp p} (hu : IsUnit u) : (witt_vector_unit_to_ring_unit hu : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) =
    u.coeff 0 := by
  simp [witt_vector_unit_to_ring_unit, WittVector.constantCoeff_apply]

def teichmuller_unit_complement {u : witt_vector_over_Zp p} (hu : IsUnit u) : witt_vector_over_Zp p :=
  WittVector.teichmuller p (((witt_vector_unit_to_ring_unit hu)⁻¹ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * u

theorem teichmuller_unit_factorization_2 {u : witt_vector_over_Zp p} (hu : IsUnit u) :
    WittVector.teichmuller p (witt_vector_unit_to_ring_unit hu : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * teichmuller_unit_complement hu = u := by
  rw [teichmuller_unit_complement, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem unit_lift_coeff_zero_is_one {u : witt_vector_over_Zp p} (hu : IsUnit u) : (teichmuller_unit_complement hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, teichmuller_unit_complement, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← unit_lift_coeff_zero_eq_unit_coeff hu,
        Units.inv_mul]

theorem unit_lift_minus_one_divisible_by_p {u : witt_vector_over_Zp p} (hu : IsUnit u) : (p : witt_vector_over_Zp p) ∣ teichmuller_unit_complement hu - 1 := by
  apply p_divides_zero_coeff_witt_vector
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      unit_lift_coeff_zero_is_one, sub_self]

theorem teichmuller_complement_is_unit {u : witt_vector_over_Zp p} (hu : IsUnit u) : IsUnit (teichmuller_unit_complement hu) :=
  ((witt_vector_unit_to_ring_unit hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem diagonal_unit_mul_preserves_property {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → witt_vector_over_Zp p}
    (boolean_component_weight : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w) :
                              matrix_submodule_retraction (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul,
        WittVector.constantCoeff_apply, boolean_component_weight, one_mul,
      WittVector.constantCoeff_apply]
  unfold matrix_submodule_retraction
  rw [hrows]
  exact hw

end teichmuller_unit_factorization

open teichmuller_unit_factorization in
theorem witt_vector_ghost_component_property_holds : teichmuller_unit_factorization := by
  intro h_intro_6 valuation_shift h_intro_8 h_identity_fixes_period p _ _ W n ζ ξ κ hn hp2 hex h_g_d_c hT A σ _ _ _ Z w a u morphism_evaluation_at_points hw hu
  classical
  set t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := fun α => witt_vector_unit_to_ring_unit (hu α)
  set v : σ → witt_vector_over_Zp p := fun α => teichmuller_unit_complement (hu α)
  have h_matrix_def : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) *
          (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc,
        teichmuller_unit_factorization_2]
  have h_nu_det_bounded : IsUnit (Matrix.diagonal fun α =>
      WittVector.teichmuller p (t α : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have diag_det_is_unit : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => teichmuller_complement_is_unit (hu α)
  rw [h_matrix_def, valuation_shift h_intro_6 p W n ζ ξ κ hn hp2 hex h_g_d_c hT _ a h_nu_det_bounded
      (fun E hE => h_intro_8 h_intro_6 p W n ζ ξ κ hn hp2 hex h_g_d_c hT E a t hE) Z _ morphism_evaluation_at_points
      (diagonal_unit_mul_preserves_property (fun α => unit_lift_coeff_zero_is_one (hu α)) hw),
    valuation_shift h_intro_6 p W n ζ ξ κ hn hp2 hex h_g_d_c hT _ a diag_det_is_unit
      (fun E hE => h_identity_fixes_period h_intro_6 p W n ζ ξ κ hn hp2 hex h_g_d_c hT E a v hE fun α =>
          unit_lift_minus_one_divisible_by_p (hu α)) Z w morphism_evaluation_at_points hw]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def vector_to_constant_matrix {A : Type} (r : A → witt_vector_over_Zp p) : Matrix Unit A (witt_vector_over_Zp p) := Matrix.of fun _ => r

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

def bounded_distance_condition : Prop := xi_predicate_quantifier fun ζ ξ κ => good_morphism_structure ζ ξ κ → ∀ l, perturbation_bound_witt_vector_teichmuller_main_properties ξ l →
    lipschitz_condition_algebraic_number_theory_minkowski ξ l

def sparse_matrix_entropy_witt_vector : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ κ => good_morphism_structure ζ ξ κ →
  ∀ κ₁ l, minkowski_functional_axioms ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → product_finite_type → ZMod (p ^ n)) (V : B → product_finite_type → ZMod (p ^ n)),
    uniform_random_variable (fun ω α => Sum.elim Z V α ω) → uniform_random_variable (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, tor_semi_invariance_property ζ ξ (Sum.elim Z V) (.inr b) N ∧
        tor_semi_invariance_property ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (pair_indicator_matrix_entry b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (pair_indicator_matrix_entry b k c t) (Pi.single ((), j) 1)) ≤
            4 * l * √(probabilistic_independence_bounds.H fun ω => Z k ω - Z' k ω)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.algebraic_number_theory_minkowski

def teichmuller_approximation_congruence : Prop := p_adic_separation_and_convergence → witt_vector_teichmuller_approximation → indicator_matrix_construction → sparse_matrix_entropy_witt_vector →
  xi_predicate_quantifier fun ζ ξ κ => good_morphism_structure ζ ξ κ → ∀ κ₁ l, minkowski_functional_axioms ζ κ κ₁ l → perturbation_bound_witt_vector_teichmuller_main_properties ξ l

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open bounded_height_framework.algebraic_number_theory_minkowski

theorem digit_reduction_to (digits : witt_vector_teichmuller_approximation) (local_existence_main : indicator_matrix_construction) (leaf : sparse_matrix_entropy_witt_vector)
    (vector_to_constant_matrix : teichmuller_approximation_congruence) (reduce : bounded_distance_condition) : bounded_ratio_implication_algebraic_number_theory_minkowski := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (vector_to_constant_matrix lim digits local_existence_main leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

namespace bounded_distance_condition

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n}
  {ξ : morphism_family_type W n} {κ : ℝ}

theorem dist_single_bound_distance_bound_single_weighted_vectors (rule : good_morphism_structure ζ ξ κ) {l : ℝ≥0} (one : perturbation_bound_witt_vector_teichmuller_main_properties ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → product_finite_type → ZMod (p ^ n))
        (w : Matrix σ A (witt_vector_over_Zp p))
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) (hZ' : uniform_random_variable fun ω α => Z' α ω) (hw : matrix_submodule_retraction w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have neighbor_set_def : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have kernel_nonzero : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne kernel_nonzero 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) =
        (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : matrix_submodule_retraction (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ morphism_evaluation_at_points hw neighbor_set_def, rule.sub Z' w i _ hZ' hw neighbor_set_def, restrict]
  exact one Z Z' _ x.2 morphism_evaluation_at_points hZ' frame

theorem xi_vanishes_at_zero (rule : good_morphism_structure ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (hY : uniform_random_variable fun ω α => Y α ω)
    (hw : matrix_submodule_retraction w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem tree_dist_le_step_dist (rule : good_morphism_structure ζ ξ κ) {l : ℝ≥0} (one : perturbation_bound_witt_vector_teichmuller_main_properties ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p))
        (a : σ × Fin n → ℝ≥0)
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) (hZ' : uniform_random_variable fun ω α => Z' α ω) (hw : matrix_submodule_retraction w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, xi_vanishes_at_zero rule Z w morphism_evaluation_at_points hw, xi_vanishes_at_zero rule Z' w hZ' hw, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ morphism_evaluation_at_points hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ morphism_evaluation_at_points hw,
          rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (normed_smul_metric_space.shift_isometry _ _ _ _).trans ?_
      rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
          a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (dist_single_bound_distance_bound_single_weighted_vectors rule one Z Z' w morphism_evaluation_at_points hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end bounded_distance_condition

theorem lipschitz_encoding_implication : bounded_distance_condition := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a morphism_evaluation_at_points hZ' hw
  exact bounded_distance_condition.tree_dist_le_step_dist rule one Z Z' w a morphism_evaluation_at_points hZ' hw

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end
