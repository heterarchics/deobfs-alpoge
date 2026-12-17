module

public import Proofs.simplex_volume_bounds
import Proofs.support_conjugation_identities

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : finite_strict_complete_distance.{0} (peirce_condition p)} {c : ℕ}

def bounded_strip_region (p : ℕ) (j s : B → ℕ) : Type :=
  {I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) // ∀ β, graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β ≤ s β}
instance (j s : B → ℕ) : Fintype (bounded_strip_region p j s) := (finite_weight_fiber p (Fact.out : p.Prime).pos j s).fintype
def analytic_eval_hom {s : B → ℕ} (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (x : bounded_strip_region p j s → M.tomatroid_structure_entropy_decomposition_determinant_4.W) : M.tomatroid_structure_entropy_decomposition_determinant_4.W :=
  ∑ I, graded_ideal_witt_constructions.ev (peirce_condition p) (shifted_j j) ξ (MvPolynomial.monomial I.1 1) • x I
theorem finsupp_vanishing_from_evaluation {V : Type} [AddCommGroup V] [Module (peirce_condition p) V]
    (x : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ V)
    (h : ∀ ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p), (x.sum fun I v => graded_ideal_witt_constructions.ev (peirce_condition p) (shifted_j j)
        ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 :=
  twisted_sum_maps.shift_determines_element (p := p) fun ξ => (h ξ).trans (map_zero _).symm
theorem component_in_span_of_evaluations {V : Type} [AddCommGroup V] [Module (peirce_condition p) V] (x : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j
    j) →₀ V) (J : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) :
    x J ∈ Submodule.span (peirce_condition p) (Set.range fun ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p) =>
      x.sum fun I v => graded_ideal_witt_constructions.ev (peirce_condition p) (shifted_j j) ξ (MvPolynomial.monomial I 1) • v) :=
  twisted_sum_maps.finsupp_eval_mem_submodule (p := p) LinearMap.id (fun ξ => Submodule.subset_span
      (Set.mem_range_self ξ)) J
private def ext {s : B → ℕ} (x : bounded_strip_region p j s → M.tomatroid_structure_entropy_decomposition_determinant_4.W) : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_4.W :=
    ∑ I, Finsupp.single I.1 (x I)
private theorem ext_evaluation_commutes {s : B → ℕ} (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (x : bounded_strip_region p j s → M.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    twisted_sum_maps.smul_linear_map ξ (ext x) = analytic_eval_hom ξ x := by
  simp [ext, analytic_eval_hom, twisted_sum_maps.smul_linear_map_single]
private theorem ext_roundtrip {s : B → ℕ} (x : bounded_strip_region p j s → M.tomatroid_structure_entropy_decomposition_determinant_4.W) (I : bounded_strip_region p j s) : ext x I.1 = x I :=
    by
  rw [ext, Finsupp.finsetSum_apply, Finset.sum_eq_single I
    (fun b _ hb => Finsupp.single_eq_of_ne fun e => hb (Subtype.ext e.symm)) (by simp)]
  exact Finsupp.single_eq_same
private theorem ext_vanishes_on_non_dominant_index {s : B → ℕ} (x : bounded_strip_region p j s → M.tomatroid_structure_entropy_decomposition_determinant_4.W)
    {I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)}
    (hI : ¬ ∀ β, graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β ≤ s β) : ext x I = 0 := by
  simp only [ext, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  exact Finset.sum_eq_zero fun b _ => if_neg fun (e : b.1 = I) => hI (e ▸ b.2)
theorem evaluation_determines_zero {s : B → ℕ} {x : bounded_strip_region p j s → M.tomatroid_structure_entropy_decomposition_determinant_4.W} (h : ∀ ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p),
    analytic_eval_hom ξ x = 0) : x = 0 := by
  funext I
  rw [← ext_roundtrip x I, finsupp_vanishing_from_evaluation (ext x) fun ξ => (ext_evaluation_commutes ξ x).trans (h ξ)]
  rfl
open Classical in
def algebraic_cocycle_data.digit_weighted_with_piecewise_gamma (w : algebraic_cocycle_data M j c) (s d : B → ℕ) : Matrix (bounded_strip_region p j s) (bounded_strip_region p j s) M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra :=
  Matrix.diagonal fun I => w.G.probability_x {h | ∀ β, h β * p ^ j β + s β = d β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I.1 β}

structure filtered_module_data (w : algebraic_cocycle_data M j c) (s : B → ℕ) where
  𝕄 : M.Sub (bounded_strip_region p j fun β => s β + c * p ^ j β)
  τ : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ Matrix (bounded_strip_region p j fun β => s β + c * p ^ j β) (bounded_strip_region p j fun β => s
      β + c * p ^ j β) M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra
  base : ∀ x, (∀ I, ¬ (∀ β, graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  lift_matrix_invariance : ∀ J, 𝕄.sub_map_matrix (τ J) ≤ 𝕄
  zero : ∀ x ∈ 𝕄.1, matrix_linear_map_algebraic_endomorphism_submodule (τ 0) x = x
  val : ∀ x ∈ 𝕄.1, ∀ ξ ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p),
    analytic_eval_hom ξ (τ.sum fun J t => graded_ideal_witt_constructions.ev (peirce_condition p) (shifted_j j) ε (MvPolynomial.monomial J 1) •
                      matrix_linear_map_algebraic_endomorphism_submodule t x) =
      ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (analytic_eval_hom (ξ + ε) x)
  adjusted_value : ∀ d, 𝕄.sub_map_matrix (w.digit_weighted_with_piecewise_gamma _ d) ≤ 𝕄
  hom : ∀ x ∈ 𝕄.1, ∀ J d, matrix_linear_map_algebraic_endomorphism_submodule (τ J) (matrix_linear_map_algebraic_endomorphism_submodule (w.digit_weighted_with_piecewise_gamma _ d) x) = matrix_linear_map_algebraic_endomorphism_submodule (w.digit_weighted_with_piecewise_gamma _ (d +
      graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p J)) (matrix_linear_map_algebraic_endomorphism_submodule (τ J) x)

section Proof
open twisted_sum_maps
variable (w : algebraic_cocycle_data M j c) {b : B → ℕ}

private theorem diagonal_matrix_action_unitary_approximation_setup {_ : DecidableEq (bounded_strip_region p j b)} (f : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra)
    (x : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W)
    (I : bounded_strip_region p j b) : matrix_linear_map_algebraic_endomorphism_submodule (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [matrix_endomorphism_apply, Finset.sum_eq_single I
    (fun i _ hi => by simp [Matrix.diagonal_apply_ne _ hi.symm]) (by simp),
        Matrix.diagonal_apply_eq]
private def cauchy_approximation (x : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    Matrix (bounded_strip_region p j b) (bounded_strip_region p j b) M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra →ₗ[peirce_condition p] (bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) where
  toFun t := matrix_linear_map_algebraic_endomorphism_submodule t x
  map_add' t t' := by
    funext I
    simp [matrix_endomorphism_apply, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [matrix_endomorphism_apply, Finset.smul_sum]

variable (b) in
open Classical in
private def delta_i : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ Matrix (bounded_strip_region p j b) (bounded_strip_region p j b) M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra :=
  Finsupp.onFinset (Finset.univ.biUnion fun I : bounded_strip_region p j b => (vec_single_of_vanishing w I.1).support)
    (fun J => Matrix.of fun I' I => vec_single_of_vanishing w I.1 J I'.1) fun J h => by
      by_contra left_kernel_of_one_minus_eps
      refine h (Matrix.ext fun I' I => ?_)
      have : vec_single_of_vanishing w I.1 J = 0 := by
        by_contra kernel_nonzero
        exact left_kernel_of_one_minus_eps (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 kernel_nonzero⟩)
      rw [Matrix.of_apply, this]
      rfl
private theorem equals_unitary_approximation_setup (J : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) (I' I : bounded_strip_region p j b) : delta_i w b J I' I =
    vec_single_of_vanishing w I.1 J I'.1 := rfl

private def trace_norm_weight (ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) : Module.End (peirce_condition p) (bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) :=
    matrix_linear_map_algebraic_endomorphism_submodule (smul_linear_map ε (delta_i w b))

private theorem frobenius_endomorphism_expansion (ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (x : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) : trace_norm_weight w ε x =
    (delta_i w b).sum fun J t => graded_ideal_witt_constructions.ev (peirce_condition p) (shifted_j j) ε (MvPolynomial.monomial J 1) •
        matrix_linear_map_algebraic_endomorphism_submodule t x := by
  change cauchy_approximation x (smul_linear_map ε (delta_i w b)) = _
  rw [smul_linear_map_apply_sum, map_finsuppSum]
  simp only [map_smul]
  rfl

private def submodule_apply_linear_map (v : M.tomatroid_structure_entropy_decomposition_determinant_4.W) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra →ₗ[peirce_condition p] M.tomatroid_structure_entropy_decomposition_determinant_4.W :=
  LinearMap.applyₗ v ∘ₗ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra.val.toLinearMap

private def int_valuation (ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (y : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_4.W :=
  ∑ I, Finsupp.mapRange (submodule_apply_linear_map (y I)) (map_zero _) (smul_linear_map ε (vec_single_of_vanishing w I.1))

private theorem frobenius_finsupp_coefficient_unitary_approximation_setup_3 (ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (y : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) (I' :
    graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) :
    int_valuation w ε y I' = ∑ I, (smul_linear_map ε (vec_single_of_vanishing w I.1) I').1 (y I) := by
  simp only [int_valuation, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.mapRange_apply]
  rfl

private theorem frobenius_twist_identity (ξ ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (y : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    smul_linear_map ξ (int_valuation w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (analytic_eval_hom (ξ + ε) y) := by
  simp only [int_valuation, analytic_eval_hom, map_sum, ← smul_linear_map_commutes_with_linear, iterated_shift_identity, map_smul]
  rfl

private theorem frobenius_endomorphism_finsupp_agreement (ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (y : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W)
    (I' : bounded_strip_region p j b) : trace_norm_weight w ε y I' = int_valuation w ε y I'.1 := by
  have e : ∀ I, smul_linear_map ε (delta_i w b) I' I = smul_linear_map ε (vec_single_of_vanishing w I.1) I'.1 := fun I => by
    change Matrix.entryLinearMap (peirce_condition p) _ I' I (smul_linear_map ε (delta_i w b)) =
      Finsupp.lapply (R := peirce_condition p) I'.1 (smul_linear_map ε (vec_single_of_vanishing w I.1))
    rw [smul_linear_map_commutes_with_linear, smul_linear_map_commutes_with_linear]
    congr 1
    ext
    simp [equals_unitary_approximation_setup]
  simp only [trace_norm_weight, matrix_endomorphism_apply, e, frobenius_finsupp_coefficient_unitary_approximation_setup_3]

private theorem frobenius_end_unique {ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)} {y z : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W}
    (h : ∀ ξ, analytic_eval_hom ξ z = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (analytic_eval_hom (ξ + ε) y)) : trace_norm_weight w ε y = z := by
  have e : int_valuation w ε y = ext z := shift_determines_element (p := p) fun ξ => by rw [frobenius_twist_identity, ext_evaluation_commutes, h]
  funext I'
  rw [frobenius_endomorphism_finsupp_agreement, e, ext_roundtrip]

private theorem frobenius_at_zero_is_identity (y : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) : matrix_linear_map_algebraic_endomorphism_submodule (delta_i w b 0) y = y := by
  have := frobenius_end_unique w (ε := 0) (y := y) (z := y) fun ξ => by simp
  rwa [trace_norm_weight, smul_linear_map_zero] at this

private theorem evaluation_additive_unitary_approximation_setup_3 (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (x y : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) : analytic_eval_hom ξ (x
    + y) = analytic_eval_hom ξ x + analytic_eval_hom ξ y := by
  simp [analytic_eval_hom, smul_add, Finset.sum_add_distrib]
private theorem evaluation_smul_linear (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (r : peirce_condition p) (x : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    analytic_eval_hom ξ (r • x) = r • analytic_eval_hom ξ x := by
  rw [analytic_eval_hom, analytic_eval_hom, Finset.smul_sum]
  exact Finset.sum_congr rfl fun I _ => smul_comm _ _ _

variable (b) in
private def nilpotent_vector_in_span : Submodule (peirce_condition p) (bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) where
  carrier := {y | ∀ ξ ε, analytic_eval_hom ξ (trace_norm_weight w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (analytic_eval_hom (ξ + ε) y)}
  add_mem' hx hy ξ ε := by rw [map_add, evaluation_additive_unitary_approximation_setup_3, evaluation_additive_unitary_approximation_setup_3, map_add, hx, hy]
  zero_mem' ξ ε := by simp [analytic_eval_hom]
  smul_mem' r x hx ξ ε := by rw [map_smul, evaluation_smul_linear, evaluation_smul_linear, map_smul, hx]

private theorem evaluation_frobenius_compatibility {y : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W} (hy : y ∈ nilpotent_vector_in_span w b)
    (ξ ε ε' : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) :
    analytic_eval_hom ξ (trace_norm_weight w (ε' + ε) y) = ((w.U ξ)⁻¹ * w.U (ξ + ε')).1.1 (analytic_eval_hom (ξ + ε') (trace_norm_weight w ε y)) := by
  rw [hy ξ, hy (ξ + ε'), ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul,
    mul_assoc, mul_inv_cancel_left, add_assoc]

private theorem frobenius_additive_unitary_approximation_setup {y : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W} (hy : y ∈ nilpotent_vector_in_span w b)
    (ε ε' : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) :
    trace_norm_weight w ε' (trace_norm_weight w ε y) = trace_norm_weight w (ε' + ε) y :=
  frobenius_end_unique w fun ξ => evaluation_frobenius_compatibility w hy ξ ε ε'

private theorem symm_membership_iff {N : Submodule (peirce_condition p) (bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W)} {y : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W}
    (h : ∀ ε, trace_norm_weight w ε y ∈ N) (J : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) : matrix_linear_map_algebraic_endomorphism_submodule (delta_i w b J) y ∈ N :=
  finsupp_eval_mem_submodule (p := p) (cauchy_approximation y) h J

private theorem bounded_support_in_module {s : B → ℕ} (hb : ∀ β, s β + c * p ^ j β ≤ b β) {y : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W}
    (hy : ∀ I, ¬ (∀ β, graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I.1 β ≤ s β) → y I = 0) : y ∈ nilpotent_vector_in_span w b := fun ξ ε => by
  have e : ext (trace_norm_weight w ε y) = int_valuation w ε y := Finsupp.ext fun I' => by
    by_cases hI' : ∀ β, graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I' β ≤ b β
    · exact (ext_roundtrip _ ⟨I', hI'⟩).trans (frobenius_endomorphism_finsupp_agreement w ε y ⟨I', hI'⟩)
    rw [ext_vanishes_on_non_dominant_index _ hI', frobenius_finsupp_coefficient_unitary_approximation_setup_3]
    refine (Finset.sum_eq_zero fun I _ => ?_).symm
    by_cases hs : ∀ β, graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I.1 β ≤ s β
    · obtain ⟨β, hβ⟩ := not_forall.1 hI'
      have h0 := smul_linear_map_mem_submodule (N := ⊥) (Finsupp.lapply (R := peirce_condition p) I') (x := vec_single_of_vanishing w I.1) (fun J => by
        rw [Finsupp.lapply_apply, shifted_monomial_vanishes w (β := β) (by have := hs β; have := hb β; omega)];
            exact zero_mem _) ε
      rw [← Finsupp.lapply_apply (R := peirce_condition p), (Submodule.mem_bot _).1 h0]
      rfl
    rw [hy I hs, map_zero]
  rw [← ext_evaluation_commutes, e, frobenius_twist_identity]

open Classical in
private theorem linear_map_composition_identity_unitary_approximation_setup (J : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) (d : B → ℕ) (x : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    matrix_linear_map_algebraic_endomorphism_submodule (w.digit_weighted_with_piecewise_gamma b d) (matrix_linear_map_algebraic_endomorphism_submodule (delta_i w b J) x) = matrix_linear_map_algebraic_endomorphism_submodule (delta_i w b J) fun I =>
      (w.G.probability_x {h | ∀ β, h β * p ^ j β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p J β + b β =
        d β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I.1 β}).1 (x I) := by
  funext I'
  rw [algebraic_cocycle_data.digit_weighted_with_piecewise_gamma, diagonal_matrix_action_unitary_approximation_setup]
  simp only [matrix_endomorphism_apply, map_sum, equals_unitary_approximation_setup]
  refine Finset.sum_congr rfl fun I _ => (LinearMap.congr_fun (congrArg Subtype.val
    (adjoint_invariance_under w.G fun h' h kernel_nonzero => forall_congr' fun β => ?_)) (x I)).symm
  have := carry_relation w kernel_nonzero β
  omega

open Classical in
private def small (M : finite_strict_complete_distance.{0} (peirce_condition p)) (s b : B → ℕ) : M.Sub (bounded_strip_region p j b) :=
  Sub.sub_map_matrix (Matrix.diagonal fun I : bounded_strip_region p j b =>
    if ∀ β, graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I.1 β ≤ s β then 1 else 0) ⊤

private theorem small_submodule_membership {s : B → ℕ} {x : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W} :
    x ∈ (small M s b).1 ↔ ∀ I, ¬ (∀ β, graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I.1 β ≤ s β) → x I = 0 := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun I => ?_⟩⟩
  · rintro ⟨z, -, rfl⟩ I hI
    rw [diagonal_matrix_action_unitary_approximation_setup, if_neg hI]
    rfl
  rw [diagonal_matrix_action_unitary_approximation_setup]
  split_ifs with hI
  · rfl
  exact (h I hI).symm

variable (b) in
private def small_truncation_span (s : B → ℕ) : M.Sub (bounded_strip_region p j b) :=
  (delta_i w b).support.sup fun J => (small M s b).sub_map_matrix (delta_i w b J)

private theorem small_maps_into_target {s : B → ℕ} {x : bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W} (hx : x ∈ (small M s b).1)
    (J : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) : matrix_linear_map_algebraic_endomorphism_submodule (delta_i w b J) x ∈ (small_truncation_span w b s).1 := by
  by_cases left_kernel_of_one_minus_eps : J ∈ (delta_i w b).support
  · exact Finset.le_sup (f := fun J => (small M s b).sub_map_matrix (delta_i w b J)) left_kernel_of_one_minus_eps ⟨x, hx, rfl⟩
  rw [Finsupp.notMem_support_iff.1 left_kernel_of_one_minus_eps]
  convert (small_truncation_span w b s).1.zero_mem
  funext I
  simp [matrix_endomorphism_apply]

private theorem small_submodule_minimality {s : B → ℕ} {N : Submodule (peirce_condition p) (bounded_strip_region p j b → M.tomatroid_structure_entropy_decomposition_determinant_4.W)}
    (h : ∀ x ∈ (small M s b).1, ∀ J, matrix_linear_map_algebraic_endomorphism_submodule (delta_i w b J) x ∈ N) : (small_truncation_span w b s).1 ≤ N :=
  Finset.sup_induction (p := fun A : M.Sub _ => A.1 ≤ N) bot_le (fun _ h₁ _ h₂ => sup_le h₁ h₂)
    fun J _ => by rintro _ ⟨x, hx, rfl⟩; exact h x hx J
end Proof

theorem equiv_basis_exists (w : algebraic_cocycle_data M j c) (s : B → ℕ) : Nonempty (filtered_module_data w s) := by
  have hf : ∀ {x}, x ∈ (small M s fun β => s β + c * p ^ j β).1 → x ∈ nilpotent_vector_in_span w _ :=
    fun hx => bounded_support_in_module w (fun _ => le_rfl) (small_submodule_membership.1 hx)
  have h_good_regime : (small_truncation_span w _ s).1 ≤ nilpotent_vector_in_span w _ :=
    small_submodule_minimality w fun x hx => symm_membership_iff w fun ε ξ ε' => by rw [frobenius_additive_unitary_approximation_setup w (hf hx), evaluation_frobenius_compatibility w (hf hx)]
  refine ⟨⟨small_truncation_span w _ s, delta_i w _, fun x hx => ?_, fun J => ?_, fun x _ => frobenius_at_zero_is_identity w x,
    fun x hx ξ ε => ?_, fun d => ?_, fun x _ J d => ?_⟩⟩
  · have := small_maps_into_target w (small_submodule_membership.2 hx) 0
    rwa [frobenius_at_zero_is_identity] at this
  · refine Submodule.map_le_iff_le_comap.2 (small_submodule_minimality w fun x hx J' => symm_membership_iff w (fun ε => ?_) J')
    refine Submodule.mem_comap.2 (symm_membership_iff w (fun ε' => ?_) J)
    rw [frobenius_additive_unitary_approximation_setup w (hf hx)]
    exact twisted_sum_maps.smul_linear_map_mem_submodule (cauchy_approximation x) (small_maps_into_target w hx) _
  · rw [← frobenius_endomorphism_expansion]
    exact h_good_regime hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (small_submodule_minimality w fun x hx J => ?_)
    rw [Submodule.mem_comap, linear_map_composition_identity_unitary_approximation_setup]
    exact small_maps_into_target w (small_submodule_membership.2 fun I hI => by rw [small_submodule_membership.1 hx I hI, map_zero]) J
  rw [linear_map_composition_identity_unitary_approximation_setup]
  refine congrArg (matrix_linear_map_algebraic_endomorphism_submodule (delta_i w _ J)) (funext fun I => ?_)
  rw [algebraic_cocycle_data.digit_weighted_with_piecewise_gamma, diagonal_matrix_action_unitary_approximation_setup]
  refine congrArg (fun S => (w.G.probability_x S).1 (x I)) (Set.ext fun h => ?_)
  simp only [Set.mem_setOf_eq, Pi.add_apply]
  exact forall_congr' fun β => by omega

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
