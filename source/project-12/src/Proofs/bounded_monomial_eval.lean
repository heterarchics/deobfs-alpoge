module

public import Proofs.simplex_volume_bounds
import Proofs.pi_support_decomposition

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {c : ℕ}

def bounded_monomial_support (p : ℕ) (j s : B → ℕ) : Type := {I : graded_ideal_witt_constructions.grid_index_type (shifted_j j) // ∀ β, graded_ideal_witt_constructions.level_weight p I β ≤ s β}
instance (j s : B → ℕ) : Fintype (bounded_monomial_support p j s) := (weight_finite p (Fact.out : p.Prime).pos j s).fintype
def evaluate_bounded_monomials {s : B → ℕ} (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (x : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W) : M.tomatroid_structure_entropy_decomposition_determinant_2.W :=
  ∑ I, graded_ideal_witt_constructions.ev (alg_closure_zmod_p_unitary_approximation_setup p) (shifted_j j) ξ (MvPolynomial.monomial I.1 1) • x I
theorem finsupp_vanishing_from_evaluations {V : Type} [AddCommGroup V] [Module (alg_closure_zmod_p_unitary_approximation_setup p) V] (x : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ V)
    (h : ∀ ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p), (x.sum fun I v => graded_ideal_witt_constructions.ev (alg_closure_zmod_p_unitary_approximation_setup p) (shifted_j j) ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 := twisted_sum_maps.fin_support_ext_by_evaluations (p := p) fun ξ => (h ξ).trans (map_zero _).symm
theorem finsupp_coefficient_in_span {V : Type} [AddCommGroup V] [Module (alg_closure_zmod_p_unitary_approximation_setup p) V] (x : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ V) (J : graded_ideal_witt_constructions.grid_index_type (shifted_j j)) :
    x J ∈ Submodule.span (alg_closure_zmod_p_unitary_approximation_setup p) (Set.range fun ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p) =>
      x.sum fun I v => graded_ideal_witt_constructions.ev (alg_closure_zmod_p_unitary_approximation_setup p) (shifted_j j) ξ (MvPolynomial.monomial I 1) • v) :=
  twisted_sum_maps.taylor_coeff_in_submodule (p := p) LinearMap.id (fun ξ => Submodule.subset_span (Set.mem_range_self ξ)) J
private def ext {s : B → ℕ} (x : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W) : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_2.W := ∑ I, Finsupp.single I.1 (x I)
private theorem eval_ext_equals_direct {s : B → ℕ} (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (x : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W) : twisted_sum_maps.twisted_sum_map ξ (ext x) = evaluate_bounded_monomials ξ x := by
  simp only [ext, evaluate_bounded_monomials, map_sum, twisted_sum_maps.twisted_sum_map_single]
private theorem ext_recovers_function {s : B → ℕ} (x : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W) (I : bounded_monomial_support p j s) : ext x I.1 = x I := by
  rw [ext, Finsupp.finsetSum_apply, Finset.sum_eq_single I, Finsupp.single_eq_same]
  · exact fun I' _ hI' => Finsupp.single_eq_of_ne fun e => hI' (Subtype.ext e.symm)
  · exact fun h => absurd (Finset.mem_univ I) h
private theorem ext_zero_outside_bound {s : B → ℕ} (x : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W) {I : graded_ideal_witt_constructions.grid_index_type (shifted_j j)}
    (hI : ¬ ∀ β, graded_ideal_witt_constructions.level_weight p I β ≤ s β) : ext x I = 0 := by
  rw [ext, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun I' _ => Finsupp.single_eq_of_ne fun e => hI (e ▸ I'.2)
theorem evaluation_separates_points {s : B → ℕ} {x : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W} (h : ∀ ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p), evaluate_bounded_monomials ξ x = 0) : x = 0 := by
  have h0 : ext x = 0 := finsupp_vanishing_from_evaluations _ fun ξ => (eval_ext_equals_direct ξ x).trans (h ξ)
  funext I
  rw [← ext_recovers_function x I, h0]
  rfl
open Classical in
def algebraic_cocycle_data.sup_value (w : algebraic_cocycle_data M j c) (s d : B → ℕ) : Matrix (bounded_monomial_support p j s) (bounded_monomial_support p j s) M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra :=
  Matrix.diagonal fun I => w.G.probability_x {h | ∀ β, h β * p ^ j β + s β = d β + graded_ideal_witt_constructions.level_weight p I.1 β}

structure frobenius_data_unitary_approximation_setup (w : algebraic_cocycle_data M j c) (s : B → ℕ) where
  𝕄 : M.Sub (bounded_monomial_support p j fun β => s β + c * p ^ j β)
  τ : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ Matrix (bounded_monomial_support p j fun β => s β + c * p ^ j β) (bounded_monomial_support p j fun β => s β + c * p ^ j β) M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  base : ∀ x, (∀ I, ¬ (∀ β, graded_ideal_witt_constructions.level_weight p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  stab_u : ∀ J, 𝕄.sub_matrix_map (τ J) ≤ 𝕄
  zero : ∀ x ∈ 𝕄.1, matrix_linear_map_algebraic_endomorphism_submodule (τ 0) x = x
  val : ∀ x ∈ 𝕄.1, ∀ ξ ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p),
    evaluate_bounded_monomials ξ (τ.sum fun J t => graded_ideal_witt_constructions.ev (alg_closure_zmod_p_unitary_approximation_setup p) (shifted_j j) ε (MvPolynomial.monomial J 1) • matrix_linear_map_algebraic_endomorphism_submodule t x) =
      ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluate_bounded_monomials (ξ + ε) x)
  submodule_pi_construction : ∀ d, 𝕄.sub_matrix_map (w.sup_value _ d) ≤ 𝕄
  hom : ∀ x ∈ 𝕄.1, ∀ J d, matrix_linear_map_algebraic_endomorphism_submodule (τ J) (matrix_linear_map_algebraic_endomorphism_submodule (w.sup_value _ d) x) = matrix_linear_map_algebraic_endomorphism_submodule (w.sup_value _ (d + graded_ideal_witt_constructions.level_weight p J)) (matrix_linear_map_algebraic_endomorphism_submodule (τ J) x)

section Proof
open twisted_sum_maps
variable (w : algebraic_cocycle_data M j c) {b : B → ℕ}

private theorem diagonal_matrix_apply {_ : DecidableEq (bounded_monomial_support p j b)} (f : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (x : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W)
    (I : bounded_monomial_support p j b) : matrix_linear_map_algebraic_endomorphism_submodule (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [matrix_linear_map_apply_algebraic_endomorphism_submodule, Finset.sum_eq_single I (fun I' _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp),
    Matrix.diagonal_apply_eq]
private theorem degree_matrix_apply (d : B → ℕ) (x : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) (I : bounded_monomial_support p j b) : matrix_linear_map_algebraic_endomorphism_submodule (w.sup_value b d) x I =
    (w.G.probability_x {h | ∀ β, h β * p ^ j β + b β = d β + graded_ideal_witt_constructions.level_weight p I.1 β}).1 (x I) := by
  rw [algebraic_cocycle_data.sup_value, diagonal_matrix_apply]

private def frame_sum (x : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) :
    Matrix (bounded_monomial_support p j b) (bounded_monomial_support p j b) M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra →ₗ[alg_closure_zmod_p_unitary_approximation_setup p] (bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) where
  toFun t := matrix_linear_map_algebraic_endomorphism_submodule t x
  map_add' t t' := by
    funext I
    simp [matrix_linear_map_apply_algebraic_endomorphism_submodule, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [matrix_linear_map_apply_algebraic_endomorphism_submodule, Finset.smul_sum]

variable (b) in
open Classical in
private def galois_action_hom : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ Matrix (bounded_monomial_support p j b) (bounded_monomial_support p j b) M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra :=
  Finsupp.onFinset (Finset.univ.biUnion fun I : bounded_monomial_support p j b => (Sub_scaled w I.1).support)
    (fun J => Matrix.of fun I' I => Sub_scaled w I.1 J I'.1) fun J h => by
      by_contra left_kernel_of_one_minus_eps
      refine h (Matrix.ext fun I' I => ?_)
      have : Sub_scaled w I.1 J = 0 := by
        by_contra kernel_nonzero_3
        exact left_kernel_of_one_minus_eps (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 kernel_nonzero_3⟩)
      rw [Matrix.of_apply, this]
      rfl
private theorem finsupp_matrix_entry (J : graded_ideal_witt_constructions.grid_index_type (shifted_j j)) (I' I : bounded_monomial_support p j b) : galois_action_hom w b J I' I = Sub_scaled w I.1 J I'.1 := rfl

private def twentieth_root_of_J (ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) : Module.End (alg_closure_zmod_p_unitary_approximation_setup p) (bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) := matrix_linear_map_algebraic_endomorphism_submodule (twisted_sum_map ε (galois_action_hom w b))

private theorem frobenius_end_apply (ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (x : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) : twentieth_root_of_J w ε x =
    (galois_action_hom w b).sum fun J t => graded_ideal_witt_constructions.ev (alg_closure_zmod_p_unitary_approximation_setup p) (shifted_j j) ε (MvPolynomial.monomial J 1) • matrix_linear_map_algebraic_endomorphism_submodule t x := by
  change frame_sum x (twisted_sum_map ε (galois_action_hom w b)) = _
  rw [twisted_sum_map_apply, map_finsuppSum]
  simp only [map_smul]
  rfl

private def submodule_apply_linear_map (v : M.tomatroid_structure_entropy_decomposition_determinant_2.W) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra →ₗ[alg_closure_zmod_p_unitary_approximation_setup p] M.tomatroid_structure_entropy_decomposition_determinant_2.W :=
  LinearMap.applyₗ v ∘ₗ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra.val.toLinearMap

private def int_valuation (ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_2.W :=
  ∑ I, Finsupp.mapRange (submodule_apply_linear_map (y I)) (map_zero _) (twisted_sum_map ε (Sub_scaled w I.1))

private theorem frobenius_finsupp_coefficient_unitary_approximation_setup_2 (ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) (I' : graded_ideal_witt_constructions.grid_index_type (shifted_j j)) :
    int_valuation w ε y I' = ∑ I, (twisted_sum_map ε (Sub_scaled w I.1) I').1 (y I) := by
  rw [int_valuation, Finsupp.finsetSum_apply]
  rfl

private theorem frobenius_twist_identity (ξ ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) :
    twisted_sum_map ξ (int_valuation w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluate_bounded_monomials (ξ + ε) y) := by
  simp only [int_valuation, evaluate_bounded_monomials, map_sum, ← twisted_sum_map_commutes_with_linear_map, shifted_monomial_composition_identity, map_smul]
  rfl

private theorem frobenius_end_matches_finsupp (ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) (I' : bounded_monomial_support p j b) :
    twentieth_root_of_J w ε y I' = int_valuation w ε y I'.1 := by
  rw [frobenius_finsupp_coefficient_unitary_approximation_setup_2, twentieth_root_of_J, matrix_linear_map_apply_algebraic_endomorphism_submodule]
  refine Finset.sum_congr rfl fun I _ => ?_
  have e : Matrix.entryLinearMap (alg_closure_zmod_p_unitary_approximation_setup p) M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra I' I (twisted_sum_map ε (galois_action_hom w b)) =
      Finsupp.lapply (R := alg_closure_zmod_p_unitary_approximation_setup p) I'.1 (twisted_sum_map ε (Sub_scaled w I.1)) := by
    rw [twisted_sum_map_commutes_with_linear_map, twisted_sum_map_commutes_with_linear_map]
    exact congrArg (twisted_sum_map ε) (Finsupp.ext fun J => finsupp_matrix_entry w J I' I)
  exact congrArg (fun a : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra => a.1 (y I)) e

private theorem frobenius_end_unique {ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)} {y z : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W}
    (h : ∀ ξ, evaluate_bounded_monomials ξ z = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluate_bounded_monomials (ξ + ε) y)) : twentieth_root_of_J w ε y = z := by
  have e : int_valuation w ε y = ext z := fin_support_ext_by_evaluations (p := p) fun ξ => by rw [frobenius_twist_identity, eval_ext_equals_direct, h]
  funext I'
  rw [frobenius_end_matches_finsupp, e, ext_recovers_function]

private theorem shift_zero_is_identity_unitary_approximation_setup (y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) : twentieth_root_of_J w 0 y = y :=
  frobenius_end_unique w fun ξ => by rw [add_zero, inv_mul_cancel]; rfl

private theorem trunc_zero_is_identity (y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) : matrix_linear_map_algebraic_endomorphism_submodule (galois_action_hom w b 0) y = y := by
  rw [← twisted_sum_map_at_zero (p := p) (K := alg_closure_zmod_p_unitary_approximation_setup p) (galois_action_hom w b)]
  exact shift_zero_is_identity_unitary_approximation_setup w y

private theorem evaluation_additive_unitary_approximation_setup_2 (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (x y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) : evaluate_bounded_monomials ξ (x + y) = evaluate_bounded_monomials ξ x + evaluate_bounded_monomials ξ y := by
  simp only [evaluate_bounded_monomials, Pi.add_apply, smul_add, Finset.sum_add_distrib]
private theorem evaluation_smul_unitary_approximation_setup (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (r : alg_closure_zmod_p_unitary_approximation_setup p) (x : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) :
    evaluate_bounded_monomials ξ (r • x) = r • evaluate_bounded_monomials ξ x := by
  simp only [evaluate_bounded_monomials, Pi.smul_apply, Finset.smul_sum, smul_comm r]

variable (b) in
private def implies_sieve_eventually : Submodule (alg_closure_zmod_p_unitary_approximation_setup p) (bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) where
  carrier := {y | ∀ ξ ε, evaluate_bounded_monomials ξ (twentieth_root_of_J w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluate_bounded_monomials (ξ + ε) y)}
  add_mem' hx hy ξ ε := by rw [map_add, evaluation_additive_unitary_approximation_setup_2, evaluation_additive_unitary_approximation_setup_2, map_add, hx, hy]
  zero_mem' ξ ε := by simp [evaluate_bounded_monomials]
  smul_mem' r x hx ξ ε := by rw [map_smul, evaluation_smul_unitary_approximation_setup, evaluation_smul_unitary_approximation_setup, map_smul, hx]

private theorem shift_composition_unitary_approximation_setup {y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W} (hy : y ∈ implies_sieve_eventually w b) (ε ε' : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) :
    twentieth_root_of_J w ε' (twentieth_root_of_J w ε y) = twentieth_root_of_J w (ε' + ε) y := by
  refine frobenius_end_unique w fun ξ => ?_
  rw [hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem shift_preserves_equivariant {y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W} (hy : y ∈ implies_sieve_eventually w b) (ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) :
    twentieth_root_of_J w ε y ∈ implies_sieve_eventually w b := fun ξ ε' => by
  rw [shift_composition_unitary_approximation_setup w hy, hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem truncation_membership_from_shift {N : Submodule (alg_closure_zmod_p_unitary_approximation_setup p) (bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W)} {y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W}
    (h : ∀ ε, twentieth_root_of_J w ε y ∈ N) (J : graded_ideal_witt_constructions.grid_index_type (shifted_j j)) : matrix_linear_map_algebraic_endomorphism_submodule (galois_action_hom w b J) y ∈ N := taylor_coeff_in_submodule (p := p) (frame_sum y) h J

private theorem shift_membership_from_truncation {N : Submodule (alg_closure_zmod_p_unitary_approximation_setup p) (bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W)} {y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W}
    (h : ∀ J, matrix_linear_map_algebraic_endomorphism_submodule (galois_action_hom w b J) y ∈ N) (ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) : twentieth_root_of_J w ε y ∈ N := twisted_sum_map_mem_submodule (frame_sum y) h ε

private theorem bounded_support_is_equivariant {s : B → ℕ} (hb : ∀ β, s β + c * p ^ j β ≤ b β) {y : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W}
    (hy : ∀ I, ¬ (∀ β, graded_ideal_witt_constructions.level_weight p I.1 β ≤ s β) → y I = 0) : y ∈ implies_sieve_eventually w b := fun ξ ε => by
  rw [← frobenius_twist_identity, ← eval_ext_equals_direct]
  congr 1
  ext I'
  by_cases hI' : ∀ β, graded_ideal_witt_constructions.level_weight p I' β ≤ b β
  · exact (ext_recovers_function _ ⟨I', hI'⟩).trans (frobenius_end_matches_finsupp w ε y ⟨I', hI'⟩)
  rw [ext_zero_outside_bound _ hI', frobenius_finsupp_coefficient_unitary_approximation_setup_2]
  refine (Finset.sum_eq_zero fun I _ => ?_).symm
  by_cases hI : ∀ β, graded_ideal_witt_constructions.level_weight p I.1 β ≤ s β
  · obtain ⟨β, hβ⟩ := not_forall.1 hI'
    have hlt : graded_ideal_witt_constructions.level_weight p I.1 β + c * p ^ j β < graded_ideal_witt_constructions.level_weight p I' β := by have := hI β; have := hb β; omega
    have h0 : twisted_sum_map ε (Sub_scaled w I.1) I' = 0 :=
      twisted_sum_map_mem_submodule (N := ⊥) (Finsupp.lapply (R := alg_closure_zmod_p_unitary_approximation_setup p) I') (fun J => shifted_monomial_vanishing w hlt J) ε
    rw [h0]
    rfl
  · rw [hy I hI, map_zero]

open Classical in
private theorem truncation_composition_formula (J : graded_ideal_witt_constructions.grid_index_type (shifted_j j)) (d : B → ℕ) (x : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W) :
    matrix_linear_map_algebraic_endomorphism_submodule (w.sup_value b d) (matrix_linear_map_algebraic_endomorphism_submodule (galois_action_hom w b J) x) = matrix_linear_map_algebraic_endomorphism_submodule (galois_action_hom w b J) fun I =>
      (w.G.probability_x {h | ∀ β, h β * p ^ j β + graded_ideal_witt_constructions.level_weight p J β + b β = d β + graded_ideal_witt_constructions.level_weight p I.1 β}).1 (x I) := by
  funext I'
  rw [degree_matrix_apply, matrix_linear_map_apply_algebraic_endomorphism_submodule, matrix_linear_map_apply_algebraic_endomorphism_submodule, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, finsupp_matrix_entry]
  refine congrArg (fun a : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra => a.1 (x I)) (pi_conjugate_set_equivalence w.G fun h' h kernel_nonzero_3 => forall_congr' fun β => ?_).symm
  have := pi_nonzero_exponent_relation w kernel_nonzero_3 β
  omega

open Classical in
private def small (M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)) (s b : B → ℕ) : M.Sub (bounded_monomial_support p j b) :=
  Sub.sub_matrix_map (Matrix.diagonal fun I : bounded_monomial_support p j b => if ∀ β, graded_ideal_witt_constructions.level_weight p I.1 β ≤ s β then 1 else 0) ⊤

private theorem small_membership_iff {s : B → ℕ} {x : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W} :
    x ∈ (small M s b).1 ↔ ∀ I, ¬ (∀ β, graded_ideal_witt_constructions.level_weight p I.1 β ≤ s β) → x I = 0 := by
  constructor
  · rintro ⟨y, -, rfl⟩ I hI
    rw [diagonal_matrix_apply, ite_eq_right hI]
    rfl
  · refine fun h => ⟨x, trivial, funext fun I => ?_⟩
    rw [diagonal_matrix_apply]
    split_ifs with hI
    · rfl
    · exact (h I hI).symm

variable (b) in
private def small_truncation_span (s : B → ℕ) : M.Sub (bounded_monomial_support p j b) :=
  (galois_action_hom w b).support.sup fun J => (small M s b).sub_matrix_map (galois_action_hom w b J)

private theorem truncation_small_in_span {s : B → ℕ} {x : bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W} (hx : x ∈ (small M s b).1)
    (J : graded_ideal_witt_constructions.grid_index_type (shifted_j j)) : matrix_linear_map_algebraic_endomorphism_submodule (galois_action_hom w b J) x ∈ (small_truncation_span w b s).1 := by
  by_cases left_kernel_of_one_minus_eps : J ∈ (galois_action_hom w b).support
  · exact Finset.le_sup (f := fun J => (small M s b).sub_matrix_map (galois_action_hom w b J)) left_kernel_of_one_minus_eps ⟨x, hx, rfl⟩
  · change frame_sum x (galois_action_hom w b J) ∈ _
    rw [Finsupp.notMem_support_iff.1 left_kernel_of_one_minus_eps, map_zero]
    exact zero_mem _

private theorem small_truncation_span_minimal {s : B → ℕ} {N : Submodule (alg_closure_zmod_p_unitary_approximation_setup p) (bounded_monomial_support p j b → M.tomatroid_structure_entropy_decomposition_determinant_2.W)}
    (h : ∀ x ∈ (small M s b).1, ∀ J, matrix_linear_map_algebraic_endomorphism_submodule (galois_action_hom w b J) x ∈ N) : (small_truncation_span w b s).1 ≤ N := by
  refine Finset.sup_induction (p := fun A : M.Sub (bounded_monomial_support p j b) => A.1 ≤ N) bot_le
    (fun _ hA _ hA' => sup_le hA hA') fun J _ => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx J
end Proof

theorem exists_equiv_of_measurable (w : algebraic_cocycle_data M j c) (s : B → ℕ) : Nonempty (frobenius_data_unitary_approximation_setup w s) := by
  have h_good_regime : ∀ x ∈ (small M s fun β => s β + c * p ^ j β).1, x ∈ implies_sieve_eventually w _ := fun x hx =>
    bounded_support_is_equivariant w (fun _ => le_rfl) (small_membership_iff.1 hx)
  refine ⟨⟨small_truncation_span w _ s, galois_action_hom w _, fun x hx => ?_, fun J => ?_, fun x _ => trunc_zero_is_identity w x, fun x hx ξ ε => ?_,
    fun d => ?_, fun x _ J d => ?_⟩⟩
  · rw [← trunc_zero_is_identity w x]
    exact truncation_small_in_span w (small_membership_iff.2 hx) 0
  · refine Submodule.map_le_iff_le_comap.2 (small_truncation_span_minimal w fun x hx => truncation_membership_from_shift w fun ε => ?_)
    refine truncation_membership_from_shift w (fun ε' => ?_) J
    rw [shift_composition_unitary_approximation_setup w (h_good_regime x hx)]
    exact shift_membership_from_truncation w (truncation_small_in_span w hx) _
  · rw [← frobenius_end_apply]
    exact small_truncation_span_minimal w (fun x hx => truncation_membership_from_shift w (shift_preserves_equivariant w (h_good_regime x hx))) hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (small_truncation_span_minimal w fun x hx J => ?_)
    rw [Submodule.mem_comap, truncation_composition_formula]
    exact truncation_small_in_span w (small_membership_iff.2 fun I hI => by rw [small_membership_iff.1 hx I hI, map_zero]) J
  · rw [truncation_composition_formula]
    congr 1
    funext I
    rw [degree_matrix_apply]
    congr 3
    ext h
    refine forall_congr' fun β => ?_
    rw [Pi.add_apply]
    omega

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
