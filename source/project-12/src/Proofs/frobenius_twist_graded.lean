module

public import Proofs.bounded_monomial_eval
public import Proofs.quotient_module_embedding
public import Proofs.projection_idempotent_algebra

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem frobenius_twist_additive (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (x x' : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W) : evaluate_bounded_monomials ξ (x - x') = evaluate_bounded_monomials ξ x - evaluate_bounded_monomials ξ x' := by
  simp only [evaluate_bounded_monomials, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem frobenius_twist_injective {x x' : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W} (h : ∀ ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p), evaluate_bounded_monomials ξ x = evaluate_bounded_monomials ξ x') : x = x' :=
  sub_eq_zero.1 (evaluation_separates_points fun ξ => by rw [frobenius_twist_additive, h, sub_self])

theorem frobenius_twist_linear_map_compat (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (x : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W) :
    evaluate_bounded_monomials ξ (fun I => f.1 (x I)) = f.1 (evaluate_bounded_monomials ξ x) := by
  simp only [evaluate_bounded_monomials, map_sum, map_smul]

theorem frobenius_twist_preserves_sub {S : M.Sub Unit} {x : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) : (fun _ : Unit => evaluate_bounded_monomials ξ x) ∈ S.1 := by
  have sum := S.1.sum_mem (t := Finset.univ) fun I _ =>
    S.1.smul_mem (graded_ideal_witt_constructions.ev (alg_closure_zmod_p_unitary_approximation_setup p) (shifted_j j) ξ (MvPolynomial.monomial I.1 1)) (h I)
  exact Set.mem_of_eq_of_mem (funext fun _ => by simp only [evaluate_bounded_monomials, Finset.sum_apply, Pi.smul_apply]) sum

theorem frobenius_twist_grading_membership {ι : Type} (G : orthogonal_idempotent_decomposition_unitary_approximation_setup M ι) {H : Set ι} {x : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W}
    (h : ∀ ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p), (fun _ : Unit => evaluate_bounded_monomials ξ x) ∈ (G.sub_2 H).1) (I : bounded_monomial_support p j s) :
    (fun _ : Unit => x I) ∈ (G.sub_2 H).1 :=
  (mem_sub_eval G).2 (congrFun (frobenius_twist_injective fun ξ => (frobenius_twist_linear_map_compat ξ (G.probability_x H) x).trans ((mem_sub_eval G).1 (h ξ))) I)
end Values

section Degree
variable (w : algebraic_cocycle_data M j c) {s : B → ℕ}

theorem frobenius_degree_shift_formula (d : B → ℕ) (x : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W) (I : bounded_monomial_support p j s) : matrix_linear_map_algebraic_endomorphism_submodule (w.sup_value s d) x I =
    (w.G.probability_x {h | ∀ β, h β * p ^ j β + s β = d β + graded_ideal_witt_constructions.level_weight p I.1 β}).1 (x I) := by
  classical
  rw [matrix_linear_map_apply_algebraic_endomorphism_submodule, Finset.sum_eq_single I (fun I' _ hI => ?_) fun h => absurd (Finset.mem_univ I) h]
  · rw [algebraic_cocycle_data.sup_value, Matrix.diagonal_apply_eq]
  · rw [algebraic_cocycle_data.sup_value, Matrix.diagonal_apply_ne _ hI.symm]
    rfl

def frobenius_index_computation (I : bounded_monomial_support p j s) (h : B → ℕ) : B → ℕ := fun β => h β * p ^ j β + s β - graded_ideal_witt_constructions.level_weight p I.1 β

theorem evaluation_on_fiber_set (d : B → ℕ) (x : bounded_monomial_support p j s → M.tomatroid_structure_entropy_decomposition_determinant_2.W) (I : bounded_monomial_support p j s) :
    matrix_linear_map_algebraic_endomorphism_submodule (w.sup_value s d) x I = (w.G.probability_x {h | frobenius_index_computation I h = d}).1 (x I) := by
  have T_r_determine_point : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + graded_ideal_witt_constructions.level_weight p I.1 β} = {h | frobenius_index_computation I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, frobenius_index_computation, funext_iff]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [frobenius_degree_shift_formula, T_r_determine_point]

omit [Fintype B] [Fact p.Prime] in
theorem valuation_bounds_quotient_projection_lift (I : bounded_monomial_support p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ frobenius_index_computation I h β ∧ frobenius_index_computation I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  simp only [frobenius_index_computation]
  omega

variable {A : M.Sub (bounded_monomial_support p j s)} {r : ℝ} (Z : structure_submodule_embedding_data A r)

theorem exists_group_action_compatible_with_rep (hA : ∀ d, A.sub_matrix_map (w.sup_value s d) ≤ A) :
    ∃ G : orthogonal_idempotent_decomposition_unitary_approximation_setup Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = matrix_linear_map_algebraic_endomorphism_submodule (w.sup_value s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op (w.sup_value s d) (hA d)
  let D : Finset (B → ℕ) := Finset.image₂ frobenius_index_computation (Finset.univ : Finset (bounded_monomial_support p j s)) w.G.π.support
  have off : ∀ d, g d ≠ 0 → d ∈ D := fun d => Not.imp_symm fun hd => Z.lift_injective_on_rep fun y => funext fun I => by
    have zero : w.G.probability_x {h | frobenius_index_computation I h = d} = 0 := card_zero_of_unsatisfiable w.G fun h hh (e : frobenius_index_computation I h = d) =>
      hd (e ▸ Finset.mem_image₂_of_mem (Finset.mem_univ I) hh)
    rw [hg, evaluation_on_fiber_set, zero]
    exact (congrFun Z.rep.map_zero I).symm
  have mul : ∀ d d' y I, Z.rep ((g d * g d').1 y) I =
      (w.G.probability_x ({h | frobenius_index_computation I h = d} ∩ {h | frobenius_index_computation I h = d'})).1 (Z.rep y I) := fun d d' y I => by
    rw [← projection_idempotent_intersection, ← evaluation_on_fiber_set, ← evaluation_on_fiber_set, ← hg, ← hg]
    rfl
  refine ⟨⟨Finsupp.onFinset D g off, fun d => Z.lift_injective_on_rep fun y => funext fun I => ?_,
    fun d d' hd => Z.lift_injective_on_rep fun y => funext fun I => ?_, Z.lift_injective_on_rep fun y => funext fun I => ?_⟩, hg⟩
  · rw [Finsupp.onFinset_apply, mul, Set.inter_self, hg, evaluation_on_fiber_set]
  · have empty : {h | frobenius_index_computation I h = d} ∩ {h | frobenius_index_computation I h = d'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hd (hh.1.symm.trans hh.2)
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul, empty, idempotent_empty_set_is_zero]
    exact (congrFun Z.rep.map_zero I).symm
  · have total := partition_of_projections_sums_to_one w.G (frobenius_index_computation I) (D := D) fun h hh => Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    simp only [hg, evaluation_on_fiber_set]
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, total]
    rfl
end Degree

variable {w : algebraic_cocycle_data M j c} {s : B → ℕ} (C : frobenius_data_unitary_approximation_setup w s) {r : ℝ} (Z : structure_submodule_embedding_data C.𝕄 r)

structure structure_compatible_triple (a : intertwining_operator_data Z.N j) : Prop where
  partition_of_unity_cell_measure_stabilizer : ∀ d y, Z.rep ((a.G.π d).1 y) = matrix_linear_map_algebraic_endomorphism_submodule (w.sup_value _ d) (Z.rep y)
  val : ∀ (ξ ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) y,
    evaluate_bounded_monomials ξ (Z.rep ((triple_from_xy a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluate_bounded_monomials (ξ + ε) (Z.rep y))

theorem exists_finitely_supported_action : ∃ T : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra,
    (∀ J y, Z.rep ((T J).1 y) = matrix_linear_map_algebraic_endomorphism_submodule (C.τ J) (Z.rep y)) ∧ ∀ (ξ ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) y,
      evaluate_bounded_monomials ξ (Z.rep ((triple_from_xy T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluate_bounded_monomials (ξ + ε) (Z.rep y)) := by
  choose g hg using fun J => Z.op (C.τ J) (C.stab_u J)
  have off : ∀ J, g J ≠ 0 → J ∈ C.τ.support := fun J => Not.imp_symm fun left_kernel_of_one_minus_eps => Z.lift_injective_on_rep fun y => by
    rw [hg, Finsupp.notMem_support_iff.1 left_kernel_of_one_minus_eps]
    exact funext fun I => by simp [matrix_linear_map_apply_algebraic_endomorphism_submodule]
  refine ⟨Finsupp.onFinset _ g off, hg, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y), triple_from_xy, graded_ideal_witt_constructions.val, Finsupp.onFinset_sum _ fun _ => smul_zero _,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [← hg, ← map_smul]
  rfl

theorem exists_compatible_triple_instance : ∃ a : intertwining_operator_data Z.N j, structure_compatible_triple C Z a := by
  obtain ⟨G, hG⟩ := exists_group_action_compatible_with_rep w Z C.submodule_pi_construction
  obtain ⟨T, hT, val⟩ := exists_finitely_supported_action C Z
  refine ⟨⟨G, T, ⟨Z.lift_injective_on_rep fun y => (hT 0 y).trans (C.zero _ (Z.rep_mem y)), fun ε ε' => ?_⟩, fun J d => ?_⟩,
    hG, val⟩
  · refine Z.lift_injective_on_rep fun y => frobenius_twist_injective fun ξ => (val ξ _ y).trans (Eq.symm ?_)
    have cocycle : (w.U ξ)⁻¹ * w.U (ξ + ε) * ((w.U (ξ + ε))⁻¹ * w.U (ξ + ε + ε')) =
        (w.U ξ)⁻¹ * w.U (ξ + ε + ε') := by group
    refine (val ξ ε ((triple_from_xy T ε').1 y)).trans ?_
    rw [val, ← add_assoc, ← cocycle]
    rfl
  · refine Z.lift_injective_on_rep fun y => ((hT J _).trans ?_).trans (hG _ _).symm
    rw [hG, hT]
    exact C.hom _ (Z.rep_mem y) J d

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
