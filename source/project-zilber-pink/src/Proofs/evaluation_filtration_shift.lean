module

public import Proofs.bounded_monomial_evaluation
public import Proofs.quotient_projection_lift
public import Proofs.graded_projection_fiber_measure

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : finite_strict_complete_distance.{0} (peirce_condition p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem injectivity_of_evaluation_map {x x' : bounded_strip_region p j s → M.tomatroid_structure_entropy_decomposition_determinant_4.W}
    (h : ∀ ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p), analytic_eval_hom ξ x = analytic_eval_hom ξ x') : x = x' :=
  sub_eq_zero.1 <| evaluation_determines_zero fun ξ => by simpa [analytic_eval_hom, smul_sub, sub_eq_zero] using h ξ

theorem evaluation_commutes_with_morphism_quotient_projection_lift (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra)
    (x : bounded_strip_region p j s → M.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    analytic_eval_hom ξ (fun I => f.1 (x I)) = f.1 (analytic_eval_hom ξ x) := by
  simp [analytic_eval_hom, map_sum]

theorem evaluation_preserves_subobject {S : M.Sub Unit} {x : bounded_strip_region p j s → M.tomatroid_structure_entropy_decomposition_determinant_4.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) : (fun _ : Unit => analytic_eval_hom ξ x) ∈ S.1 := by
  convert S.1.sum_mem fun I (_ : I ∈ Finset.univ) =>
    S.1.smul_mem (graded_ideal_witt_constructions.ev (peirce_condition p) (shifted_j j) ξ (MvPolynomial.monomial I.1 1)) (h I) using 1
  funext
  simp [analytic_eval_hom]

theorem evaluation_membership_from_universal {ι : Type} (G : orthogonal_idempotent_decomposition_spectral_decomposition_core M ι) {H : Set ι} {x : bounded_strip_region p j s → M.tomatroid_structure_entropy_decomposition_determinant_4.W}
    (h : ∀ ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p), (fun _ : Unit => analytic_eval_hom ξ x) ∈ (G.sub_2 H).1)
    (I : bounded_strip_region p j s) :
    (fun _ : Unit => x I) ∈ (G.sub_2 H).1 := by
  rw [mem_iff_ev_mem G]
  exact congrFun (injectivity_of_evaluation_map (x := fun I => (G.probability_x H).1 (x I)) fun ξ => by
    rw [evaluation_commutes_with_morphism_quotient_projection_lift, (mem_iff_ev_mem G).1 (h ξ)]) I
end Values

section Degree
variable (w : algebraic_cocycle_data M j c) {s : B → ℕ}

def degree_shift_function (I : bounded_strip_region p j s) (h : B → ℕ) : B → ℕ :=
  fun β => h β * p ^ j β + s β - graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I.1 β

theorem filtration_component_identity (d : B → ℕ) (x : bounded_strip_region p j s → M.tomatroid_structure_entropy_decomposition_determinant_4.W) (I : bounded_strip_region p j s) :
    matrix_linear_map_algebraic_endomorphism_submodule (w.digit_weighted_with_piecewise_gamma s d) x I = (w.G.probability_x {h | degree_shift_function I h = d}).1 (x I) := by
  classical
  have e : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I.1 β} =
      {h | degree_shift_function I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, funext_iff, degree_shift_function]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [matrix_endomorphism_apply, Finset.sum_eq_single I
    (fun I' _ hI => by simp [algebraic_cocycle_data.digit_weighted_with_piecewise_gamma, Matrix.diagonal_apply_ne _ hI.symm]) (by simp),
    algebraic_cocycle_data.digit_weighted_with_piecewise_gamma, Matrix.diagonal_apply_eq, e]

omit [Fintype B] [Fact p.Prime] in
theorem degree_shift_bounds (I : bounded_strip_region p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ degree_shift_function I h β ∧ degree_shift_function I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  constructor <;> simp only [degree_shift_function] <;> omega

variable {A : M.Sub (bounded_strip_region p j s)} {r : ℝ} (Z : structure_quotient_projection_lift A r)

theorem exists_filtration_compatible_rep (hA : ∀ d, A.sub_map_matrix (w.digit_weighted_with_piecewise_gamma s d) ≤ A) :
    ∃ G : orthogonal_idempotent_decomposition_spectral_decomposition_core Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = matrix_linear_map_algebraic_endomorphism_submodule (w.digit_weighted_with_piecewise_gamma s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op _ (hA d)
  let D := Finset.image₂ (degree_shift_function (p := p) (j := j) (s := s)) Finset.univ w.G.π.support
  have h_frobenius_in_d I h (hh : h ∈ w.G.π.support) : degree_shift_function I h ∈ D :=
    Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
  have update_fields d y I : Z.rep ((g d).1 y) I = (w.G.probability_x {h | degree_shift_function I h = d}).1 (Z.rep y I) := by
    rw [hg, filtration_component_identity]
  have mul d d' y I : Z.rep ((g d * g d').1 y) I =
      (w.G.probability_x ({h | degree_shift_function I h = d} ∩ {h | degree_shift_function I h = d'})).1 (Z.rep y I) := by
    show Z.rep ((g d).1 ((g d').1 y)) I = _
    rw [update_fields, update_fields, graded_component_composition]
  have off d (hd : d ∉ D) : g d = 0 := Z.rep_injective_lift_norm_properties fun y => funext fun I => by
    rw [update_fields, measure_zero_on_disjoint_set (s := {h | degree_shift_function I h = d}) _ fun h hh e => hd (e ▸ h_frobenius_in_d I h hh)]
    simp
  refine ⟨{ π := Finsupp.onFinset D g fun d hd => by_contra fun h => hd (off d h)
            idem := fun d => ?_, multidim_character_sum := fun d d' hdd' => ?_, total := ?_ }, hg⟩
  · exact Z.rep_injective_lift_norm_properties fun y => funext fun I => by
      rw [Finsupp.onFinset_apply, mul, Set.inter_self, update_fields]
  · refine Z.rep_injective_lift_norm_properties fun y => funext fun I => ?_
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul,
      Set.eq_empty_of_forall_notMem (s := {h | degree_shift_function I h = d} ∩ {h | degree_shift_function I h = d'})
        fun h e => hdd' (e.1.symm.trans e.2), indicator_empty_set_is_zero]
    simp
  · rw [Finsupp.onFinset_sum _ fun _ => rfl]
    refine Z.rep_injective_lift_norm_properties fun y => funext fun I => ?_
    have e := LinearMap.congr_fun (congrArg Subtype.val (fibers_partition_sum_equals_one w.G _ (h_frobenius_in_d I))) (Z.rep y I)
    simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finset.sum_apply,
      update_fields] at e ⊢
    simp [e]
end Degree

variable {w : algebraic_cocycle_data M j c} {s : B → ℕ} (C : filtered_module_data w s) {r : ℝ} (Z : structure_quotient_projection_lift C.𝕄 r)

structure structure_compatible_triple (a : intertwining_operator_data Z.N j) : Prop where
  diag_weight_shift : ∀ d y, Z.rep ((a.G.π d).1 y) = matrix_linear_map_algebraic_endomorphism_submodule (w.digit_weighted_with_piecewise_gamma _ d) (Z.rep y)
  val : ∀ (ξ ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) y,
    analytic_eval_hom ξ (Z.rep ((predicate_from_base_condition a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (analytic_eval_hom (ξ + ε) (Z.rep y))

theorem exists_finitely_supported_transform : ∃ T : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ Z.N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra,
    (∀ J y, Z.rep ((T J).1 y) = matrix_linear_map_algebraic_endomorphism_submodule (C.τ J) (Z.rep y)) ∧
      ∀ (ξ ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) y,
      analytic_eval_hom ξ (Z.rep ((predicate_from_base_condition T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (analytic_eval_hom (ξ + ε) (Z.rep y)) := by
  classical
  choose t ht using fun J => Z.op (C.τ J) (C.lift_matrix_invariance J)
  have hT J (left_kernel_of_one_minus_eps : t J ≠ 0) : J ∈ C.τ.support := Finsupp.mem_support_iff.2 fun h0 =>
    left_kernel_of_one_minus_eps (Z.rep_injective_lift_norm_properties fun y => by rw [ht, h0]; funext I; simp [matrix_endomorphism_apply])
  refine ⟨Finsupp.onFinset _ t hT, ht, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y) ξ ε, predicate_from_base_condition, graded_ideal_witt_constructions.val,
    Finsupp.onFinset_sum _ fun _ => smul_zero _]
  simp [Finsupp.sum, map_sum, ht]

theorem exists_valid_element : ∃ a : intertwining_operator_data Z.N j, structure_compatible_triple C Z a := by
  obtain ⟨G, hG⟩ := exists_filtration_compatible_rep w Z C.adjusted_value
  obtain ⟨T, analytic_approx_3, iterated_tower_bounds_3⟩ := exists_finitely_supported_transform C Z
  refine ⟨⟨G, T, ⟨?_, fun ε ε' => ?_⟩, fun I d => ?_⟩, ⟨hG, iterated_tower_bounds_3⟩⟩
  · exact Z.rep_injective_lift_norm_properties fun y => by rw [analytic_approx_3, C.zero _ (Z.rep_mem y)]; rfl
  · refine Z.rep_injective_lift_norm_properties fun y => injectivity_of_evaluation_map fun ξ => ?_
    change analytic_eval_hom ξ (Z.rep ((predicate_from_base_condition T (ε + ε')).1 y)) = analytic_eval_hom ξ (Z.rep ((predicate_from_base_condition T ε).1 ((predicate_from_base_condition T ε').1 y)))
    rw [iterated_tower_bounds_3, iterated_tower_bounds_3, iterated_tower_bounds_3, ← add_assoc]
    conv_lhs => rw [← mul_inv_cancel_left (w.U (ξ + ε)) (w.U (ξ + ε + ε')), ← mul_assoc]
    rfl
  · refine Z.rep_injective_lift_norm_properties fun y => ?_
    change Z.rep ((T I).1 ((G.π d).1 y)) = Z.rep ((G.π _).1 ((T I).1 y))
    simp only [analytic_approx_3, hG]
    exact C.hom _ (Z.rep_mem y) I d

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
