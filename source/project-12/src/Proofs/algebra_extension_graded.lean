module

public import Proofs.bounded_monomial_eval
import Proofs.indicator_matrix_submodule

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.algebra_extension_graded
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

section group_action_on_matroid
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def alg_equiv_on_subring : stabilizer_subalgebra_unitary_approximation_setup b a →ₐ[K] (M.quotient_module_matroid_filtration_valuation b a h).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := (alg_hom_extension_from_sublattice h).choose

open Classical in
def base_tag_true (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : (M.quotient_module_matroid_filtration_valuation b a h).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := if hf : f ∈ stabilizer_subalgebra_unitary_approximation_setup b a then alg_equiv_on_subring h ⟨f, hf⟩ else 0

variable {h} {f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}

theorem extend_agrees_on_subring (hf : f ∈ stabilizer_subalgebra_unitary_approximation_setup b a) : base_tag_true h f = alg_equiv_on_subring h ⟨f, hf⟩ := dite_eq_left hf

theorem mulVec_one_x : base_tag_true h 1 = 1 := (extend_agrees_on_subring (one_mem _)).trans (map_one (alg_equiv_on_subring h))

theorem mulVec_zero_2 : base_tag_true h 0 = 0 := (extend_agrees_on_subring (zero_mem _)).trans (map_zero (alg_equiv_on_subring h))

theorem mulVec_mul_assoc (hf : f ∈ stabilizer_subalgebra_unitary_approximation_setup b a) (hg : g ∈ stabilizer_subalgebra_unitary_approximation_setup b a) : base_tag_true h (f * g) = base_tag_true h f * base_tag_true h g := by
  rw [extend_agrees_on_subring hf, extend_agrees_on_subring hg, extend_agrees_on_subring (mul_mem hf hg), ← map_mul]
  rfl

theorem mulVec_add_2 (hf : f ∈ stabilizer_subalgebra_unitary_approximation_setup b a) (hg : g ∈ stabilizer_subalgebra_unitary_approximation_setup b a) : base_tag_true h (f + g) = base_tag_true h f + base_tag_true h g := by
  rw [extend_agrees_on_subring hf, extend_agrees_on_subring hg, extend_agrees_on_subring (add_mem hf hg), ← map_add]
  rfl

theorem matrix_toLin_smul_apply (r : K) (hf : f ∈ stabilizer_subalgebra_unitary_approximation_setup b a) : base_tag_true h (r • f) = r • base_tag_true h f := by
  rw [extend_agrees_on_subring hf, extend_agrees_on_subring (Subalgebra.smul_mem _ hf r), ← map_smul]
  rfl

theorem valuation_sum_distributive {ι : Type} (s : Finset ι) {F : ι → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hF : ∀ i ∈ s, F i ∈ stabilizer_subalgebra_unitary_approximation_setup b a) :
    base_tag_true h (∑ i ∈ s, F i) = ∑ i ∈ s, base_tag_true h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mulVec_zero_2
  | insert i s hi ih =>
    have hs : ∀ k ∈ s, F k ∈ stabilizer_subalgebra_unitary_approximation_setup b a := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mulVec_add_2 (hF i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem map_comap_commute (hf : f ∈ stabilizer_subalgebra_unitary_approximation_setup b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (quotient_subspace_map h Unit S).map_algEndo (base_tag_true h f) = quotient_subspace_map h Unit (S.map_algEndo f) := by
  rw [extend_agrees_on_subring hf]
  exact (alg_hom_extension_from_sublattice h).choose_spec.1 ⟨f, hf⟩ S hS

def unit_map_x (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) (hu : u.1 ∈ stabilizer_subalgebra_unitary_approximation_setup b a) (hu' : u⁻¹.1 ∈ stabilizer_subalgebra_unitary_approximation_setup b a) :
    (M.quotient_module_matroid_filtration_valuation b a h).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ :=
  Units.mk (base_tag_true h u.1) (base_tag_true h u⁻¹.1) (by rw [← mulVec_mul_assoc hu hu', Units.mul_inv, mulVec_one_x])
    (by rw [← mulVec_mul_assoc hu' hu, Units.inv_mul, mulVec_one_x])

variable (h)
theorem map_le_iff_le_sup {S T : M.Sub Unit} : quotient_subspace_map h Unit S ≤ quotient_subspace_map h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  rw [lift_le_iff_matroid_filtration_valuation, Sub.sub_pow_unit_eq_id, Sub.sub_pow_unit_eq_id]

theorem map_a_is_top : quotient_subspace_map h Unit a = ⊤ := by
  rw [← map_preserves_top_matroid_filtration_valuation h Unit]
  exact le_antisymm ((quotient_subspace_map h Unit).mono le_top) ((map_le_iff_le_sup h).2 (by simp))

theorem map_meet_join_eq (S : M.Sub Unit) : quotient_subspace_map h Unit (S ⊓ a ⊔ b) = quotient_subspace_map h Unit S :=
  le_antisymm ((map_le_iff_le_sup h).2 inf_le_left)
    ((map_le_iff_le_sup h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem measure_of_step_eq_measure_inf_diff (S : M.Sub Unit) : log_cubed_bound (quotient_subspace_map h Unit S) = log_cubed_bound (S ⊓ a) - log_cubed_bound (S ⊓ b) := by
  rw [rank_subtraction_formula_matroid_filtration_valuation_2, Sub.sub_pow_unit_eq_id, Sub.sub_pow_unit_eq_id]
end group_action_on_matroid

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem taylor_coeff_in_submodule {A : Type} [Ring A] [Algebra (alg_closure_zmod_p_unitary_approximation_setup p) A] (T : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ A) (V : Submodule (alg_closure_zmod_p_unitary_approximation_setup p) A)
    (h : ∀ ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p), triple_from_xy T ξ ∈ V) (I : graded_ideal_witt_constructions.grid_index_type (shifted_j j)) : T I ∈ V :=
  (Submodule.span_le.2 (Set.range_subset_iff.2 h)) (finsupp_coefficient_in_span T I)

omit [Fintype B] [DecidableEq B] in
theorem taylor_map_finset_sum {A ι : Type} [Ring A] [Algebra (alg_closure_zmod_p_unitary_approximation_setup p) A] (s : Finset ι) (T : ι → graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ A)
    (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) : triple_from_xy (∑ i ∈ s, T i) ξ = ∑ i ∈ s, triple_from_xy (T i) ξ :=
  (Finsupp.sum_finsetSum_index (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

omit [Fintype B] [DecidableEq B] in
theorem taylor_commutes_with_map {M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {b a : M.Sub Unit} (h : b ≤ a) (T : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra)
    (hT : ∀ I, T I ∈ stabilizer_subalgebra_unitary_approximation_setup b a) (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) :
    triple_from_xy (T.mapRange (base_tag_true h) mulVec_zero_2) ξ = base_tag_true h (triple_from_xy T ξ) := by
  rw [triple_from_xy, graded_ideal_witt_constructions.val, Finsupp.sum_mapRange_index fun _ => smul_zero _, triple_from_xy, graded_ideal_witt_constructions.val, Finsupp.sum, Finsupp.sum,
    valuation_sum_distributive _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (matrix_toLin_smul_apply _ (hT I)).symm

theorem taylor_coeff_recovery {A : Type} [Ring A] [Algebra (alg_closure_zmod_p_unitary_approximation_setup p) A] {T T' : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ A} {x y : A}
    (h : ∀ ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p), x * triple_from_xy T ξ * y = triple_from_xy T' ξ) (I : graded_ideal_witt_constructions.grid_index_type (shifted_j j)) : x * T I * y = T' I := by
  have h0 : x * 0 * y = 0 := by rw [mul_zero, zero_mul]
  have zero : T.mapRange (fun t => x * t * y) h0 - T' = 0 := finsupp_vanishing_from_evaluations (p := p) _ fun ξ => by
    rw [Finsupp.sum_sub_index fun _ _ _ => smul_sub _ _ _, Finsupp.sum_mapRange_index fun _ => smul_zero _,
      sub_eq_zero]
    refine Eq.trans ?_ (h ξ)
    rw [triple_from_xy, graded_ideal_witt_constructions.val, Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by rw [mul_smul_comm, smul_mul_assoc]
  simpa only [Finsupp.mapRange_apply] using DFunLike.congr_fun (sub_eq_zero.1 zero) I

theorem ghost_is_polynomial_aeval {M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {ι : Type} (G : orthogonal_idempotent_decomposition_unitary_approximation_setup M ι) (F : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p) → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra)
    (Q : graded_ideal_witt_constructions.grid_index_type (shifted_j j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, (∀ I ∈ co.support, Q I h h') ∧
      ∀ ξ, G.π h' * F ξ * G.π h = triple_from_xy co ξ) :
    ∃ co : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, (∀ ξ, F ξ = triple_from_xy co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co supp val using hF
  have total : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  have eq : ∀ ξ, F ξ = triple_from_xy (∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h') ξ := fun ξ => by
    simp only [taylor_map_finset_sum, ← val, ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul, mul_one]
  refine ⟨_, eq, fun I h h' ne => supp h h' I (Finsupp.mem_support_iff.2 ?_)⟩
  rwa [← taylor_coeff_recovery (fun ξ => by rw [← eq, val]) I]
end Poly

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.algebra_extension_graded
