module

public import Proofs.bounded_monomial_evaluation
import Proofs.indicator_matrix_lattice
import Proofs.support_conjugation_identities

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.algebra_extension_graded
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

section group_action_on_matroid
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def induced_product_hom : dual_pair_subalgebra b a →ₐ[K] (M.interval_module b a h).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := (dual_pair_algebra_map_exists h).choose

open Classical in
def multiplicative_action_instance (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : (M.interval_module b a h).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra :=
  if hf : f ∈ dual_pair_subalgebra b a then induced_product_hom h ⟨f, hf⟩ else 0

variable {h} {f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}

theorem action_via_norm (hf : f ∈ dual_pair_subalgebra b a) : multiplicative_action_instance h f = induced_product_hom h ⟨f, hf⟩ := dif_pos hf

theorem gl_rep_one : multiplicative_action_instance h 1 = 1 := (action_via_norm (one_mem _)).trans (map_one _)

theorem graded_map_preserves_zero : multiplicative_action_instance h 0 = 0 := (action_via_norm (zero_mem _)).trans (map_zero _)

theorem action_composition_group_action_height_bounds_2 (hf : f ∈ dual_pair_subalgebra b a) (hg : g ∈ dual_pair_subalgebra b a) :
    multiplicative_action_instance h (f * g) = multiplicative_action_instance h f * multiplicative_action_instance h g := by
  rw [action_via_norm hf, action_via_norm hg, action_via_norm (mul_mem hf hg), ← map_mul]; rfl

theorem matrix_vec_mul_add (hf : f ∈ dual_pair_subalgebra b a) (hg : g ∈ dual_pair_subalgebra b a) :
    multiplicative_action_instance h (f + g) = multiplicative_action_instance h f + multiplicative_action_instance h g := by
  rw [action_via_norm hf, action_via_norm hg, action_via_norm (add_mem hf hg), ← map_add]; rfl

theorem matrix_vec_mul_smul (r : K) (hf : f ∈ dual_pair_subalgebra b a) : multiplicative_action_instance h (r • f) = r • multiplicative_action_instance h f := by
  rw [action_via_norm hf, action_via_norm (Subalgebra.smul_mem _ hf r), ← map_smul]; rfl

theorem matrix_action_sum {ι : Type} (s : Finset ι) {F : ι → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (hF : ∀ i ∈ s, F i ∈ dual_pair_subalgebra b a) :
    multiplicative_action_instance h (∑ i ∈ s, F i) = ∑ i ∈ s, multiplicative_action_instance h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [graded_map_preserves_zero]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hF
    rw [Finset.sum_insert hi, Finset.sum_insert hi, matrix_vec_mul_add hF.1 (Subalgebra.sum_mem _ hF.2),
      ih hF.2]

theorem graded_map_compatible_with_truncation (hf : f ∈ dual_pair_subalgebra b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (interval_submodule_map h Unit S).sub_map_by_endomorphism (multiplicative_action_instance h f) = interval_submodule_map h Unit (S.sub_map_by_endomorphism f) := by
  rw [action_via_norm hf]; exact (dual_pair_algebra_map_exists h).choose_spec.1 _ S hS

def unit_map_x (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) (hu : u.1 ∈ dual_pair_subalgebra b a) (hu' : u⁻¹.1 ∈ dual_pair_subalgebra b a) :
    (M.interval_module b a h).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ :=
  Units.mk (multiplicative_action_instance h u.1) (multiplicative_action_instance h u⁻¹.1) (by rw [← action_composition_group_action_height_bounds_2 hu hu', Units.mul_inv, gl_rep_one])
    (by rw [← action_composition_group_action_height_bounds_2 hu' hu, Units.inv_mul, gl_rep_one])

variable (h)
theorem image_le_iff_join {S T : M.Sub Unit} :
    interval_submodule_map h Unit S ≤ interval_submodule_map h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  simp only [map_le_iff_matroid_filtration_valuation, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id]

theorem image_top_is_top : interval_submodule_map h Unit a = ⊤ := by
  obtain ⟨S, hS⟩ := map_is_surjective_matroid_filtration_valuation (ι := Unit) h ⊤
  rw [eq_top_iff, ← hS, image_le_iff_join, inf_idem]
  exact le_sup_of_le_left inf_le_right

theorem map_meet_join_eq (S : M.Sub Unit) : interval_submodule_map h Unit (S ⊓ a ⊔ b) = interval_submodule_map h Unit S :=
  le_antisymm ((image_le_iff_join h).2 inf_le_left)
    ((image_le_iff_join h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem unit_sub_map_rank_formula (S : M.Sub Unit) : theta_log_map (interval_submodule_map h Unit S) = theta_log_map (S ⊓ a) - theta_log_map (S ⊓ b) := by
  simp only [interval_rank_subtraction, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id]
end group_action_on_matroid

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem finsupp_eval_mem_submodule {A : Type} [Ring A] [Algebra (peirce_condition p) A]
    (T : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ A) (V : Submodule (peirce_condition p) A)
    (h : ∀ ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p), predicate_from_base_condition T ξ ∈ V) (I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) :
    T I ∈ V :=
  twisted_sum_maps.finsupp_eval_mem_submodule (p := p) (N := V) (x := T) LinearMap.id h I

omit [Fintype B] [DecidableEq B] in
theorem finsupp_sum_eval_distributes {A ι : Type} [Ring A] [Algebra (peirce_condition p) A] (s : Finset ι)
    (T : ι → graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ A) (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) :
    predicate_from_base_condition (∑ i ∈ s, T i) ξ = ∑ i ∈ s, predicate_from_base_condition (T i) ξ :=
  map_sum (twisted_sum_maps.smul_linear_map ξ) T s

omit [Fintype B] [DecidableEq B] in
theorem mapRange_eval_commutes {M : finite_strict_complete_distance.{0} (peirce_condition p)} {b a : M.Sub Unit} (h : b ≤ a)
    (T : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra)
    (hT : ∀ I, T I ∈ dual_pair_subalgebra b a) (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) :
    predicate_from_base_condition (T.mapRange (multiplicative_action_instance h) graded_map_preserves_zero) ξ = multiplicative_action_instance h (predicate_from_base_condition T ξ) := by
  simp only [predicate_from_base_condition, graded_ideal_witt_constructions.val]
  rw [Finsupp.sum_mapRange_index fun _ => smul_zero _, Finsupp.sum, Finsupp.sum,
    matrix_action_sum _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (matrix_vec_mul_smul _ (hT I)).symm

theorem finsupp_mul_eval_iff {A : Type} [Ring A] [Algebra (peirce_condition p) A]
    {T T' : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ A} {x y : A}
    (h : ∀ ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p), x * predicate_from_base_condition T ξ * y = predicate_from_base_condition T' ξ)
    (I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) : x * T I * y = T' I := by
  exact DFunLike.congr_fun (twisted_sum_maps.shift_determines_element (p := p) (x := T.mapRange
    (LinearMap.mulRight (peirce_condition p) y ∘ₗ LinearMap.mulLeft (peirce_condition p) x) (map_zero _))
    fun ξ => by rw [← twisted_sum_maps.smul_linear_map_commutes_with_linear]; exact h ξ) I

theorem support_transfer_lemma {M : finite_strict_complete_distance.{0} (peirce_condition p)} {ι : Type} (G : orthogonal_idempotent_decomposition_spectral_decomposition_core M ι)
    (F : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p) → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra)
    (Q : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra,
      (∀ I ∈ co.support, Q I h h') ∧ ∀ ξ, G.π h' * F ξ * G.π h = predicate_from_base_condition co ξ) :
    ∃ co : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, (∀ ξ, F ξ = predicate_from_base_condition co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co hQ boolean_component_weight using hF
  have hb : ∀ k k' I, G.π k' * co k k' I * G.π k = co k k' I := fun k k' =>
    finsupp_mul_eval_iff fun ξ => by
      rw [← boolean_component_weight k k' ξ, ← mul_assoc, ← mul_assoc, G.idem, mul_assoc _ (G.π k), G.idem]
  refine ⟨∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h', fun ξ => ?_,
    fun I h h' kernel_nonzero => ?_⟩
  · rw [twisted_sum_maps.element_as_double_sum_over_support G (F ξ), finsupp_sum_eval_distributes]
    exact Finset.sum_congr rfl fun h' _ => by
      rw [finsupp_sum_eval_distributes]; exact Finset.sum_congr rfl fun h _ => boolean_component_weight h h' ξ
  · contrapose! kernel_nonzero
    simp only [Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => ?_
    rw [← hb k k' I]
    by_cases hk' : h' = k'
    · by_cases hk : h = k
      · subst hk hk'; simp [Finsupp.notMem_support_iff.1 (mt (hQ h h' I) kernel_nonzero)]
      · simp [mul_assoc, G.multidim_character_sum k h (Ne.symm hk)]
    · simp [← mul_assoc, G.multidim_character_sum h' k' hk']
end Poly

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.algebra_extension_graded
