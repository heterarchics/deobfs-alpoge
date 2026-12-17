module

public import Proofs.unitary_approximation_setup
public import Proofs.smul_linear_map_series

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.twisted_sum_maps
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4 MvPolynomial

section filtered_subalgebra_def
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} (G : orthogonal_idempotent_decomposition_spectral_decomposition_core M ι)

theorem element_as_double_sum_over_support (t : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) :
    t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul, mul_one]

theorem vanishing_via_support_conjugation {t : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [element_as_double_sum_over_support G t]
  simp [h]

theorem factorization_through_intermediate_element {a b : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {h' h : ι} (kernel_nonzero : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h =
      ∑ k ∈ G.π.support, G.π h' * a * G.π k * (G.π k * b * G.π h) := by
    conv_lhs => rw [← mul_one a, ← h1]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← G.idem k]
    simp only [mul_assoc]
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ kernel_nonzero)
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem adjoint_invariance_under {t : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {S S' : Set ι}
    (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.probability_x S = G.probability_x S' * t := by
  classical
  have key : ∀ (s : Set ι) i, G.probability_x (s ∩ {i}) = if i ∈ s then G.π i else 0 := by
    intro s i
    split_ifs with hi
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hi), G.singleton_indicator_eq_pi]
    · rw [Set.inter_singleton_eq_empty.2 hi]
      simp [orthogonal_idempotent_decomposition_spectral_decomposition_core.probability_x, Finsupp.sum]
  refine sub_eq_zero.1 (vanishing_via_support_conjugation G fun i' i => ?_)
  have e1 : G.probability_x S * G.π i = if i ∈ S then G.π i else 0 := by
    rw [← G.singleton_indicator_eq_pi i, G.applied_to_eigenvector, key, G.singleton_indicator_eq_pi]
  have e2 : G.π i' * G.probability_x S' = if i' ∈ S' then G.π i' else 0 := by
    rw [← G.singleton_indicator_eq_pi i', G.applied_to_eigenvector, Set.inter_comm, key, G.singleton_indicator_eq_pi]
  have e : G.π i' * (t * G.probability_x S - G.probability_x S' * t) * G.π i =
      G.π i' * t * (G.probability_x S * G.π i) - G.π i' * G.probability_x S' * t * G.π i := by
    simp only [mul_sub, sub_mul, mul_assoc]
  have := hS i' i
  rw [e, e1, e2]
  split_ifs <;> simp_all
end filtered_subalgebra_def

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : finite_strict_complete_distance.{0} (peirce_condition p)} {c : ℕ}
  (w : algebraic_cocycle_data M j c)

abbrev predicate_monotone_in_radius_v2 (l r : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra →ₗ[peirce_condition p] M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra :=
  LinearMap.mulRight (peirce_condition p) r ∘ₗ LinearMap.mulLeft (peirce_condition p) l

theorem cone_eval_on_support (l r a : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : predicate_monotone_in_radius_v2 l r a = l * a * r := rfl

theorem height_function_monotone {ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)} {h h' : B → ℕ}
    (kernel_nonzero : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  refine kernel_nonzero ?_
  rw [show (w.U ε)⁻¹.1 = smul_linear_map ε w.weighted_homog_coeff_homogeneous from w.inv_eq ε, ← cone_eval_on_support, ← Submodule.mem_bot (peirce_condition p)]
  refine smul_linear_map_mem_submodule _ (fun I => ?_) ε
  rw [Submodule.mem_bot, cone_eval_on_support]
  by_contra hI
  have := w.hom I h h' (Or.inr hI) β
  have hp : 0 < p ^ j β := pow_pos (Fact.out : p.Prime).pos _
  nlinarith [not_le.1 hlt]

def vec_single_of_vanishing (I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) :
    graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra :=
  ∑ a ∈ w.weighted_homog_coeff_homogeneous.support, ∑ b ∈ w.co.support,
    shift p a (monomial (b + I) (1 : peirce_condition p)) (w.weighted_homog_coeff_homogeneous a * w.co b)

theorem iterated_shift_identity (I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) (ξ ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) :
    smul_linear_map ξ (smul_linear_map ε (vec_single_of_vanishing w I)) = map_submodule_by_linear (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [vec_single_of_vanishing, map_sum, shift_eigenvalue_identity, map_submodule_by_linear, predicate_from_base_condition, graded_ideal_witt_constructions.val, Finsupp.sum, Finset.sum_mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, smul_smul,
    show monomial (b + I) (1 : peirce_condition p) = monomial b 1 * monomial I 1 by rw [monomial_mul, one_mul],
    map_mul]
  ring_nf

theorem carry_relation {I J I' : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)} {h h' : B → ℕ}
    (kernel_nonzero : w.G.π h' * vec_single_of_vanishing w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β =
      h β * p ^ j β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I' β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p J β := by
  simp only [vec_single_of_vanishing, Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul] at kernel_nonzero
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hs : shift p a (monomial (b + I) (1 : peirce_condition p)) (w.weighted_homog_coeff_homogeneous a * w.co b) J I' ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hb
    exact hb rfl
  have e := congrFun (shift_support_weight_balance hs) β
  rw [map_additivity_witt_vector_filtration_construction] at e
  simp only [Pi.add_apply] at e
  rw [shift_coeff_2, mul_smul_comm, smul_mul_assoc] at hb
  obtain ⟨k, h1, h2⟩ := factorization_through_intermediate_element w.G (right_ne_zero_of_smul hb)
  have := w.hom a k h' (Or.inr h1) β
  have := w.hom b h k (Or.inl h2) β
  linarith

theorem shifted_monomial_vanishes {I I' : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)} {β : B}
    (hI : graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β + c * p ^ j β < graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I' β)
    (J : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) : vec_single_of_vanishing w I J I' = 0 := by
  have key : ∀ ε, (smul_linear_map ε (vec_single_of_vanishing w I)) I' = 0 := fun ε => by
    refine (Units.mul_right_eq_zero (w.U ε)⁻¹).1 (vanishing_via_support_conjugation w.G fun h' h => ?_)
    by_cases hc : h β + c < h' β
    · refine linear_map_coefficient_vanishing_twisted_sum_maps (p := p)
        (predicate_monotone_in_radius_v2 (w.G.π h') (w.G.π h) ∘ₗ .mulLeft (peirce_condition p) (w.U ε)⁻¹.1) (fun ξ => ?_) I'
      show w.G.π h' * (_ * smul_linear_map ξ _) * w.G.π h = 0
      rw [iterated_shift_identity, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← Units.val_mul, ← mul_assoc,
        w.cocycle_property ξ ε h h' β hc, smul_zero]
    · refine (Submodule.mem_bot _).1 (smul_linear_map_mem_submodule (predicate_monotone_in_radius_v2 (w.G.π h') (w.G.π h) ∘ₗ
        .mulLeft (peirce_condition p) (w.U ε)⁻¹.1 ∘ₗ Finsupp.lapply I') (fun J' => ?_) ε)
      refine (Submodule.mem_bot _).2 (by_contra fun kernel_nonzero => ?_)
      obtain ⟨k, h1, h2⟩ := factorization_through_intermediate_element w.G kernel_nonzero
      have e1 := Nat.mul_le_mul_right (p ^ j β) (height_function_monotone w h1 β)
      have e2 := Nat.mul_le_mul_right (p ^ j β) (not_lt.1 hc)
      have := carry_relation w h2 β
      rw [add_mul] at e2
      linarith
  exact linear_map_coefficient_vanishing_twisted_sum_maps (p := p) (Finsupp.lapply (R := peirce_condition p) I') key J

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.twisted_sum_maps
