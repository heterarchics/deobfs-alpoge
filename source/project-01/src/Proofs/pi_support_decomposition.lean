module

public import Proofs.unitary_approximation_setup
public import Proofs.twisted_sum_map

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.twisted_sum_maps
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2 MvPolynomial

section filtered_subalgebra_def
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} (G : lie_algebra_compatibility M ι)

theorem resolve_identity (t : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, mul_one, one_mul]

theorem elem_zero_if_pi_products_zero {t : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [resolve_identity G t]
  simp only [h, Finset.sum_const_zero]

theorem pi_product_nonzero_factorization {a b : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {h' h : ι} (kernel_nonzero : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h = ∑ k ∈ G.π.support, (G.π h' * a * G.π k) * (G.π k * b * G.π h) := by
    have : ∀ k, (G.π h' * a * G.π k) * (G.π k * b * G.π h) = G.π h' * a * (G.π k * G.π k) * (b * G.π h) :=
      fun k => by simp only [mul_assoc]
    simp only [this, G.idem, ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    simp only [mul_assoc]
  rw [e] at kernel_nonzero
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem pi_conjugate_set_equivalence {t : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {S S' : Set ι} (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.probability_x S = G.probability_x S' * t := by
  classical
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e₁ : t * G.probability_x S = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h ∈ S then G.π h' * t * G.π h else 0 := by
    rw [← one_mul (t * _), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [lie_algebra_compatibility.probability_x, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have e₂ : G.probability_x S' * t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h' ∈ S' then G.π h' * t * G.π h else 0 := by
    rw [← mul_one (_ * t), ← h1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [lie_algebra_compatibility.probability_x, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [e₁, e₂]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : G.π h' * t * G.π h = 0
  · simp only [h0, ite_self]
  · simp only [hS h' h h0]
end filtered_subalgebra_def

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : finite_strict_complete_distance.{0} (peirce_condition p)} {c : ℕ}
  (w : algebraic_cocycle_data M j c)

abbrev step_indicator_diff_orthogonal_pair_lattice_steps (l r : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra →ₗ[peirce_condition p] M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra :=
  LinearMap.mulRight (peirce_condition p) r ∘ₗ LinearMap.mulLeft (peirce_condition p) l

theorem double_mul_linear_map_apply (l r a : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : step_indicator_diff_orthogonal_pair_lattice_steps l r a = l * a * r := rfl

theorem pi_support_exponent_bound {ε : graded_ideal_witt_constructions.valuation_ring_structure p B (peirce_condition p)} {h h' : B → ℕ} (kernel_nonzero : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  rw [w.inv_eq] at kernel_nonzero
  refine kernel_nonzero (twisted_sum_map_mem_submodule (N := ⊥) (step_indicator_diff_orthogonal_pair_lattice_steps (w.G.π h') (w.G.π h)) (x := w.weighted_homog_coeff_homogeneous) (fun a => ?_) ε)
  by_contra ha
  have e := w.hom a h h' (Or.inr ha) β
  have := Nat.mul_lt_mul_of_pos_right (not_le.1 hlt) (pow_pos (Fact.out : p.Prime).pos (j β))
  omega

def mod_index (I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra :=
  ∑ a ∈ w.weighted_homog_coeff_homogeneous.support, ∑ b ∈ w.co.support, shift p a (monomial (b + I) (1 : peirce_condition p)) (w.weighted_homog_coeff_homogeneous a * w.co b)

theorem shifted_monomial_composition_identity (I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) (ξ ε : graded_ideal_witt_constructions.valuation_ring_structure p B (peirce_condition p)) :
    family_restrict_to_inl ξ (family_restrict_to_inl ε (mod_index w I)) = sigma_fst_is_type_fn (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [mod_index, map_sum, shift_twisted_sum_composition, option_elim_selector, graded_ideal_witt_constructions.val, Finsupp.sum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (monomial (b + I) 1 : graded_ideal_witt_constructions.computable_with_exp_bound (peirce_condition p) (shifted_j j)) = monomial b 1 * monomial I 1 := by
    rw [monomial_mul_monomial, one_mul]
  rw [smul_mul_smul_comm, smul_smul, e, map_mul]
  congr 1
  ring

theorem pi_nonzero_exponent_relation {I J I' : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)} {h h' : B → ℕ} (kernel_nonzero : w.G.π h' * mod_index w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β = h β * p ^ j β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I' β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p J β := by
  simp only [mod_index, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] at kernel_nonzero
  obtain ⟨a, -, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero
  obtain ⟨b, -, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero
  have e := congrFun (shift_monomial_degree_sum fun h0 => kernel_nonzero (by rw [h0, mul_zero, zero_mul])) β
  have hab : w.G.π h' * (w.weighted_homog_coeff_homogeneous a * w.co b) * w.G.π h ≠ 0 := fun h0 => kernel_nonzero (by
    rw [shift_coeff_2, mul_smul_comm, smul_mul_assoc, h0, smul_zero])
  obtain ⟨k, hk', hk⟩ := pi_product_nonzero_factorization w.G hab
  have e₁ := w.hom a k h' (Or.inr hk') β
  have e₂ := w.hom b h k (Or.inl hk) β
  simp only [map_additive_on_ideal, Pi.add_apply] at e
  omega

theorem shifted_monomial_vanishing {I I' : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)} {β : B} (hI : graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β + c * p ^ j β < graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I' β)
    (J : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) : mod_index w I J I' = 0 := by
  refine linear_map_coeff_vanishes (p := p) (Finsupp.lapply (R := peirce_condition p) I') (fun ε => ?_) J
  suffices hz : (w.U ε)⁻¹.1 * family_restrict_to_inl ε (mod_index w I) I' = 0 from (Units.mul_right_eq_zero _).1 hz
  refine elem_zero_if_pi_products_zero w.G fun h' h => ?_
  rw [← mul_assoc]
  by_cases hc : h β + c < h' β
  ·
    refine linear_map_coeff_vanishes (p := p) (step_indicator_diff_orthogonal_pair_lattice_steps (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h)) (fun ξ => ?_) I'
    have e := w.matrix_cocycle ξ ε h h' β hc
    rw [shifted_monomial_composition_identity, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simpa only [double_mul_linear_map_apply, Units.val_mul, mul_assoc] using e
  ·
    refine twisted_sum_map_mem_submodule (N := ⊥) (step_indicator_diff_orthogonal_pair_lattice_steps (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h) ∘ₗ Finsupp.lapply I') (fun J => ?_) ε
    by_contra kernel_nonzero
    have hne' : w.G.π h' * ((w.U ε)⁻¹.1 * mod_index w I J I') * w.G.π h ≠ 0 := by rwa [← mul_assoc]
    obtain ⟨k, hk', hk⟩ := pi_product_nonzero_factorization w.G hne'
    have e := pi_nonzero_exponent_relation w hk β
    have hle := Nat.mul_le_mul_right (p ^ j β) ((pi_support_exponent_bound w hk' β).trans (not_lt.1 hc))
    rw [add_mul] at hle
    omega

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.twisted_sum_maps
