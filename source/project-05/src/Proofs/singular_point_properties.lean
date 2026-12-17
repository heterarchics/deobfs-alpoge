module
public import Proofs.torus_quotient_separation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial TrivSqZeroExt

namespace main_implication_3
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : functor_structure ρ)
  {L : Type} [Field L] [Algebra k L]

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R : Type} [CommRing R] [Algebra k R] {φ : MvPolynomial (Fin (r + 1)) k}
    {n : ℕ} (h : φ.IsHomogeneous n) (c : R) (x : Fin (r + 1) → R) : aeval (c • x) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree := h (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at total_coeff_degree
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem aeval_dual_number {R : Type} [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p =
      inl (aeval x p) + inr (∑ l, y l * aeval x (pderiv l p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext <;> simp [mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X, Pi.single_apply, mul_add, Finset.sum_add_distrib]
      simp [Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, add_comm]

theorem nonscalar_mult_preserves_span {P : T.tree_truncation_data L} {x : Fin (r + 1) → L} (h : T.compatibility_condition_extension_data_boundedness P x) {u : L} (hu : u ≠ 0) : T.compatibility_condition_extension_data_boundedness P (u • x) := by
  obtain ⟨j, hj, hP⟩ := h
  refine ⟨j, by simp [hj, hu], ?_⟩
  convert hP using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem partial_derivative_implies_singular {P : T.tree_truncation_data L} {j : Fin (r + 1)} {v : Fin (r + 1) → L} (h : T.extended_graph_type P j v) : T.compatibility_condition_extension_data_boundedness P v := by
  simpa using subtraction_law_exists.scale_weighted_homogeneous_point T h one_ne_zero

theorem spanning_vectors_proportional {P : T.tree_truncation_data L} {x y : Fin (r + 1) → L} (hx : T.compatibility_condition_extension_data_boundedness P x) (hy : T.compatibility_condition_extension_data_boundedness P y) :
    ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨j, hj, h_coset_prop⟩ := hx
  obtain ⟨i, hi, hPi⟩ := hy
  have h := T.shift_le_eq_smul h_coset_prop hPi
  have hxi : x i ≠ 0 := by
    intro h0
    have := congrFun h j
    simp [h0, hj] at this
  refine ⟨y i / x i, div_ne_zero hi hxi, ?_⟩
  ext l
  have hl := congrFun h l
  simp only [Pi.smul_apply, smul_eq_mul] at hl ⊢
  rw [show x l = x j * ((x j)⁻¹ * x l) by field_simp, hl]
  field_simp

theorem projective_point_unique_with_one {P Q : T.tree_truncation_data L} {x : Fin (r + 1) → L} (hP : T.compatibility_condition_extension_data_boundedness P x) (hQ : T.compatibility_condition_extension_data_boundedness Q x) : P = Q := by
  obtain ⟨j, hj, h_coset_prop⟩ := hP
  exact T.ext h_coset_prop (subtraction_law_exists.normalize_nonzero_coordinate_torus_quotients_and_separation T hQ (T.affine_open_contains_evaluation_range h_coset_prop) hj)

variable {ω : gluing_data_structure_derivation_height_main ρ}

theorem chart_hom_existence (hρ : aeval_scaling_coefficients ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.tree_truncation_data L) :
    ∃ (P' : ω.pointed_stalk_hom L) (x : Fin (r + 1) → L), P'.compatibility_condition_extension_data_boundedness x ∧ T.compatibility_condition_extension_data_boundedness P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.valuation_condition_equiv_invariance hx
  obtain ⟨P', hP'⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ h1.2 ⟨j, hΛ j, by simp [h1.1]⟩
  exact ⟨P', x, hP', partial_derivative_implies_singular T hx⟩

def topointed_stalk_hom (hρ : aeval_scaling_coefficients ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.tree_truncation_data L) : ω.pointed_stalk_hom L :=
  (chart_hom_existence T hρ hΛ P).choose

theorem correspondence_preserves_relation (hρ : aeval_scaling_coefficients ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.tree_truncation_data L) (x : Fin (r + 1) → L) :
    (topointed_stalk_hom T hρ hΛ P).compatibility_condition_extension_data_boundedness x ↔ T.compatibility_condition_extension_data_boundedness P x := by
  obtain ⟨x₀, h1, h2⟩ := (chart_hom_existence T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h1 h
    exact nonscalar_mult_preserves_span T h2 hu
  · obtain ⟨u, hu, rfl⟩ := spanning_vectors_proportional T h2 h
    exact h1.smul hu

theorem to_solution_bijective (hρ : aeval_scaling_coefficients ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.chart_covering_bijection j) :
    Function.Bijective (topointed_stalk_hom (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (chart_hom_existence T hρ hΛ P).choose_spec
    have h3 : (topointed_stalk_hom T hρ hΛ Q).compatibility_condition_extension_data_boundedness x := hPQ ▸ h1
    exact projective_point_unique_with_one T h2 ((correspondence_preserves_relation T hρ hΛ Q x).mp h3)
  · have hrep := gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hrep.ne_zero_of_equiv
    have hj' : P'.1.rep j ≠ 0 := hj
    have boolean_component_weight := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.existence_of_specialization_graded_lifts_homogeneous (hT j) (by simp [hj']) (boolean_component_weight.system_aeval_vanishing hρ)
    refine ⟨P, gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext ((correspondence_preserves_relation T hρ hΛ P _).mpr (partial_derivative_implies_singular T hP)) boolean_component_weight⟩

def predicate_equiv (hρ : aeval_scaling_coefficients ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.chart_covering_bijection j) : T.tree_truncation_data L ≃ ω.pointed_stalk_hom L :=
  Equiv.ofBijective _ (to_solution_bijective T hρ hΛ hT)

theorem integral_basis_equiv_coefficients (hρ : aeval_scaling_coefficients ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.chart_covering_bijection j) (P : T.tree_truncation_data L)
    (x : Fin (r + 1) → L) : (predicate_equiv T hρ hΛ hT P).compatibility_condition_extension_data_boundedness x ↔ T.compatibility_condition_extension_data_boundedness P x :=
  correspondence_preserves_relation T hρ hΛ P x

end main_implication_3
end valuation_height_bounds_4.derivation_height_main
