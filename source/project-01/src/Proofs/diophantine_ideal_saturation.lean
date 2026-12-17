import Proofs.diophantine_axiom_framework
import Proofs.saturation_localization
import Proofs.derivation_subalgebra_lift

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open derivation_frame_existence.field_extension_approximation MvPolynomial

theorem valuation_chain_implies_fraction_ring_integral : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.gram_determinant_properties → derivation_localization_bound → exterior_power_derivations := by
  intro full_closure_structure_instance gb lb s N n d a b p c θ k E _ _ _ _ F₀ hθ hF
  obtain ⟨T, fin, hT⟩ := full_closure_structure_instance.prop_finite_descent N n d a b E _ _ hF
  obtain ⟨ε, -, matrix_product_identity_with_ratios⟩ := (full_closure_structure_instance.logHeight_sum_bound s N d).1
  have commutator_N_d := fun (A : Type) [CommRing A] [Algebra k A] (F : approximate_eigen_valuation s N A) D => ((full_closure_structure_instance.matrix_substitution_polynomial s N A F).2.2.2.2.2.2.2.2.2 k D).1
  refine ⟨(Set.range fun α => F₀.coeff α) ∪ T, (mv_polynomial_coefficients_finite _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi h_le_hi hM
  have mem : ∀ t, e * t ∈ A' → t ∈ saturation_subalgebra.adjoin_inverse_eval A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  obtain ⟨G, hG⟩ := alg_indep_elim (saturation_subalgebra.adjoin_inverse_eval A' eA) F₀ fun α => mem _ (hA _ (Or.inl ⟨α, rfl⟩))
  have cG : ∀ α, F₀.coeff α = ((G.coeff α : saturation_subalgebra.adjoin_inverse_eval A' eA) : E) := fun α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ α, F₀.coeff α = ((F.coeff α : A) : E) := fun α => by rw [← h_le_hi, coeff_map]; rfl
  have fg_implies_finite_span := hT _ (saturation_subalgebra.adjoin_inverse_eval A' eA).val.toRingHom (logHeight_sum_bound d G) Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [span_2, coeff_map, matrix_product_identity_with_ratios, matrix_product_identity_with_ratios, cG]; rfl)
  obtain ⟨q, y, residual_vector, hy⟩ := coeff_invert_map A' fg
  let _ := (Subalgebra.inclusion (saturation_subalgebra.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (saturation_subalgebra.adjoin_inverse_eval A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := saturation_subalgebra.implies_loc A' eA e0
  choose m B hB using fun j => lb s N n d a b c θ k A' (saturation_subalgebra.adjoin_inverse_eval A' eA) _ y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (project_x A' (D j) (hD j).1)
    (project_x _ (D j) (saturation_subalgebra.E_element_sum_zero A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) fg_implies_finite_span
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ ((∑ j, m j) * p)), p.factorial * (∑ j, |B j|) ^ (2 * p),
    fun i => (y i ^ ((∑ j, m j) * p)).2, fun φ => ?_⟩
  have le' := saturation_subalgebra.upper_tail_sup A' eA le e0 hi
  have h1 : span_2 (φ.comp (Subalgebra.inclusion le') : saturation_subalgebra.adjoin_inverse_eval A' eA →+* ℂ) (logHeight_sum_bound d G) = span_2 (φ : A →+* ℂ) (logHeight_sum_bound d F) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [span_2, span_2, coeff_map, coeff_map, matrix_product_identity_with_ratios, matrix_product_identity_with_ratios]
      exact congrArg φ (Subtype.ext ((cG _).symm.trans (cF _)))
  have h2 : ∀ j, span_2 (φ.comp (Subalgebra.inclusion le') : saturation_subalgebra.adjoin_inverse_eval A' eA →+* ℂ) (logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems (project_x _ (D j) (saturation_subalgebra.E_element_sum_zero A' eA e0 _ (hD j).1 (hD j).2)) G)) =
      ∑ i, φ (M j i) • span_2 (φ : A →+* ℂ) (logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems (δ i) F)) := fun j => _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
    have h3 : ((∑ i, φ (M j i) • span_2 (φ : A →+* ℂ) (logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems (δ i) F))) β).coeff α = φ (∑ i, M j i * δ i (F.coeff (ε β α))) := by
      rw [Finset.sum_apply, coeff_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, coeff_smul, span_2, coeff_map, matrix_product_identity_with_ratios, commutator_N_d, map_mul, smul_eq_mul]
      rfl
    have h4 : ((∑ i, M j i * δ i (F.coeff (ε β α)) : A) : E) = D j (F.coeff (ε β α) : A) := by
      rw [hM j]; push_cast; rfl
    rw [h3, span_2, coeff_map, matrix_product_identity_with_ratios, commutator_N_d]
    exact congrArg φ (Subtype.ext ((congrArg (D j) ((cG _).symm.trans (cF _))).trans h4.symm))
  have h5 := (gb p _ fun i => bilinear_form_evaluation_ideal_saturation_main_theorems d θ F φ (δ i)).2.2.1 (M.map φ)
  have reduction_coordinate_height_dichotomy : φ M.det = (M.map φ).det := φ.map_det M
  rw [teichmuller_product, mul_comm, reduction_coordinate_height_dichotomy, ← h5]
  have h7 := bound m B (fun i => φ.comp (Subalgebra.inclusion le) (y i)) (by rw [residual_vector, map_one]) _ _
    (fun R hR hy j => hB j (φ.comp (Subalgebra.inclusion le')) R hR hy) (gb p _ _).2.2.2
  simp only [← map_pow] at h7
  refine le_trans (le_of_eq (congrArg derivation_frame_existence.gram_determinant_derivation_frame_existence (_root_.funext fun j => ?_))) h7
  simp only [bilinear_form_evaluation_ideal_saturation_main_theorems]
  rw [h1, h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

end ideal_saturation_main_theorems
