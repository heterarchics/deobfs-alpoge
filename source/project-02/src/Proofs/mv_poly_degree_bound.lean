module
public import Proofs.bounded_degree_witness
public import Proofs.spec_map_factorization
public import Proofs.coeff_bound_arithmetic_2
public import Proofs.coeff_sum_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
open Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.coefficientwise_boundedness

namespace eval_rename_degree_bound

theorem lift_commutes_with_evaluation {γ ι S : Type} [CommRing S] {s : ℕ} (c : γ → S) (u : ι → S) (t : Fin s → S) (θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom (Sum.elim c u) t θ (W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom) =
      poly_eval_via_split_hom c t θ W := by
  unfold poly_eval_via_split_hom
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => by simp [ring_hom_from_pq]) (fun i => ?_)
  cases i <;> simp [ring_hom_from_pq]

theorem bound_from_degree {τ : Type} {b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (h : bounded_univariate_poly_of_mv b F) :
    field_extension_data b b F := h

end eval_rename_degree_bound

open eval_rename_degree_bound in
theorem monic_divisibility_implies_bounded_degree_witness : implies_monic_to_witness := by
  intro _ γ ι s b W D P hW h_bound_99 h_param_power_bound hPb
  classical
  set W' : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
    W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom with h_w_def_5
  have hW' : W'.Monic := hW.map _
  have total_coeff_degree : W'.natDegree = W.natDegree := hW.natDegree_map _
  set F := (D * P) ^ W'.natDegree %ₘ W' with hF
  have field_ext_data : field_extension_data b b W' := by
    refine ⟨natDegree_map_le.trans h_bound_99.1, fun k => ?_⟩
    rw [coeff_map]
    have hinj : Function.Injective (Sum.map (Sum.inl : γ → γ ⊕ ι) (id : Fin s → Fin s)) :=
      Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩
    exact bounded_height_framework.height_bound_conjectures.equal_sums_powers_main.derivation_interpolation_data.card_bound_property.height_rename_injective_number_field_approximation_and_witt_vectors hinj (h_bound_99.2 k)
  have hsF : field_extension_data b ((b + 2) ^ 4) F := by
    have h1 := poly_degree_coeff_bound_mul (bound_from_degree h_param_power_bound) (bound_from_degree hPb)
    have h2 := power_bound_preservation h1 W'.natDegree
    have hd : W'.natDegree ≤ b := total_coeff_degree ▸ h_bound_99.1
    have h3 := mod_by_monic_bound hW' field_ext_data h2
    refine monotone_in_L h3 le_rfl ?_
    have e1 : W'.natDegree * (b + b) ≤ b * (2 * b) := by nlinarith
    have e2 : W'.natDegree * (b + b + (b + 1) + (W'.natDegree + 1) * (b + b + 1)) ≤
        b * (3 * b + 1 + (b + 1) * (2 * b + 1)) := by
      apply Nat.mul_le_mul hd
      have : (W'.natDegree + 1) * (b + b + 1) ≤ (b + 1) * (2 * b + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have eval_one_neg_three_sum_twelve : (b + 1) * (W'.natDegree * (b + b)) ≤ (b + 1) * (b * (2 * b)) := Nat.mul_le_mul_left _ e1
    calc _ ≤ b * (3 * b + 1 + (b + 1) * (2 * b + 1)) + (b + 1) * (b * (2 * b)) + (b * (2 * b) + 2) := by
          linarith
      _ ≤ (b + 2) ^ 4 := by
          ring_nf
          nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4), Nat.zero_le (b ^ 2)]
  obtain ⟨κ, _, E, hE, hiff⟩ := spec_map_vanishing.spec_map_zero_factorization F _ hsF.2
  refine ⟨κ, inferInstance, E, hE, fun S _ c u => ?_⟩
  rw [← hiff S (Sum.elim c u), hF, ← spec_evaluation_divisibility.divisibility_iff_remainder_map_zero (Sum.elim c u) hW']
  refine forall_congr' fun S' => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun t =>
    forall_congr' fun θ => ?_
  have hcomp : algebraMap S S' ∘ Sum.elim c u = Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u) := by
    funext x; cases x <;> rfl
  rw [hcomp, lift_commutes_with_evaluation]
  have hmul : poly_eval_via_split_hom (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ (D * P) =
      poly_eval_via_split_hom (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D *
        poly_eval_via_split_hom (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ P := by
    simp [poly_eval_via_split_hom, eval₂_mul]
  rw [hmul]
  constructor
  · intro h h_w_nonneg
    by_cases hD : poly_eval_via_split_hom (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D = 0
    · rw [hD, zero_mul]
    · rw [h h_w_nonneg hD, mul_zero]
  · intro h h_w_nonneg hD
    exact (mul_eq_zero.mp (h h_w_nonneg)).resolve_left hD

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
