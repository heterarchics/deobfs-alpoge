module
public import Proofs.derivation_aeval_evaluation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace implication_chain_ab

theorem derivation_expansion_dual_basis (S : number_field_setup) (hC : divisibility_closure_condition) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.good_point_condition_good_points_derivations o ζ) (Φ : S.ω.good_basis_structure_derivation_height_main o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (h_transitive : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {L : Type} [Field L] [Algebra S.k L] (x : Fin (S.r + 1) → L) (hx : S.ω.base_point_condition b x)
    (D : Derivation S.k L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.gen_element_of_index_schanuel_main_existence a b x D * aeval x (d a l) := by
  obtain ⟨K₀, _, _, _, _, Z, -, morphism_evaluation_at_points⟩ := number_field_setup.existence_of_special_extension_derivation_height_main hC S hgen
  let Ω := AlgebraicClosure L
  let h_ring_hom_2 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := h_ring_hom_2.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (h_ring_hom_2.commutes c).symm
  obtain ⟨D₁, obtain_extra⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (E := S.k) (C := L) (K := Ω) D
  have hE : ∀ f : S.E, D₁ (algebraMap S.E Ω f) = 0 := fun f =>
    derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure D₁ (Algebra.IsAlgebraic.isAlgebraic (R := S.k) f).algebraMap
  obtain ⟨h_exists_place, h_image_subset_2⟩ := derivation_extension_and_kernel_structure.exists_over_prime (E := S.k) (C := S.E) (K := Ω) D₁ hE
  have hc : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap L Ω (x m)) p = algebraMap L Ω (aeval x p) := fun p =>
    tensor_product_transcendence_degree.aeval_alg_hom_commute (IsScalarTower.toAlgHom S.k L Ω) x p
  have h_sub_eq : S.ω.base_point_condition b fun m => algebraMap L Ω (x m) :=
    ⟨hx.1, show algebraMap L Ω (x b) = 1 by rw [hx.2.1, map_one], fun i => by rw [hc, hx.2.2 i, map_zero]⟩
  have key := derivation_evaluation_formula_derivation_aeval_identities S hgen Φ hb h_transitive d hd morphism_evaluation_at_points _ h_sub_eq h_exists_place l
  apply (algebraMap L Ω).injective
  rw [← obtain_extra, ← h_image_subset_2, key, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, map_mul, map_sum, hc, h_image_subset_2, obtain_extra]

end implication_chain_ab

theorem is_derivation_height_main_4 : implication_chain_ab := by
  intro hC h_one_le_prod k _ _ r ι ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat K _ _ o ζ hgen b hb
  classical
  by_cases h_transitive : ζ b = 0
  · refine ⟨fun _ _ => 0, fun L _ _ x hx D l => absurd ?_ (one_ne_zero (α := L))⟩
    obtain ⟨P, hP⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
    have h0 := hgen.2.2 L P (X b) 1 (isHomogeneous_X k b) (by simp [h_transitive])
    obtain ⟨u, -, hxu⟩ := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P).kernel_eq_image_pi_smul hP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact this
  obtain ⟨Φ⟩ := h_one_le_prod k r ι ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat K o ζ hgen
  have hreg := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hreg
  choose h hh using hreg
  obtain ⟨lam, is_homogeneous_2⟩ := implication_chain_ab.linear_independent_dual_basis Φ.independent
  refine ⟨fun a l => ∑ j, C (lam a j) * h j l, fun L _ _ x hx D l => ?_⟩
  have hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
      Φ.D i (ζ l / ζ b) := by
    intro i l
    have e1 : ∀ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
        ∑ j, algebraMap k K (Φ.e i a * lam a j) * aeval (fun m => ζ m / ζ b) (h j l) := fun a => by
      simp only [map_sum, map_mul, aeval_C, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, is_homogeneous_2]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), map_zero, zero_mul]) (by simp)]
    rw [if_pos rfl, map_one, one_mul, hh]
  exact implication_chain_ab.derivation_expansion_dual_basis
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := homogeneous_submodule_as_span, closed := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat,
      E := AlgebraicClosure k } hC hgen Φ hb h_transitive _ hd x hx D l

end valuation_height_bounds_4.derivation_height_main
