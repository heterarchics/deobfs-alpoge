module
public import Proofs.cyclotomic_modular_valuation
public import Proofs.sl2_stabilizer_weil

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 Matrix
open scoped MatrixGroups Classical

namespace cyclotomic_galois_realization

variable {p : ℕ} [Fact p.Prime]

theorem stabilizer_sum_invariance {M : Type*} [AddCommMonoid M] {H : Subgroup SL(2, ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ H) (h : SL(2, ZMod p) → M) :
    ∑ n ∈ Finset.univ.filter (· ∈ H), h (n * g) = ∑ n ∈ Finset.univ.filter (· ∈ H), h n :=
  Finset.sum_nbij' (fun n => n * g) (fun n => n * g⁻¹)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn hg)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn (H.inv_mem hg))
    (fun n _ => by simp [mul_assoc]) (fun n _ => by simp [mul_assoc]) (fun _ _ => rfl)

end cyclotomic_galois_realization

open sl2_stabilizer_weil cyclotomic_galois_realization in
theorem cyclotomic_galois_realization_main : bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois.cyclotomic_galois_realization := by
  intro F _ _ p _ ρ H ι f ζ hW hζ hσ
  have hprim : IsPrimitiveRoot ζ p := std_add_char_is_primitive_root_sl2_stabilizer_weil ι ζ hζ
  set K := IntermediateField.adjoin F {ζ} with h_k_def_2
  choose c h_alg_map_in_e hc using sl2_matrix_entry_in_adjoin (F := F) ι ζ hζ ρ hW
  let Z : ((Fin 3 → ZMod p) → AlgebraicClosure F) → (Fin 3 → ZMod p) → AlgebraicClosure F :=
    fun h x => ∑ m ∈ Finset.univ.filter (· ∈ H), ∑ y, (∏ i, c m (x i) (y i)) * h y
  have morphism_evaluation_at_points : ∀ h x, ι (Z h x) =
      ∑ m ∈ Finset.univ.filter (· ∈ H), weil_tensor_action ρ m (fun y => ι (h y)) x := by
    intro h x
    simp only [Z, weil_tensor_action, map_sum, map_mul, map_prod, hc]
  have hfix : ∀ σ ∈ K.fixingSubgroup, ∀ x, σ (Z f x) = Z f x := by
    intro σ h_sigma_8 x
    have h_derivation_in : ∀ a ∈ K, σ a = a := fun a ha =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp h_sigma_8 a ha
    obtain ⟨g, g_le_poly_bound, hfg⟩ := hσ σ (h_derivation_in ζ (IntermediateField.mem_adjoin_simple_self F ζ))
    have map_homogeneous_eq : σ (Z f x) = Z (fun y => σ (f y)) x := by
      simp only [Z, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun i _ => h_derivation_in _ (h_alg_map_in_e _ _ _)
    apply ι.injective
    rw [map_homogeneous_eq, morphism_evaluation_at_points, morphism_evaluation_at_points]
    simp_rw [hfg]
    rw [show (fun y => weil_tensor_action ρ g (fun y => ι (f y)) y) = weil_tensor_action ρ g (fun y => ι (f y)) from rfl]
    simp_rw [sl2_action_composition]
    exact stabilizer_sum_invariance g_le_poly_bound (fun m => weil_tensor_action ρ m (fun y => ι (f y)) x)
  have hmem : ∀ x, Z f x ∈ K := by
    intro x
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ' => hfix σ hσ' x
  have : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨K, inferInstance, NumberField.of_module_finite F K, inferInstance,
    ι.comp (algebraMap K (AlgebraicClosure F)), fun x => ⟨Z f x, hmem x⟩,
    hprim.intermediateField_adjoin_isCyclotomicExtension F, fun a => rfl, fun x => ?_⟩
  show ι (Z f x) = _
  rw [morphism_evaluation_at_points]
  simp only [sum_over_group_elements, Finset.sum_apply]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
