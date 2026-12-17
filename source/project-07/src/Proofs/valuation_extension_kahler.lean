module
public import Proofs.valuation_lifting_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial bounded_height_framework.V valuation_height_bounds_4.heights_valuations_kahler

namespace valuation_extension_kahler

variable {k F K' : Type} [Field k] [Field F] [Field K'] [Algebra F K']

def extend_valuation (z : valuation_data_diophantine_approximation_framework_2 k F) : valuation_data_diophantine_approximation_framework_2 k K' := ⟨z.A, (algebraMap F K').comp z.φ⟩

theorem extend_valuation_eval (z : valuation_data_diophantine_approximation_framework_2 k F) (c : k) :
    (extend_valuation (K' := K') z).val c = algebraMap F K' (z.val c) := by
  unfold extend_valuation valuation_data_diophantine_approximation_framework_2.val
  split_ifs <;> simp_all

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations {K L : Type} [Field K] [Field L] (z : valuation_data_diophantine_approximation_framework_2 K L) : z.val 1 = 1 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.one_mem, ↓reduceDIte]
  exact z.φ.map_one

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {K L : Type} [Field K] [Field L] (z : valuation_data_diophantine_approximation_framework_2 K L) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.mul_mem ha hb, ha, hb, ↓reduceDIte, ← map_mul]
  rfl

theorem extend_valuation_map_poly (z : valuation_data_diophantine_approximation_framework_2 k F) (B : k[X]) :
    lift_polynomial_heights_valuations_kahler (extend_valuation (K' := K') z) B = (lift_polynomial_heights_valuations_kahler z B).map (algebraMap F K') := by
  simp [lift_polynomial_heights_valuations_kahler, Polynomial.map_sum, extend_valuation_eval]

theorem extend_valuation_spec_eval (z : valuation_data_diophantine_approximation_framework_2 k F) (G : k[X][X]) (t' y' : K') :
    (spec (extend_valuation (K' := K') z) G).evalEval t' y' =
      (spec z G).eval₂ (aeval t' : F[X] →ₐ[F] K').toRingHom y' := by
  simp [spec, evalEval_finsetSum, eval₂_finsetSum, extend_valuation_map_poly, evalEval, eval_map_algebraMap]

theorem map_poly_ne_zero (z : valuation_data_diophantine_approximation_framework_2 k F) {B : k[X]} (hB : B.Monic) : lift_polynomial_heights_valuations_kahler z B ≠ 0 := by
  intro h
  have hc := congrArg (fun p => p.coeff B.natDegree) h
  have hmem : B.natDegree ∈ B.support := by
    rw [mem_support_iff, hB.coeff_natDegree]
    exact one_ne_zero
  simp [lift_polynomial_heights_valuations_kahler, coeff_monomial, hmem, hB.coeff_natDegree, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at hc

theorem kaehler_diff_generator (t' x c : K')
    (h : ∀ D' : Derivation ℤ K' K', (∀ a : F, D' (algebraMap F K' a) = 0) → D' x = c * D' t') :
    KaehlerDifferential.D F K' x = c • KaehlerDifferential.D F K' t' := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K' _).mp fun φ => ?_
  have hD := h ((φ.compDer (KaehlerDifferential.D F K')).restrictScalars ℤ) fun a => by simp
  simpa [sub_eq_zero] using hD

end valuation_extension_kahler

open valuation_extension_kahler in
theorem main_implies_lifting : valuation_extension_kahler := by
  intro hcover reduce_polynomial_identity_to_S k K _ _ _ _ G t y 𝓑 hK hG h_basis aeval_homogeneous_scaling_span_integrality_transcendence Γ''
  subst h_basis
  classical
  obtain ⟨Ξ, h_integral_valuation_lift, S, N, h_stabilizer_3, hcov⟩ := hcover k K 𝓑.D 𝓑.t hK 𝓑.det_t_eq_one 𝓑.witt_polynomial_data_index_type 𝓑.s aeval_homogeneous_scaling_span_integrality_transcendence
  let witness_2 : Finset K := Γ'' ∪ h_integral_valuation_lift ∪ Ξ ∪ Ξ.image 𝓑.D ∪ (Finset.univ ×ˢ Ξ).image fun p => 𝓑.s p.1 / 𝓑.D p.2
  obtain ⟨Γ₀, B, hB, -, hst⟩ := reduce_polynomial_identity_to_S k K G 𝓑.t y 𝓑.D hG witness_2
  refine ⟨Γ₀ ∪ S, fun F _ _ z hz K' _ _ t' y' infimum_related_value => ?_⟩
  have hz₀ : has_basis_decomposition (extend_valuation (K' := K') z) Γ₀ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have bounded_integral_power_and_root : (spec (extend_valuation (K' := K') z) G).evalEval t' y' = 0 := by
    rw [extend_valuation_spec_eval]
    exact infimum_related_value.root
  have hB' : (lift_polynomial_heights_valuations_kahler (extend_valuation (K' := K') z) B).eval t' ≠ 0 := by
    rw [extend_valuation_map_poly, eval_map_algebraMap]
    exact fun h => infimum_related_value.transcendental ⟨_, map_poly_ne_zero z hB, h⟩
  obtain ⟨w, hw, over_field, hwt, hwy, hchain⟩ := hst K' (extend_valuation z) hz₀ t' y' bounded_integral_power_and_root hB'
  have hmem : ∀ g ∈ witness_2, g ∈ w.A := hw.1
  have hd : ∀ g ∈ witness_2, KaehlerDifferential.D F K' (w.val g) = w.val (𝓑.D g) • KaehlerDifferential.D F K' t' :=
    fun g hg => kaehler_diff_generator t' _ _ fun D' hD' =>
      hchain D' 𝓑.det_t_eq_one (fun c => by rw [extend_valuation_eval]; exact hD' _) g hg
  refine ⟨w, ⟨fun g hg => hmem g (by simp [witness_2, hg]), hw.2⟩, fun c hc => ?_, hwt, hwy, fun a => ?_⟩
  · obtain ⟨h₁, h₂⟩ := over_field c hc
    exact ⟨h₁, h₂.trans (extend_valuation_eval z c)⟩
  · refine Submodule.mem_iInf _ |>.mpr fun O => Submodule.mem_iInf _ |>.mpr fun hO => ?_
    have hS : ∀ c ∈ S, w.val (algebraMap k K c) ∈ O := fun c hc => by
      rw [(over_field c (hz.1 c (Finset.mem_union_right _ hc))).2, extend_valuation_eval]
      exact hO _
    obtain ⟨u, hu, complex_sign_to_zmod2, transcendence_basis_implies_intermediate_field_generation, -⟩ := (hcov K' w fun g hg => hmem g (by simp [witness_2, hg])).2 O hS
    refine Submodule.subset_span ⟨w.val (𝓑.s a / 𝓑.D u), transcendence_basis_implies_intermediate_field_generation a, w.val u, (O.valuation_le_one_iff _).mp complex_sign_to_zmod2.le, ?_⟩
    have h₁ : 𝓑.s a / 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, u), Finset.mem_product.mpr ⟨Finset.mem_univ a, hu⟩, rfl⟩))
    have h₂ : 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)))
    have h₃ : w.val (𝓑.s a / 𝓑.D u) * w.val (𝓑.D u) = w.val (𝓑.s a) := by
      rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations w h₁ h₂, div_mul_cancel₀ _ (h_stabilizer_3 u hu)]
    have h₄ := hd u (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
    rw [h₄, smul_smul, h₃]

end bounded_height_framework.valuation_transcendence_main
