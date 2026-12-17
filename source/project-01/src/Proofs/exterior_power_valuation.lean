module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems NumberField Polynomial
open scoped NNReal ENNReal

namespace exterior_power_trivial_case

section subalgebra_extension_existence
variable {L F : Type} [Field L] [Field F] [Algebra L F]

theorem leading_coefficient_characterization {g : ℕ} (hg : g = 0) {φ χ : F} {x y : Fin g → F} (h : eval_2 L φ x = eval_2 L χ y) : φ = χ := by
  subst hg
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) h
  simpa [eval_2, exteriorPower.zeroEquiv_ιMulti] using this

theorem membership_in_subalgebra_via {g : ℕ} (hg : g = 0) {R : Type} [CommRing R] [Algebra R F] (O : Subalgebra R F) {φ : F}
    {x : Fin g → Ω[F⁄L]} (h : differential_form_generated_by L (O : Set F) (φ • exteriorPower.ιMulti F g x)) : φ ∈ O := by
  subst hg
  obtain ⟨n, a, f, ha, e⟩ := h
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) e
  simp only [map_smul, map_sum, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one] at this
  rw [this]
  exact O.sum_mem fun j _ => (ha j).1
end subalgebra_extension_existence

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem dual_existence_trivial_case (a : K →+* dual_algebraic_closure_Q) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* dual_algebraic_closure_Q, proper_flat_pullback_cover_structure a ψ ∧ lattice_matrix_approximation (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* dual_algebraic_closure_Q := a.comp e.symm.toRingHom
  have h_psi_alg_map : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have psi_zero_eq : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => h_psi_alg_map k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap dual_algebraic_closure_Q dual_algebraic_closure_Q).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent dual_algebraic_closure_Q (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent dual_algebraic_closure_Q (ψ ∘ y)) := by
      rw [h₁]
    refine heq.mpr fun n y hy => ?_
    have hfin : Module.finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    have : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    have hn : n ≤ 1 := by simpa [hfin] using hy.fintype_card_le_finrank
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [linearIndependent_unique_iff] at hy ⊢
      exact (map_ne_zero ψ).mpr hy
  · exact eq_top_iff.mpr fun z _ => Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero psi_zero_eq, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [eval_2, inv_mul_cancel₀ psi_zero_eq]

theorem valuation_property_empty_indexed_family (hs : Function.Surjective (algebraMap K E)) : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 K (Fin.elim0 : Fin 0 → E) := by
  have : Module.Finite K E := Module.Finite.equiv
    (AlgEquiv.ofBijective (Algebra.ofId K E) ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv
  exact ⟨algebraicIndependent_empty_type, inferInstance⟩

theorem subfield_element_algebraic_and_valuation_property (w : Valuation ℂ ℝ≥0) (B : Subfield ℂ) (y : ℂ) (hy : y ∈ B) :
    IsAlgebraic B y ∧ valuation_approximation_property_valuation_extension_main_theorems w B y := by
  refine ⟨isAlgebraic_algebraMap (⟨y, hy⟩ : B), ⟨y, hy, rfl⟩, fun h1 => ⟨X - C y, fun i => ?_, ?_, ?_⟩⟩
  · rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> first | (exfalso; omega) | simp [B.one_mem, B.zero_mem, B.neg_mem hy, h1]
  · simp
  · simp

end exterior_power_trivial_case

open exterior_power_trivial_case in
public theorem three_hypotheses_imply_opaque_conclusion : verification_structure_A → valuation_algebraic_independence_characterization → valuation_integer_subalgebra_existence → zero_dimensional_algebra_ring_homomorphism := by
  intro k hG hS K _ A m _ h0
  have hs := ((k.small K A).1 h0).2
  obtain ⟨ψ, hψ, hc⟩ := dual_existence_trivial_case (algebraMap K dual_algebraic_closure_Q) hs h0 (m.coeff : A.function_field_adjoin)
    (fun j => (m.coord j : A.function_field_adjoin)) (by simpa using m.coeff_ne_zero)
  refine ⟨ψ, hψ, hc, fun c hc s => ?_⟩
  have n_complement : ∀ d : K, ψ (algebraMap K _ d) = algebraMap K dual_algebraic_closure_Q d := RingHom.congr_fun hψ.1
  let _ : Algebra dual_algebraic_closure_Q ℂ := (IsAlgClosed.lift (R := ℚ) (S := dual_algebraic_closure_Q) (M := ℂ)).toRingHom.toAlgebra
  let T : PEmpty → ℂ := PEmpty.elim
  obtain ⟨⟨w, T', hT'⟩, hG₂⟩ := hG s PEmpty
  have hT : valuation_formula_valuation_extension_main_theorems s w T := by rwa [show T = T' from funext fun i => i.elim]
  have hw : ∀ d, w (algebraMap dual_algebraic_closure_Q ℂ d) = s.v d := (hG₂ w T hT).2.1
  let ζ : A.function_field_adjoin →+* ℂ := (algebraMap dual_algebraic_closure_Q ℂ).comp ψ
  let B := Subfield.closure (Set.range (lift_to_extended_index K) ∪ Set.range T)
  obtain ⟨O, hO, hle⟩ := hS K PEmpty s w T B B hT rfl le_rfl (fun y hy => subfield_element_algebraic_and_valuation_property w B y hy)
    A.function_field_adjoin 0 Fin.elim0 ζ (valuation_property_empty_indexed_family hs) (RingHom.ext fun d => by simp [ζ, n_complement])
    (fun y => by
      obtain ⟨d, rfl⟩ := hs y
      exact Subfield.subset_closure (Or.inl ⟨d, by simp [ζ, n_complement]⟩))
  have hreg := hc O hO fun r => by
    rw [← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  have hmem : algebraMap K A.function_field_adjoin c * m.coeff ∈ O := by
    refine membership_in_subalgebra_via (L := K) h0 O
      (x := fun j => KaehlerDifferential.D K A.function_field_adjoin (m.coord j : A.function_field_adjoin)) ?_
    simpa [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, smul_smul] using hreg
  have h1 : s.v (algebraMap K dual_algebraic_closure_Q c * ψ m.coeff) ≤ 1 := by
    have := hle _ hmem
    simpa [ζ, hw, n_complement] using this
  simp only [dual_supremum_level, ENNReal.mul_iSup]
  refine iSup₂_le fun v t => iSup_le fun ht => ?_
  obtain ⟨ratio_le_sum_cross, T₀, χ, -, e, rfl⟩ := ht
  have hχ := leading_coefficient_characterization h0 e
  have chi_v_eq : v χ = s.v χ := by simpa using ratio_le_sum_cross.const χ
  rw [← hχ, map_mul] at *
  rw [chi_v_eq, ← hχ]
  exact_mod_cast (by simpa [map_mul] using h1)

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
