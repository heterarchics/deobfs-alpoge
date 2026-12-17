module
public import Proofs.local_embedding_valuation_approx

@[expose] public section

namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial

theorem galois_fixed_element_is_rational_local_embedding_approximation {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (c : L) (h : ∀ γ : L ≃ₐ[ℚ] L, γ c = c) : ∃ r : ℚ, algebraMap ℚ L r = c := by
  have hc : c ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) :=
    (IntermediateField.mem_fixedField_iff _ _).mpr fun γ _ => h γ
  rw [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup] at hc
  exact IntermediateField.mem_bot.mp hc

theorem galois_interpolation_holds : galois_interpolation := by
  intro L _ _ _ ι _ Φ y hy
  classical
  have hinj : Set.InjOn Φ.ρ (Finset.univ : Finset ι) := fun a _ b _ h => Φ.inj h
  obtain ⟨p, total_coeff_degree, heval⟩ : ∃ p : L[X], p.degree < (Finset.univ : Finset ι).card ∧
      ∀ i, p.eval (Φ.ρ i) = y i := by
    refine ⟨Lagrange.interpolate Finset.univ Φ.ρ y, ?_, fun i => ?_⟩
    · exact Lagrange.degree_interpolate_lt y hinj
    · exact Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ i)
  have hfix : ∀ γ : L ≃ₐ[ℚ] L, p.map (γ : L →+* L) = p := by
    intro γ
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj
      (degree_map_le.trans_lt total_coeff_degree) total_coeff_degree fun j _ => ?_
    obtain ⟨i, hi⟩ := Φ.stab_u γ.symm j
    have hj : γ (Φ.ρ i) = Φ.ρ j := by rw [← hi]; exact γ.apply_symm_apply _
    calc (p.map (γ : L →+* L)).eval (Φ.ρ j) = (p.map (γ : L →+* L)).eval (γ (Φ.ρ i)) := by rw [hj]
      _ = γ (p.eval (Φ.ρ i)) := by rw [eval_map]; exact eval₂_at_apply (γ : L →+* L) (Φ.ρ i)
      _ = γ (y i) := by rw [heval i]
      _ = y j := hy γ i j hj
      _ = p.eval (Φ.ρ j) := (heval j).symm
  have hl : p ∈ lifts (algebraMap ℚ L) := (lifts_iff_coeff_lifts p).mpr fun k =>
    galois_fixed_element_is_rational_local_embedding_approximation _ fun γ => by
      have := congrArg (fun f : L[X] => f.coeff k) (hfix γ)
      simpa [coeff_map] using this
  obtain ⟨a, ha⟩ := (mem_lifts p).mp hl
  have block_sign_matrix : a.degree = p.degree := by
    rw [← ha, degree_map_eq_of_injective (algebraMap ℚ L).injective]
  refine ⟨a, ?_, fun i => ?_⟩
  · rw [block_sign_matrix]; simpa using total_coeff_degree
  · rw [aeval_def, ← eval_map, ha, heval i]

end bounded_height_framework.height_bound_implications.Loc
