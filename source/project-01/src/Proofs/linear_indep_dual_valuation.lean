module
public import Proofs.dual_property_symmetry

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace dual_valuation_properties
open Polynomial IntermediateField
open scoped NNReal

namespace linear_independent_spanning

theorem linear_independent_spanning_existence {K E : Type*} [Field K] [Field E] (f : K →+* E) {n : ℕ} (q : Fin n → E) :
    ∃ (m : ℕ) (β : Fin m → E) (lam : Fin n → Fin m → K),
      (letI := f.toAlgebra; LinearIndependent K β) ∧ ∀ j, q j = ∑ l, f (lam j l) * β l := by
  letI := f.toAlgebra
  let S := Submodule.span K (Set.range q)
  haveI : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range q)
  let B := Module.finBasis K S
  have mem : ∀ j, q j ∈ S := fun j => Submodule.subset_span ⟨j, rfl⟩
  refine ⟨_, fun l => (B l : E), fun j l => B.repr ⟨q j, mem j⟩ l,
    B.linearIndependent.map' S.subtype (Submodule.ker_subtype S), fun j => ?_⟩
  have h := congrArg Subtype.val (B.sum_repr ⟨q j, mem j⟩)
  rw [Submodule.coe_sum] at h
  exact h.symm

end linear_independent_spanning

open linear_independent_spanning in
theorem dual_valuation_compatibility_property_dual_valuation_properties_3 : linear_independent_spanning := by
  intro K L E F _ _ _ _ _ _ _ c u v y hC ratio_le_sum_cross hy
  obtain ⟨hsq, h_linear_map, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := hC
  obtain ⟨h_decomp_2, hy_coeff, h_third_component_11, h_fourth_comp⟩ := hy
  have e1 : ∀ k : K, algebraMap E F (algebraMap K E k) = c (algebraMap K L k) := fun k =>
    RingHom.congr_fun hsq k
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ R : K[X], aeval (c y) (R.map (algebraMap K E)) = c (aeval y R) := fun R => by
    rw [aeval_def, eval₂_map, hsq, aeval_def, hom_eval₂]
  set p := minpoly K y with hp
  set n := p.natDegree with hn
  set P := p.map (algebraMap K E) with hP
  have p_eq_maximal_ideal : P.Monic := (minpoly.monic h_decomp_2).map _
  have hPdeg : P.natDegree = n := (minpoly.monic h_decomp_2).natDegree_map _
  have h_deriv_approx : aeval (c y) P = 0 := by rw [hP, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hp, minpoly.aeval, map_zero]
  have hint : IsIntegral E (c y) := ⟨P, p_eq_maximal_ideal, by rwa [aeval_def] at h_deriv_approx⟩
  have hind : ∀ q : Fin n → E, ∑ j, algebraMap E F (q j) * c y ^ (j : ℕ) = 0 → ∀ j, q j = 0 := by
    intro q hq
    obtain ⟨m, β, lam, hβ, hrep⟩ := linear_independent_spanning_existence (algebraMap K E) q
    have hg : ∀ l, ∑ j, algebraMap K L (lam j l) * y ^ (j : ℕ) = 0 := by
      letI : Algebra L F := c.toAlgebra
      refine Fintype.linearIndependent_iff.mp (h_linear_map m β hβ) (fun l => ∑ j, algebraMap K L (lam j l) * y ^ (j : ℕ)) ?_
      show ∑ l, c (∑ j, algebraMap K L (lam j l) * y ^ (j : ℕ)) * algebraMap E F (β l) = 0
      calc _ = ∑ l, ∑ j, algebraMap E F (algebraMap K E (lam j l)) * c y ^ (j : ℕ) * algebraMap E F (β l) := by
              simp only [map_sum, map_mul, map_pow, e1, Finset.sum_mul]
        _ = ∑ j, ∑ l, algebraMap E F (algebraMap K E (lam j l)) * c y ^ (j : ℕ) * algebraMap E F (β l) :=
              Finset.sum_comm
        _ = ∑ j, algebraMap E F (q j) * c y ^ (j : ℕ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hrep j, map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [map_mul]
              ring
        _ = 0 := hq
    have hz : ∀ j l, lam j l = 0 := fun j l =>
      Fintype.linearIndependent_iff.mp (linearIndependent_pow y) (fun j => lam j l)
        (by simpa [Algebra.smul_def] using hg l) j
    intro j
    rw [hrep j]
    simp [hz]
  have exists_orthogonal_nilpotent_element : minpoly E (c y) = P := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) p_eq_maximal_ideal (minpoly.dvd E (c y) h_deriv_approx) ?_).symm
    rw [hPdeg]
    by_contra hlt
    push_neg at hlt
    have hsum : ∑ j : Fin n, algebraMap E F ((minpoly E (c y)).coeff j) * c y ^ (j : ℕ) = 0 := by
      have h := minpoly.aeval E (c y)
      rw [aeval_eq_sum_range' hlt, Finset.sum_range] at h
      simpa [Algebra.smul_def] using h
    have h0 : minpoly E (c y) = 0 := by
      ext i
      rw [coeff_zero]
      rcases lt_or_ge i n with hi | hi
      · exact hind _ hsum ⟨i, hi⟩
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hi)
    exact minpoly.ne_zero hint h0
  refine ⟨hint, ?_, fun i => ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ Subfield.closure (Set.range c ∪ Set.range (algebraMap E F)) := by
      rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
      exact Subfield.mem_top x
    refine (Subfield.closure_le (t := (E⟮c y⟯).toSubfield)).mpr ?_ hx
    rintro _ (⟨l, rfl⟩ | ⟨e, rfl⟩)
    · have hl : l ∈ K⟮y⟯.toSubalgebra := by simp [hy_coeff]
      rw [adjoin_simple_toSubalgebra_of_isAlgebraic h_decomp_2.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval] at hl
      obtain ⟨R, rfl⟩ := (AlgHom.mem_range _).mp hl
      show c (aeval y R) ∈ E⟮c y⟯
      rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
      exact algebra_adjoin_le_adjoin (F := E) (S := {c y}) (aeval_mem_adjoin_singleton _ _)
    · exact IntermediateField.algebraMap_mem _ e
  · rw [exists_orthogonal_nilpotent_element, hP, coeff_map, e1, ratio_le_sum_cross]
    exact h_third_component_11 i
  · rw [exists_orthogonal_nilpotent_element, hP, derivative_map, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ratio_le_sum_cross]
    exact h_fourth_comp

end dual_valuation_properties
end bounded_height_framework_2.gaussian_theta_transformations.Dual
