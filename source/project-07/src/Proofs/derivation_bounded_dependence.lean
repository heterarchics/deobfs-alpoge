module
public import Proofs.schwarz_lemma_wronskian_bound
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace wronskian_height_bound

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨total_coeff_degree, hsum⟩, complex_sign_to_zmod2⟩ := hx
  exact ⟨H, hH, ⟨total_coeff_degree.trans hg, hsum.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, complex_sign_to_zmod2⟩

theorem approx_D_div {G : ℕ → ℕ} (hL : size_bound_class.entropy_admissibility G) (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K)
    (hτ : card E.τ ≤ g) (hD : ∀ i, bounded_dependence_with_constant g E.y (D (E.y i))) (hx : bounded_dependence_with_constant g E.y x) :
    bounded_dependence_with_constant (G (G g)) E.y (D x / x) := by
  obtain ⟨ht_component, -, -, -, -, -, -, derivation_bound, -⟩ := hL
  have rep_zero_witness : bounded_dependence_with_constant (G g) E.y (D x) := derivation_bound E g D x ⟨hτ, hτ, hD⟩ hx
  have hinv : bounded_dependence_with_constant (G g) E.y x⁻¹ := (ht_component E g x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (ht_component E (G g) _ _ rep_zero_witness hinv).2.1

end wronskian_height_bound

theorem main_result_instance_adjugate_derivation_axiom_system : axiom_c_fourth_power_property := by
  intro G hG hL E g s D u hτ hs hD hu
  have hentry : ∀ a i, bounded_dependence_with_constant (G^[2] g) E.y (Matrix.of (fun a i => D a (u i) / u i) a i) :=
    fun a i => wronskian_height_bound.approx_D_div hL E g (D a) (u i) hτ (hD a) (hu i)
  have hcard : card (Fin s) ≤ G^[2] g := by
    simpa using hs.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g)
  have det_bound_divisibility : bounded_dependence_with_constant (G^[3] g) E.y (wronskian_determinant_diophantine_approximation_framework_2_2 D u) := (hL.2.1 E (G^[2] g) (Fin s)).2 _ hcard hentry
  refine ⟨wronskian_height_bound.approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup _).le det_bound_divisibility, ?_⟩
  exact (hL.1 E (G^[3] g) _ _ det_bound_divisibility det_bound_divisibility).2.2.2.1

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
