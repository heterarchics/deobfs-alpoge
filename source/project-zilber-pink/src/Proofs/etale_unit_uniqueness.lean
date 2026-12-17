import Proofs.bezout_coprime_structure
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_4
import Proofs.tower_positive_condition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A data_bundle_almost_complex_lattice_automorphic
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound total_variable_type)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {M L L' : ℕ} {α : sq_matrix D.n ℚ} {κ : sq_matrix D.n (contraction_like_map p)}
  {y : vec_2 D.n ℝ} {γ : gl_int D.n}
theorem etale_implies_unit_uniqueness (term_soudpy : etale_standard_property) : unit_uniqueness_condition := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( base_case_30_times_one fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (krull_intersection_zero pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ index_map_2 Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := alpha_is_gamma_image h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, cross_evaluation_commutativity g o o' u (hom_group_action_equiv γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := bezout_with_gamma_dichotomy term_soudpy h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, p_adic_approximation_p_adic_valuation_galois_2 (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => krull_intersection_zero pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ index_map_2 Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := alpha_is_gamma_image h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ index_map_2 y E E' o (hom_group_action_equiv γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (matrix_congruence_left_cancellation o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (relation_M_transitive (relation_M_symmetric t) (embed_det_is_unit g' hasDerivAt_product_scaled)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim)
end almost_complex_lattice_automorphic.pade_approximation_main
