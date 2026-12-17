import Proofs.witt_vector_weight_filtration_2
import Proofs.hensel_lifting_filtration

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.graded_valuation_witt_vectors
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_truncation
open weight_filtration

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B)

theorem ring_hom_preserves_solution {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : hensel_lifting_filtration.is_solution_def 𝓜 c T Θ v) :
    hensel_lifting_filtration.is_solution_def 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
      (fun g => f (c g)) (fun i => f (T i)) P = f (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T P) := fun P => by
    rw [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, polynomial_eval_via_hom
      (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (polynomial_eval_via_hom c T Θ a) :=
      fun a => by
    rw [polynomial_eval_via_hom, polynomial_eval_via_hom, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem ring_hom_preserves_ideal_vanishing {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I
        fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem eval_of_map_eq_algebra_map {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : computable_with_exp_bound K dep) :
    ev K dep (teichm_ller_lift p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (teichm_ller_lift p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_witt_X_is_coeff, variable_filtration_witt_coefficient.coeff_of_witt_poly (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ev_map_C_commute {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : witt_vector_family p ι S)
    (Q : computable_with_exp_bound K dep) : ev K dep (witt_vector_family.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (ev_map_commute (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def truncation_ideal_witt_vector_truncation_3 : Ideal (computable_with_exp_bound S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ field_extension_degree p 1 J})

abbrev truncated_mv_polynomial_ring : Type := computable_with_exp_bound S (fun _ : Fin s => n) ⧸ truncation_ideal_witt_vector_truncation_3 p S s n t

def truncated_witt_vector : witt_vector_family p (Fin s) (truncated_mv_polynomial_ring p S s n t) := witt_vector_family.map (Ideal.Quotient.mk _) (teichm_ller_lift p _ S)

def witt_vector_algebra_map_kappa_filtration_witt : WittVector p S →+* WittVector p (truncated_mv_polynomial_ring p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem eval_of_eq_quotient_mk {K : Type} [CommRing K] [Algebra K S] (Q : computable_with_exp_bound K fun _ : Fin s => n) :
    ev K _ (truncated_witt_vector p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← eval_of_map_eq_algebra_map p]
  exact (ev_map_commute (Ideal.Quotient.mkₐ K (truncation_ideal_witt_vector_truncation_3 p S s n t)) (teichm_ller_lift p _ S) Q).symm

omit [Fact p.Prime] in
theorem quotient_mk_C_eq_algebra_map_witt_vector_truncation_2 (x : S) : Ideal.Quotient.mk (truncation_ideal_witt_vector_truncation_3 p S s n t) (C x) =
    algebraMap S (truncated_mv_polynomial_ring p S s n t) x := rfl

theorem coeff_agreement_under_quotient {P P' : computable_with_exp_bound S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (truncation_ideal_witt_vector_truncation_3 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : grid_index_type fun _ : Fin s => n}
    (left_kernel_of_one_minus_eps : field_extension_degree p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, truncation_ideal_witt_vector_truncation_3, mem_ideal_span_monomial_image] at h
  by_contra kernel_nonzero
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 kernel_nonzero)
  have : field_extension_degree p 1 J' ≤ field_extension_degree p 1 J := by
    rw [← add_tsub_cancel_of_le hle, weighted_sum_additive_in_finsupp]
    exact le_add_of_nonneg_right (finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ field_extension_degree p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
    [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : approximation_teichmuller.frame_data_structure_height_bound_existence Φ B s)

def witt_vector_exponential_map {A : Type} [CommRing A] [Algebra K A]
    (ρ : witt_vector_family p Φ (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : Fin s => n))
    (w : witt_vector_family p Φ A) (ε : witt_vector_family p (Fin s) A) : witt_vector_family p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end witt_vector_truncation

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.graded_valuation_witt_vectors
