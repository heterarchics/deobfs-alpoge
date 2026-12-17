module
public import Proofs.polynomial_degree_bounds
public import Proofs.bivariate_poly_irreducibility
public import Proofs.adjoin_integral_degree

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k : Type} [Field k]

theorem monic_irreducible_maps_to_ratfunc_irreducible {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    Irreducible (G.map (algebraMap k[X] (RatFunc k))) :=
  (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).1 h

theorem monic_irreducible_has_transcendental_pair_root {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : transcendental_extension_class_valuation_derivation_degree k K) (ξ υ : K), transcendental_pair_structure ξ υ G := by
  set f := G.map (algebraMap k[X] (RatFunc k))
  have hf := monic_irreducible_maps_to_ratfunc_irreducible hm h
  have : Fact (Irreducible f) := ⟨hf⟩
  set ξ : AdjoinRoot f := algebraMap (RatFunc k) (AdjoinRoot f) RatFunc.X
  set υ : AdjoinRoot f := AdjoinRoot.root f
  have hinj : Function.Injective (algebraMap (RatFunc k) (AdjoinRoot f)) :=
    RingHom.injective (algebraMap (RatFunc k) (AdjoinRoot f))
  have hT : Transcendental k ξ := (transcendental_algebraMap_iff hinj).2 RatFunc.transcendental_X
  have hX : ∀ p : k[X], aeval ξ p = algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) := by
    intro p
    rw [aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ u : k[X][Y], aevalAeval ξ υ u = aeval υ (u.map (algebraMap k[X] (RatFunc k))) := by
    intro u
    induction u using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C,
        aevalAeval_Y, hX]
  have h0 : aevalAeval ξ υ G = 0 := by rw [homogeneous_form_eval_diophantine_approximation_main_2, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have htop : adjoin k {ξ, υ} = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    have hξ : ξ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have ratio_eq_first_third : υ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have every_mv_polynomial_is_bounded : ∀ p : k[X], algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) ∈
        adjoin k {ξ, υ} := by
      intro p
      rw [← hX]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hξ n)
    have log_height_rational_bound : ∀ r : RatFunc k, algebraMap (RatFunc k) (AdjoinRoot f) r ∈ adjoin k {ξ, υ} := by
      intro r
      rw [← RatFunc.num_div_denom r, map_div₀]
      exact div_mem (every_mv_polynomial_is_bounded _) (every_mv_polynomial_is_bounded _)
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [← AdjoinRoot.aeval_eq]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (log_height_rational_bound a) (pow_mem ratio_eq_first_third n)
  have hP : transcendental_pair_structure ξ υ G := irreducible_monic_implies_minimal_poly hT hm h0 htop hf
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, ⟨⟨ξ, hT, hP.finite_dimensional_extension_adjoin_eval_coefficients⟩⟩, ξ, υ, hP⟩

theorem hyperbolic_graph_data.Core.irreducible {σ : hyperbolic_graph_data} {x : σ.constraint_type_map_ring_hom_group → k} (h : hyperbolic_graph_data.Core x) (hk : char_not_divides_up_to_c k σ.degree_param_map_ring_hom_group)
    (c : σ.Γ) : Irreducible (hyperbolic_graph_data.eqn_poly x c) := by
  have hn := sigma_field_degree_at_least_eight σ
  refine irreducible_criterion (poly_c_is_monic x c) (poly_c_nat_degree x c) (by omega)
    (fun j => ((poly_c_degree_le x c).coeff_natDegree_bound_linear_recurrence_and_polynomial_bounds j).trans (Nat.sub_le _ _)) hk ?_
  intro u hY h_det_unit_2 hdvd
  obtain ⟨a, rfl⟩ := bivariate_poly_decomposition_linear_recurrence_and_polynomial_bounds_2 hY h_det_unit_2
  rw [iterated_wronskian_is_linear_in_second_argument] at hdvd
  rw [(h.irred c).interpolation_mod_monic_unique (poly_c_is_monic x c) hdvd]
  simp

theorem hyperbolic_graph_data.Core.exists_containment_element {σ : hyperbolic_graph_data} {x : σ.constraint_type_map_ring_hom_group → k} (h : hyperbolic_graph_data.Core x) (hk : char_not_divides_up_to_c k σ.degree_param_map_ring_hom_group) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : transcendental_extension_class_valuation_derivation_degree k K) (ξ υ : K),
      transcendental_pair_structure ξ υ (hyperbolic_graph_data.eqn_poly_base x) :=
  monic_irreducible_has_transcendental_pair_root (hyperbolic_graph_data.poly_c_is_monic x _) (h.irreducible hk _)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
