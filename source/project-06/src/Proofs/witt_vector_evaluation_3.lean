import Proofs.irreducibility_height_bounds
import Proofs.witt_vector_norm_filtration

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound (reindex_dependency_map witt_vector_map_rename_coeff witt_vector_rename_preserves_valuation_bound weighted_sum_map_domain_scaling)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open D (uniform_degree_two constant_level_map witt_vector_restriction_alg_hom norm_set_monotone_membership valuation_set_monotone_valuation_set_filtration_properties ball_product_bound norm_set_scaling product_norm_set_bound eval_rename_comp rename_preserves_membership_weight_bound_inductive_estimates
  witt_map_restriction_comp_C ev_restriction_commutes norm_set_restriction_preservation witt_map_index_commute)

namespace witt_vector_evaluation_bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ} {R : Type} [CommRing R]

def per_component_poly_eval (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    tree_truncation_data p (Fin 2) (computable_with_exp_bound K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (teichm_ller_lift p uniform_degree_two K) (MvPolynomial.map (σ i) (ρ q))

def combined_poly_eval (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) :
    tree_truncation_data p (Fin 2 × Fin d) (computable_with_exp_bound K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => teichm_ller_lift p (constant_level_map d) K (l, q.2)) (ρ q.1)

theorem witt_vector_eval_map_compat (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    tree_truncation_data.map (witt_vector_restriction_alg_hom K i : computable_with_exp_bound K uniform_degree_two →+* computable_with_exp_bound K (constant_level_map d)) (per_component_poly_eval σ ρ i) = fun j => combined_poly_eval σ ρ (j, i) := by
  funext j
  simp only [tree_truncation_data.map, per_component_poly_eval, combined_poly_eval]
  rw [eval₂_comp_left, eval₂_map, witt_map_restriction_comp_C]
  congr 1
  funext l
  exact witt_vector_map_rename_coeff (φ := fun l : Fin 5 => (l, i)) (h_dep := uniform_degree_two) (dep := constant_level_map d) (fun _ => rfl) l

theorem witt_vector_height_inequality (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (evaluation_submodule_bounded_height_framework p K 2 k (per_component_poly_eval σ ρ i)).map (witt_vector_restriction_alg_hom K i).toLinearMap ≤ evaluation_submodule_bounded_height_framework p K 2 k' (combined_poly_eval σ ρ) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (reindex_dependency_map (fun j : Fin 2 => (j, i)) (h_dep := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_preserves_membership_weight_bound_inductive_estimates (ω := 1) _ _ hA'.1, witt_vector_rename_preserves_valuation_bound (ω := 1) _ (norm_set_monotone_membership hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [ev_map_commute, witt_vector_eval_map_compat]
  exact (DFunLike.congr_fun (eval_rename_comp (h_dep := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (combined_poly_eval σ ρ)) A).symm

theorem witt_submodule_membership_transfer (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R)
    (n k coarse_degree_bound : ℕ) (hk : coarse_degree_bound ≤ k) (i : Fin d) {P : computable_with_exp_bound K uniform_degree_two}
    (hP : P ∈ (Submodule.span K {map_stab p uniform_degree_two K (X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 coarse_degree_bound (per_component_poly_eval σ ρ i)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 coarse_degree_bound) :
    witt_vector_restriction_alg_hom K i P ∈ Submodule.span K {map_stab p (constant_level_map d) K (X (0, i)) ^ (n + 1)} * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) K 1 coarse_degree_bound ⊔
      evaluation_submodule_bounded_height_framework p K 2 k (combined_poly_eval σ ρ) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) K 1 coarse_degree_bound := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {map_stab p uniform_degree_two K (X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 coarse_degree_bound (per_component_poly_eval σ ρ i) ≤
      (Submodule.span K {map_stab p (constant_level_map d) K (X (0, i)) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 k (combined_poly_eval σ ρ)).comap
        (witt_vector_restriction_alg_hom K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, witt_map_index_commute]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (witt_vector_height_inequality σ ρ i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {map_stab p uniform_degree_two K (X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 coarse_degree_bound (per_component_poly_eval σ ρ i)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 coarse_degree_bound ≤ ((Submodule.span K {map_stab p (constant_level_map d) K (X (0, i)) ^ (n + 1)} ⊔
        evaluation_submodule_bounded_height_framework p K 2 k (combined_poly_eval σ ρ)) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) K 1 coarse_degree_bound).comap (witt_vector_restriction_alg_hom K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v boolean_component_weight => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (norm_set_restriction_preservation (ω := 1) i boolean_component_weight)
  exact h2 hP

end witt_vector_evaluation_bounds
open witt_vector_evaluation_bounds

theorem existence_nonvanishing_evaluation_irreducibility_height_bounds {d k p n c : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (z : Fin 5 → R) (ω : Fin 5 → ℝ)
    {h_index_construction : ℝ} (hτ : 0 ≤ h_index_construction) (build_W_prime_M_F_from_E : n + 1 ≤ c) (hk : 2 * d * c ≤ k)
    (hP : ∀ i, ∃ P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω n ∧
      P ∈ (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 c (per_component_poly_eval σ ρ i)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c ∧
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two (fun l => σ i (z l)) P ≠ 0) :
    ∃ nonzero_c4_c6 ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 k (combined_poly_eval σ ρ)
        (fun q => h_index_construction * ω q.1) (fun _ => d * n * h_index_construction) (fun _ _ => (∏ i, map_stab p _ _ (X ((0 : Fin 5), i))) ^ (n + 1)) 1,
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) nonzero_c4_c6 ≠ 0 := by
  classical
  choose P hP1 hP2 h_theta h_fourth_chosen using hP
  have h_root_height_bound : (d : ℝ) * c ≤ k := by
    have : d * c ≤ k := (Nat.mul_le_mul_right c (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have d_bound_le_k : (d : ℝ) * (2 * c) ≤ k := by
    have : d * (2 * c) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, witt_vector_restriction_alg_hom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i (P i), ?_, ?_⟩
  · have total_coeff_degree : ∏ i, witt_vector_restriction_alg_hom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i (P i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
      refine norm_set_monotone_membership (ball_product_bound _ _ (fun _ => (c : ℝ)) fun i _ => norm_set_restriction_preservation (ω := 1) i (hP1 i)) ?_
      simpa using h_root_height_bound
    have hwt : ∏ i, witt_vector_restriction_alg_hom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i (P i) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun q => h_index_construction * ω q.1) (d * n * h_index_construction) := by
      refine norm_set_monotone_membership (ball_product_bound _ _ (fun _ => h_index_construction * (n : ℝ)) fun i _ =>
        norm_set_restriction_preservation (ω := fun q => h_index_construction * ω q.1) i (norm_set_scaling hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have log_bound : ∏ i, witt_vector_restriction_alg_hom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i (P i) ∈
        (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {(∏ i : Fin d, map_stab p (constant_level_map d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (0, i))) ^ (n + 1)} ⊔
          evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 k (combined_poly_eval σ ρ)) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (constant_level_map d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (0, i)) ^ (n + 1)} ≤
          weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((n + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : map_stab p (constant_level_map d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (0, i)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((1 : ℕ) : ℝ) :=
          witt_filtration_valuation_bound.weight_eq_subset_weight_le (algebra_map_homogeneous_degree_bound (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx (n + 1)
      have hy := fun i : Fin d => witt_submodule_membership_transfer σ ρ n k c
        ((Nat.le_mul_of_pos_left c (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (h_theta i)
      have hc : ∀ i : Fin d, witt_vector_restriction_alg_hom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i (P i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (c : ℝ) :=
        fun i => norm_set_restriction_preservation (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
      have one_le_exp_beta : ((n + 1 : ℕ) : ℝ) + c ≤ 2 * c := by
        have : ((n + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast build_W_prime_M_F_from_E
        linarith
      have key := (product_norm_set_bound _ _ _ one_le_exp_beta (by linarith : (c : ℝ) ≤ 2 * c)
        (by linarith : (c : ℝ) ≤ 2 * c) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v boolean_component_weight => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (valuation_set_monotone_valuation_set_filtration_properties h_root_height_bound boolean_component_weight))
        (Submodule.mul_le.2 fun u hu v boolean_component_weight => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (valuation_set_monotone_valuation_set_filtration_properties d_bound_le_k boolean_component_weight))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨total_coeff_degree, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => log_bound⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [ev_restriction_commutes]; exact h_fourth_chosen i


theorem commutation_map_ring_hom_holds : commutation_map_ring_hom := by
  intro a N R S _ _ φ G m0 q
  have key : weighted_homogenization_irreducibility_height_bounds a N (G.map (Polynomial.mapRingHom φ)) = MvPolynomial.map φ (weighted_homogenization_irreducibility_height_bounds a N G) := by
    unfold weighted_homogenization_irreducibility_height_bounds
    rw [Polynomial.sum_eq_of_subset (p := G.map (Polynomial.mapRingHom φ)) _ (fun _ => by simp)
      (Polynomial.support_map_subset _ _), Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.sum_eq_of_subset (p := (G.coeff i).map φ) _ (fun _ => by simp) (Polynomial.support_map_subset _ _),
      Polynomial.sum_def, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  fin_cases q
  · simp only [density_x, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [key, map_rename]
  · simp [density_x]

end bounded_height_framework.irreducibility_height_bounds
