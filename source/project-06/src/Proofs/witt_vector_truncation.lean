module
public import Proofs.kappa_function_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence witt_vector_truncation_agreement_core_diophantine_approximation)

namespace witt_vector_truncation
open weight_filtration

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B)

theorem solution_ring_hom_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : is_common_zero_point 𝓜 c T Θ v) :
    is_common_zero_point 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, ring_hom_from_pq (fun g => f (c g)) (fun i => f (T i)) P = f (ring_hom_from_pq c T P) := fun P => by
    rw [ring_hom_from_pq, ring_hom_from_pq, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, poly_eval_via_split_hom (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (poly_eval_via_split_hom c T Θ a) := fun a => by
    rw [poly_eval_via_split_hom, poly_eval_via_split_hom, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero], fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem ideal_condition_ring_hom {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c) : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _


end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem eval_map_commutes_witt_vector_truncation_3 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (Q : computable_with_exp_bound K dep) :
    ev K dep (teichm_ller_lift p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (teichm_ller_lift p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_coeff_at_X, variable_filtration_witt_coefficient.witt_vector_X_coeff (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ev_map_constant {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : tree_truncation_data p ι S)
    (Q : computable_with_exp_bound K dep) : ev K dep (tree_truncation_data.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (ev_map_commute (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def truncation_ideal_witt_vector_truncation_3 : Ideal (computable_with_exp_bound S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ degree_2 p 1 J})

abbrev truncated_mv_polynomial_ring : Type := computable_with_exp_bound S (fun _ : Fin s => n) ⧸ truncation_ideal_witt_vector_truncation_3 p S s n t

def truncated_witt_vector : tree_truncation_data p (Fin s) (truncated_mv_polynomial_ring p S s n t) := tree_truncation_data.map (Ideal.Quotient.mk _) (teichm_ller_lift p _ S)

def witt_vector_map_to_truncation : WittVector p S →+* WittVector p (truncated_mv_polynomial_ring p S s n t) := WittVector.map (algebraMap S _)

variable {p S s n t}

theorem eval_truncated_witt_vector {K : Type} [CommRing K] [Algebra K S] (Q : computable_with_exp_bound K fun _ : Fin s => n) :
    ev K _ (truncated_witt_vector p S s n t) Q = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← eval_map_commutes_witt_vector_truncation_3 p]
  exact (ev_map_commute (Ideal.Quotient.mkₐ K (truncation_ideal_witt_vector_truncation_3 p S s n t)) (teichm_ller_lift p _ S) Q).symm

theorem quotient_mk_C_eq_algebra_map_witt_vector_truncation_3 (x : S) : Ideal.Quotient.mk (truncation_ideal_witt_vector_truncation_3 p S s n t) (C x) = algebraMap S (truncated_mv_polynomial_ring p S s n t) x := rfl

theorem coeff_agreement_below_truncation {P P' : computable_with_exp_bound S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (truncation_ideal_witt_vector_truncation_3 p S s n t) P = Ideal.Quotient.mk _ P') {J : grid_index_type fun _ : Fin s => n}
    (left_kernel_of_one_minus_eps : degree_2 p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, truncation_ideal_witt_vector_truncation_3, mem_ideal_span_monomial_image] at h
  by_contra kernel_nonzero
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 kernel_nonzero)
  have : degree_2 p 1 J' ≤ degree_2 p 1 J := by
    rw [← add_tsub_cancel_of_le hle, weighted_sum_additive_in_finsupp]
    exact le_add_of_nonneg_right (finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ degree_2 p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : combinatorial_data_structure Φ B s)

variable (n) in
def aeval_tower_composition_witt_vector_truncation_3 (v : tree_truncation_data p Φ S) (u : Bool → (WittVector p S)ˣ) :
    computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) (fun _ : tower_data_probabilistic_independence_bounds Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.sub_fin_succ 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def trunc_eval_quotient_hom (v : tree_truncation_data p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : tower_data_probabilistic_independence_bounds Φ s => n) fun _ : Fin s => n) →ₐ[K] truncated_mv_polynomial_ring p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (aeval_tower_composition_witt_vector_truncation_3 𝓜 n κ v u))

theorem map_multivar_poly_eq_eval2_hom (v : tree_truncation_data p Φ S) (u : Bool → (WittVector p S)ˣ) (P : computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : Fin s => n) :
    trunc_eval_quotient_hom 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (truncated_mv_polynomial_ring p S s n t)) (v f)).toRingHom
        (fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) => (truncated_witt_vector p S s n t x.1.1).coeff x.1.2) P := by
  have h : (trunc_eval_quotient_hom (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (truncated_mv_polynomial_ring p S s n t)) (v f)).toRingHom
        (fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) => (truncated_witt_vector p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [trunc_eval_quotient_hom, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, aeval_tower_composition_witt_vector_truncation_3, aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, quotient_mk_C_eq_algebra_map_witt_vector_truncation_3]
      exact (ev_map_commute (IsScalarTower.toAlgHom K S (truncated_mv_polynomial_ring p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [trunc_eval_quotient_hom, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk, truncated_witt_vector, tree_truncation_data.map,
        WittVector.map_coeff, variable_filtration_witt_coefficient.witt_vector_X_coeff]
  exact DFunLike.congr_fun h P

def witt_def_1_plus_map {A : Type} [CommRing A] [Algebra K A] (ρ : tree_truncation_data p Φ (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : Fin s => n))
    (w : tree_truncation_data p Φ A) (ε : tree_truncation_data p (Fin s) A) : tree_truncation_data p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem map_commutes_with_witt_def (v : tree_truncation_data p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : tree_truncation_data p Φ (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (trunc_eval_quotient_hom (K := K) (n := n) 𝓜 t κ v u).toRingHom (witt_vector_lift_witt_vector_weighted_filtration p n ρ f) =
      witt_def_1_plus_map ρ (fun g => witt_vector_map_to_truncation p S s n t (v g)) (truncated_witt_vector p S s n t) f := by
  rw [witt_vector_lift_witt_vector_weighted_filtration, map_add, map_one, witt_def_1_plus_map]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact map_multivar_poly_eq_eval2_hom 𝓜 κ v u _

theorem truncate_map_eq_truncate_kappa (v : tree_truncation_data p Φ S) (u : Bool → (WittVector p S)ˣ) (i : tower_data_probabilistic_independence_bounds Φ s) :
    WittVector.truncate n (WittVector.map (trunc_eval_quotient_hom (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (witt_vector_map_composition_witt_vector_weighted_filtration p n i)) = WittVector.truncate n (witt_vector_map_to_truncation p S s n t (κ.sub_fin_succ 𝓜 v u i)) := by
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff, witt_vector_map_to_truncation, WittVector.map_coeff, witt_vector_map_composition_witt_vector_weighted_filtration, tree_truncation_data.map, WittVector.map_coeff,
    variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : tower_data_probabilistic_independence_bounds Φ s => n) hj, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, trunc_eval_quotient_hom, AlgHom.comp_apply,
    mapAlgHom_apply, map_C, RingHom.coe_coe, aeval_tower_composition_witt_vector_truncation_3, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, quotient_mk_C_eq_algebra_map_witt_vector_truncation_3]
  rfl
end Main

end witt_vector_truncation

open witt_vector_truncation weight_filtration in
theorem main_degree_increment_result : implies_degree_increment := by
  intro witt_lift_plus_teichmuller clear γ Φ B _ s 𝓜 I germ_weighted_count hcomp n t hn
  obtain ⟨N, hN⟩ := witt_lift_plus_teichmuller γ Φ B s 𝓜 I germ_weighted_count hcomp
  refine ⟨n * N * t, fun p _ c hc κ l E k Q R hR hF J left_kernel_of_one_minus_eps => ?_⟩
  obtain ⟨ρ, hρ, h_ih_result_4⟩ := hN p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (t + 1) c hn hc
  have hG := norm_bound_teichmuller_power_eval 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((teichmuller_power_times_evaluate p 𝓜 κ n l E ρ R).coeff J).coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < weight_power_map p a → ((teichmuller_power_times_evaluate p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨mem_closed_sublevel_iff.2 fun b hb => ((mem_closed_sublevel_iff.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', h_witt_eval, h_lift_3⟩ := exists_lift_with_evaluation_identity (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at h_witt_eval, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, witt_vector_map_to_truncation p S s n t (c' g) =
      WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (truncated_mv_polynomial_ring p S s n t)) (c g) := fun g => by
    ext j
    simp only [witt_vector_map_to_truncation, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S (truncated_mv_polynomial_ring p S s n t) _).symm
  have existence_special_eigenvector := solution_ring_hom_map 𝓜 (witt_vector_map_to_truncation p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at existence_special_eigenvector
  have pullback_submodule_prop : ∀ J' : grid_index_type fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ degree_2 p 1 J' →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (truncated_witt_vector p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [eval_truncated_witt_vector, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨tiling_type, v', h_witt_cond, hv'⟩ := h_ih_result_4 (truncated_mv_polynomial_ring p S s n t) (fun i => witt_vector_map_to_truncation p S s n t (T i))
    (truncated_witt_vector p S s n t) (witt_vector_map_to_truncation p S s n t Θ) (fun f => witt_vector_map_to_truncation p S s n t (v f)) existence_special_eigenvector pullback_submodule_prop
  have group_convolution_form := hF (truncated_mv_polynomial_ring p S s n t) ((fun i => witt_vector_map_to_truncation p S s n t (T i)) + truncated_witt_vector p S s n t) tiling_type v'
    (fun b => Units.map (witt_vector_map_to_truncation p S s n t) (u b)) h_witt_cond.1 h_witt_cond.2.1 h_witt_cond.2.2
  have hv'' : ∀ f, witt_vector_truncation_agreement_core_diophantine_approximation n (v' f) (((fun f => witt_vector_map_to_truncation p S s n t (v f)) *
      witt_def_1_plus_map ρ (fun f => witt_vector_map_to_truncation p S s n t (v f)) (truncated_witt_vector p S s n t)) f) := hv'
  have hg0 : (κ.power_param 𝓜 l E v' (fun b => Units.map (witt_vector_map_to_truncation p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.power_param 𝓜 l E v u).coeff 0) *
        (κ.power_param 𝓜 l E (witt_def_1_plus_map ρ (fun f => witt_vector_map_to_truncation p S s n t (v f)) (truncated_witt_vector p S s n t)) 1).coeff 0 := by
    have e : (κ.power_param 𝓜 l E v' (fun b => Units.map (witt_vector_map_to_truncation p S s n t) (u b))).coeff 0 =
        (κ.power_param 𝓜 l E ((fun f => witt_vector_map_to_truncation p S s n t (v f)) *
          witt_def_1_plus_map ρ (fun f => witt_vector_map_to_truncation p S s n t (v f)) (truncated_witt_vector p S s n t))
            (fun b => Units.map (witt_vector_map_to_truncation p S s n t) (u b))).coeff 0 := by
      rw [kappa_truncated_coeff_zero_formula, kappa_truncated_coeff_zero_formula, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, kappa_truncated_multiplicative, kappa_truncated_ring_homomorphism_compat, WittVector.mul_coeff_zero, witt_vector_map_to_truncation, WittVector.map_coeff]
  have h_fiber_product : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (κ.sub_fin_succ 𝓜 v' (fun b => Units.map (witt_vector_map_to_truncation p S s n t) (u b))) R =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => witt_vector_map_to_truncation p S s n t (κ.sub_fin_succ 𝓜 v u i) *
        κ.sub_fin_succ 𝓜 (witt_def_1_plus_map ρ (fun f => witt_vector_map_to_truncation p S s n t (v f)) (truncated_witt_vector p S s n t)) 1 i) R := by
    have h := ev_truncate_congruence (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : tower_data_probabilistic_independence_bounds Φ s => n)
      (fun i => kappa_witt_vector_truncation_compat 𝓜 κ n (fun b => Units.map (witt_vector_map_to_truncation p S s n t) (u b))
        (fun g => variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 (hv'' g)) i)
    rw [h, kappa_multiplicative, show κ.sub_fin_succ 𝓜 (fun f => witt_vector_map_to_truncation p S s n t (v f)) (fun b => Units.map (witt_vector_map_to_truncation p S s n t) (u b))
      = fun i => witt_vector_map_to_truncation p S s n t (κ.sub_fin_succ 𝓜 v u i) from funext (kappa_ring_homomorphism_compat 𝓜 κ _ v u)]
    rfl
  have tower_trunc_eq : trunc_eval_quotient_hom 𝓜 t κ v u (teichmuller_power_times_evaluate p 𝓜 κ n l E ρ R) =
      (κ.power_param 𝓜 l E (witt_def_1_plus_map ρ (fun f => witt_vector_map_to_truncation p S s n t (v f)) (truncated_witt_vector p S s n t)) 1).coeff 0 ^
          p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => witt_vector_map_to_truncation p S s n t (κ.sub_fin_succ 𝓜 v u i) *
        κ.sub_fin_succ 𝓜 (witt_def_1_plus_map ρ (fun f => witt_vector_map_to_truncation p S s n t (v f)) (truncated_witt_vector p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map (trunc_eval_quotient_hom (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := n) 𝓜 t κ v u).toRingHom (witt_vector_lift_witt_vector_weighted_filtration p n ρ f)) =
        witt_def_1_plus_map ρ (fun f => witt_vector_map_to_truncation p S s n t (v f)) (truncated_witt_vector p S s n t) :=
      funext fun f => map_commutes_with_witt_def 𝓜 κ v u ρ f
    have h_first_component_7 : (fun b => Units.map (WittVector.map (p := p) (trunc_eval_quotient_hom (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := n) 𝓜 t κ v u).toRingHom :
        WittVector p (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : tower_data_probabilistic_independence_bounds Φ s => n) fun _ : Fin s => n) →*
          WittVector p (truncated_mv_polynomial_ring p S s n t))
        ((1 : Bool → (WittVector p (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : tower_data_probabilistic_independence_bounds Φ s => n)
          fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : trunc_eval_quotient_hom 𝓜 t κ v u ((κ.power_param 𝓜 l E (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1).coeff 0) =
        (WittVector.map (trunc_eval_quotient_hom (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := n) 𝓜 t κ v u).toRingHom (κ.power_param 𝓜 l E (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [teichmuller_power_times_evaluate, map_mul, map_pow, e1, ← kappa_truncated_ring_homomorphism_compat, hw, h_first_component_7, ev_map_commute]
    congr 1
    refine DFunLike.congr_fun (ev_truncate_congruence (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : tower_data_probabilistic_independence_bounds Φ s => n) fun i => ?_) R
    simp only [tree_truncation_data.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_map_eq_truncate_kappa, ← kappa_ring_homomorphism_compat 𝓜 κ (WittVector.map (p := p)
      (trunc_eval_quotient_hom (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := n) 𝓜 t κ v u).toRingHom) (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1 i, hw, h_first_component_7]
  have hL : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ ((fun i => witt_vector_map_to_truncation p S s n t (T i)) + truncated_witt_vector p S s n t) Q =
      Ideal.Quotient.mk _ (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (tree_truncation_data.map C T + teichm_ller_lift p _ S) Q) := by
    have e : (fun i => witt_vector_map_to_truncation p S s n t (T i)) + truncated_witt_vector p S s n t =
        tree_truncation_data.map (Ideal.Quotient.mkₐ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (truncation_ideal_witt_vector_truncation_3 p S s n t) :
          (computable_with_exp_bound S fun _ : Fin s => n) →+* truncated_mv_polynomial_ring p S s n t)
          (tree_truncation_data.map C T + teichm_ller_lift p _ S) := by
      rw [tree_truncation_data.witt_map_add]
      congr 1
    rw [e, ← ev_map_commute, Ideal.Quotient.mkₐ_eq_mk]
  have length_le_diam : (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (tree_truncation_data.map C T + teichm_ller_lift p _ S) Q).coeff J = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (D p _ J Q) := by
    classical
    rw [truncated_binomial_matrix (tree_truncation_data.map C T) (teichm_ller_lift p _ S) Q (s := insert J (frobenius_composition p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [eval_map_commutes_witt_vector_truncation_3, map_monomial, map_one, ev_map_constant, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
    · intro I _ hI
      rw [eval_map_commutes_witt_vector_truncation_3, map_monomial, map_one, ev_map_constant, coeff_C_mul, coeff_monomial, if_neg hI, mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have main_conjunction_third_group_holds : Ideal.Quotient.mk (truncation_ideal_witt_vector_truncation_3 p S s n t) (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (tree_truncation_data.map C T + teichm_ller_lift p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.power_param 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (aeval_tower_composition_witt_vector_truncation_3 (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝓜 n κ v u :
          (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : tower_data_probabilistic_independence_bounds Φ s => n) →+* S) (teichmuller_power_times_evaluate p 𝓜 κ n l E ρ R)) := by
    rw [← hL, group_convolution_form, hg0, h_fiber_product, map_mul, quotient_mk_C_eq_algebra_map_witt_vector_truncation_3, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← tower_trunc_eq]
    rfl
  have hcoeff : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (D p _ J Q) = (κ.power_param 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v) (fun x => (κ.sub_fin_succ 𝓜 v u x.1.1).coeff x.1.2)
        ((teichmuller_power_times_evaluate p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeff_agreement_below_truncation main_conjunction_third_group_holds left_kernel_of_one_minus_eps
    rw [length_le_diam, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (germ_weighted_count (WittVector p S) c' T Θ v (ideal_condition_ring_hom _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have house_pow_le_pow_house : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv, one_pow]
  rw [hcoeff, h_lift_3 S v u, real_weighted_sum_add, WittVector.mul_coeff_zero, house_pow_le_pow_house]
  linear_combination (-((κ.power_param 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) * aevalTower (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v)
    (fun x => (κ.sub_fin_succ 𝓜 v u x.1.1).coeff x.1.2) ((teichmuller_power_times_evaluate p 𝓜 κ n l E ρ R).coeff J))) * hab

end bounded_height_framework.V.graded_valuation_witt_vectors
