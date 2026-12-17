import Proofs.monomial_evaluation_computations
import Proofs.witt_vector_weight_filtration

section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.V.graded_valuation_witt_vectors.witt_vector_truncation bounded_height_framework.V.graded_valuation_witt_vectors.weight_filtration
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame witt_vector_truncation_agreement_core_diophantine_approximation)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : computation_structure Φ η ψ ζ)

private theorem commutes_with_ring_hom_number_field_approximation_and_witt_vectors_4 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    monomial_evaluation_witt_vector_approximation_2 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (monomial_evaluation_witt_vector_approximation_2 v u μ) := by
  simp only [monomial_evaluation_witt_vector_approximation_2, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

private theorem multiplicative_split {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    monomial_evaluation_witt_vector_approximation_2 (v * w) u μ = monomial_evaluation_witt_vector_approximation_2 v u μ * monomial_evaluation_witt_vector_approximation_2 w 1 μ := by
  simp only [monomial_evaluation_witt_vector_approximation_2, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

private theorem C_commutes_with_ring_hom_number_field_approximation_and_witt_vectors_2 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.eval_powered_monomial_monomial_evaluation_computations b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.eval_powered_monomial_monomial_evaluation_computations b D v u f) := by
  simp only [computation_structure.eval_powered_monomial_monomial_evaluation_computations, computation_structure.power_param, commutes_with_ring_hom_number_field_approximation_and_witt_vectors_4, map_mul, map_pow]

private theorem C_multiplicative_split_number_field_approximation_and_witt_vectors_2 {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.eval_powered_monomial_monomial_evaluation_computations b D (v * w) u f = 𝒞.eval_powered_monomial_monomial_evaluation_computations b D v u f * 𝒞.eval_powered_monomial_monomial_evaluation_computations b D w 1 f := by
  simp only [computation_structure.eval_powered_monomial_monomial_evaluation_computations, computation_structure.power_param, multiplicative_split, Pi.mul_apply]
  ring

private theorem C_degree_additivity {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.eval_powered_monomial_monomial_evaluation_computations b (D + D') v u f = 𝒞.eval_powered_monomial_monomial_evaluation_computations b D v u f * v f.2 ^ D' := by
  simp only [computation_structure.eval_powered_monomial_monomial_evaluation_computations, pow_add]
  ring

private theorem C_commutes_with_ring_hom_number_field_approximation_and_witt_vectors_3 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.extended_monomial_eval inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.extended_monomial_eval inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [computation_structure.extended_monomial_eval, Sum.elim_inl, computation_structure.indicator_map]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, commutes_with_ring_hom_number_field_approximation_and_witt_vectors_4]
  · simp [computation_structure.extended_monomial_eval]
  · simp [computation_structure.extended_monomial_eval]

private theorem C_multiplicative_split_number_field_approximation_and_witt_vectors_3 {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.extended_monomial_eval inv (v * w) u f i = 𝒞.extended_monomial_eval inv v u f i * 𝒞.extended_monomial_eval inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [computation_structure.extended_monomial_eval, Sum.elim_inl, computation_structure.indicator_map]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, multiplicative_split]
  · simp only [computation_structure.extended_monomial_eval, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [computation_structure.extended_monomial_eval, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

private theorem C_preserves_truncation_number_field_approximation_and_witt_vectors_2 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 m (𝒞.extended_monomial_eval inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [computation_structure.extended_monomial_eval, Sum.elim_inl, computation_structure.indicator_map]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [monomial_evaluation_witt_vector_approximation_2] using hw μ.1
  · simpa [computation_structure.extended_monomial_eval] using hw (inv f.2)
  · simpa [computation_structure.extended_monomial_eval] using (hw g).mul (hw (inv f.2))

private theorem C_preserves_truncation_number_field_approximation_and_witt_vectors_3 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 m (𝒞.eval_powered_monomial_monomial_evaluation_computations b D w 1 f) := by
  simp only [computation_structure.eval_powered_monomial_monomial_evaluation_computations, computation_structure.power_param, monomial_evaluation_witt_vector_approximation_2, Pi.one_apply, one_zpow, Finset.prod_const_one,
      Units.val_one,
    mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).approx_eq_gamma (by ring)
end Classes

private abbrev mv_poly_Witt_two_index (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : Fin s => n

private abbrev mv_poly_Witt_three_index (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

private def add_one_map_Witt (ι : Type) (ρ : tree_lift_data p Φ (mv_poly_Witt_two_index p Φ s n)) :
    tree_lift_data p Φ (mv_poly_Witt_three_index p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
private def constant_C_map_Witt (ι : Type) : tree_lift_data p ι (mv_poly_Witt_three_index p Φ ι s n) :=
  tree_lift_data.map C (teichm_ller_lift p (fun _ : ι => n) (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n))

private theorem truncation_bound_number_field_approximation_and_witt_vectors_6 (hn : 0 < n) {N : ℝ} {ρ : tree_lift_data p Φ (mv_poly_Witt_two_index p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (N * degree_2 p 1 J)) (f : Φ) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n - 1)
        (add_one_map_Witt ι ρ f) :=
  valuation_weight_filtration.coeff_in_filter_scaled.one_2.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact mapped_polynomial_in_filtered_class (hρ f j (by omega))

private theorem truncation_bound_number_field_approximation_and_witt_vectors_7 (hn : 0 < n) (N : ℝ) (i : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1)
        (constant_C_map_Witt p Φ s n ι i) :=
  fun j hj => by
    rw [constant_C_map_Witt, tree_lift_data.map, WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (by omega : j < n),
        one_mul]
    exact constant_variable_in_filtered_class _

private theorem ev_membership_in_filter (hn : 0 < n) (N : ℝ)
    {z : tree_lift_data p ι (mv_poly_Witt_three_index p Φ ι s n)}
    (hz : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n} (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z R ∈
      (filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ filtration_monotone_witt_vector_weighted_filtration algebra_map_in_filtration_zero_weight_filtration (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (valuation_le_iff_scaled_le p hn a k).1 (mem_closed_sublevel_iff.1 hR a ha)
    change witt_p_weight p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
private def aeval_tower_alg_hom : (computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _) X

private theorem frobenius_monomial (a : grid_index_type fun _ : Φ => n) (r : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) :
    aeval_tower_alg_hom p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

private theorem coeff_bound_composition_number_field_approximation_and_witt_vectors (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < witt_p_weight p a → H.coeff a = 0)) :
    aeval_tower_alg_hom p Φ n H ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : degree_2 p 1 a ≤ k := by
    rw [valuation_le_iff_scaled_le p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    rw [mem_closed_sublevel_iff]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [frobenius_monomial]
  exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hH a).1 h1

variable (p s n) in
private def iterated_eval_coeff (ρ : tree_lift_data p Φ (mv_poly_Witt_two_index p Φ s n)) (J : grid_index_type fun _ : Fin s => n)
    (P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n :=
  aeval_tower_alg_hom p Φ n ((ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (constant_C_map_Witt p Φ s n Φ * add_one_map_Witt Φ ρ) P).coeff J)

private theorem iterated_coeff_bound (hn : 0 < n) {N : ℕ} {ρ : tree_lift_data p Φ (mv_poly_Witt_two_index p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (N * degree_2 p 1 J)) {t : ℕ}
    (J : grid_index_type fun _ : Fin s => n) (left_kernel_of_one_minus_eps : degree_2 p 1 J ≤ t) {k : ℕ} {P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) : iterated_eval_coeff p s n ρ J P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := ev_membership_in_filter hn (N : ℝ)
    (fun f => ((truncation_bound_number_field_approximation_and_witt_vectors_7 (s := s) hn (N : ℝ) f).mul (truncation_bound_number_field_approximation_and_witt_vectors_6 (ι := Φ) hn hρ f)).approx_eq_gamma
        (by ring)) hP
  refine coeff_bound_composition_number_field_approximation_and_witt_vectors hn _ fun a => ⟨?_, (hW J a).2⟩
  exact mem_closed_sublevel_iff.2 fun b hb => ((mem_closed_sublevel_iff.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (Nat.cast_nonneg N))

variable (p s n) in
private def ghost_component_def {η ψ ζ : Type} [Fintype η] (𝒞 : computation_structure Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : tree_lift_data p Φ (mv_poly_Witt_two_index p Φ s n)) (f : ψ × Φ)
    (R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ ⊕ Option Φ => n) :
    mv_poly_Witt_three_index p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.eval_powered_monomial_monomial_evaluation_computations b E (add_one_map_Witt (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (constant_C_map_Witt p Φ s n (ζ ⊕ Option Φ) * 𝒞.extended_monomial_eval inv
        (add_one_map_Witt (ζ ⊕ Option Φ) ρ) 1 f) R

private theorem ghost_component_coeff_bound_number_field_approximation_and_witt_vectors (hn : 0 < n) {N : ℝ} {ρ : tree_lift_data p Φ (mv_poly_Witt_two_index p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (N * degree_2 p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : computation_structure Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) :
    ghost_component_def p s n 𝒞 inv b E ρ f R ∈
      (filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N
  have hw : ∀ g, valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 (n - 1) (add_one_map_Witt (ζ ⊕ Option Φ) ρ g) := truncation_bound_number_field_approximation_and_witt_vectors_6 hn hρ
  have scaled_eval_bound : (𝒞.eval_powered_monomial_monomial_evaluation_computations b E (add_one_map_Witt (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    pow_mem_f_zero Ψ (by simpa using C_preserves_truncation_number_field_approximation_and_witt_vectors_3 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have homogeneous_form_eval_diophantine_approximation_main_2 := ev_membership_in_filter hn N (z := constant_C_map_Witt p Φ s n (ζ ⊕ Option Φ) *
    𝒞.extended_monomial_eval inv (add_one_map_Witt (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((truncation_bound_number_field_approximation_and_witt_vectors_7 hn N i).mul (C_preserves_truncation_number_field_approximation_and_witt_vectors_2 𝒞 inv hw f i)).approx_eq_gamma (by ring)) hR
  unfold ghost_component_def
  simpa only [zero_add] using Ψ.mul scaled_eval_bound homogeneous_form_eval_diophantine_approximation_main_2
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]

variable (n) in
private def aeval_tower_from_v_y (v : tree_lift_data p Φ S) (y : tree_lift_data p ι S) :
    (computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : ι => n) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S :=
  aevalTower (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
private def quotient_alg_hom_number_field_approximation_and_witt_vectors (v : tree_lift_data p Φ S) (y : tree_lift_data p ι S) :
    (mv_poly_Witt_three_index p Φ ι s n) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] truncated_mv_polynomial_ring p S s n t :=
  (Ideal.Quotient.mkₐ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _).comp (mapAlgHom (aeval_tower_from_v_y n v y))

private theorem map_truncate_eq_quotient (v : tree_lift_data p Φ S) (y : tree_lift_data p ι S)
    (P : mv_poly_Witt_three_index p Φ ι s n) :
    quotient_alg_hom_number_field_approximation_and_witt_vectors s t v y P = Ideal.Quotient.mk (truncation_ideal_witt_vector_truncation_3 p S s n t)
      (MvPolynomial.map (aeval_tower_from_v_y n v y : (computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

private theorem map_C_eq_eval_Hom (v : tree_lift_data p Φ S) (y : tree_lift_data p ι S) (P : mv_poly_Witt_two_index p Φ s n) :
    quotient_alg_hom_number_field_approximation_and_witt_vectors s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ fun f => WittVector.map (algebraMap S (truncated_mv_polynomial_ring p S s n t))
          (v f)).toRingHom
        (fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) => (truncated_witt_vector p S s n t x.1.1).coeff x.1.2) P := by
  have h : (quotient_alg_hom_number_field_approximation_and_witt_vectors (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ fun f => WittVector.map (algebraMap S (truncated_mv_polynomial_ring p S s n t))
          (v f)).toRingHom
        (fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) => (truncated_witt_vector p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [quotient_alg_hom_number_field_approximation_and_witt_vectors, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, aeval_tower_from_v_y,
          aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, quotient_mk_C_eq_algebra_map_witt_vector_truncation_2]
      exact (ev_map_commute (IsScalarTower.toAlgHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S (truncated_mv_polynomial_ring p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [quotient_alg_hom_number_field_approximation_and_witt_vectors, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
          truncated_witt_vector, tree_lift_data.map,
        WittVector.map_coeff, variable_filtration_witt_coefficient.witt_polynomial_coeff]
  exact DFunLike.congr_fun h P

private theorem witt_map_creata_commutes (v : tree_lift_data p Φ S) (y : tree_lift_data p ι S)
    (ρ : tree_lift_data p Φ (mv_poly_Witt_two_index p Φ s n)) (f : Φ) :
    WittVector.map (quotient_alg_hom_number_field_approximation_and_witt_vectors s t v y).toRingHom (add_one_map_Witt ι ρ f) =
      witt_vector_exponential_map ρ (fun g => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g)) (truncated_witt_vector p S s n t) f := by
  rw [add_one_map_Witt, map_add, map_one, witt_vector_exponential_map]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact map_C_eq_eval_Hom v y _

private theorem truncate_map_frobenius (v : tree_lift_data p Φ S) (y : tree_lift_data p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (quotient_alg_hom_number_field_approximation_and_witt_vectors s t v y).toRingHom
        (constant_C_map_Witt p Φ s n ι i)) =
      WittVector.truncate n (witt_vector_algebra_map_kappa_filtration_witt p S s n t (y i)) := by
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff, witt_vector_algebra_map_kappa_filtration_witt, WittVector.map_coeff, constant_C_map_Witt, tree_lift_data.map,
      WittVector.map_coeff,
    variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : ι => n) hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    quotient_alg_hom_number_field_approximation_and_witt_vectors, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, aeval_tower_from_v_y,
        aevalTower_X,
    Ideal.Quotient.mkₐ_eq_mk, quotient_mk_C_eq_algebra_map_witt_vector_truncation_2]
  rfl

private theorem ev_commute_with_truncation {ρ : tree_lift_data p Φ (mv_poly_Witt_two_index p Φ s n)} (v : tree_lift_data p Φ S)
    {v' : tree_lift_data p Φ (truncated_mv_polynomial_ring p S s n t)}
    (hv' : ∀ g, witt_vector_truncation_agreement_core_diophantine_approximation n (v' g) (witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g) *
      witt_vector_exponential_map ρ (fun g => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g)) (truncated_witt_vector p S s n t) g))
    (P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v' P = quotient_alg_hom_number_field_approximation_and_witt_vectors s t v v
        (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (constant_C_map_Witt p Φ s n Φ * add_one_map_Witt Φ ρ) P) := by
  rw [ev_map_commute]
  refine DFunLike.congr_fun (ev_congr_of_coeff_eq fun g => ?_) P
  rw [variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 (hv' g)]
  simp only [tree_lift_data.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [truncate_map_frobenius, witt_map_creata_commutes]

private theorem ghost_map_eq_ev_composition (v : tree_lift_data p Φ S)
    (H : computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : Φ => n) :
    aeval_tower_from_v_y n v v H = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (aeval_tower_alg_hom p Φ n H) := by
  have h : aeval_tower_from_v_y n v v = (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v).comp (aeval_tower_alg_hom p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, aeval_tower_from_v_y, aeval_tower_alg_hom, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, aeval_tower_from_v_y, aeval_tower_alg_hom, aevalTower_X, ev_coeff_at_X]
  exact DFunLike.congr_fun h H

private theorem ghost_component_multiplicative_identity (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : computation_structure Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : tree_lift_data p Φ (mv_poly_Witt_two_index p Φ s n)} (v : tree_lift_data p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : tree_lift_data p Φ (truncated_mv_polynomial_ring p S s n t)}
    (hv' : ∀ g, witt_vector_truncation_agreement_core_diophantine_approximation n (v' g) (witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g) *
      witt_vector_exponential_map ρ (fun g => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g)) (truncated_witt_vector p S s n t) g))
    (f : ψ × Φ) (R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ ⊕ Option Φ => n) :
    witt_vector_coefficient_evaluation (𝒞.eval_powered_monomial_monomial_evaluation_computations b E v'
        (fun j => Units.map (witt_vector_algebra_map_kappa_filtration_witt p S s n t :
            WittVector p S →* WittVector p (truncated_mv_polynomial_ring p S s n t)) (u j)) f) R
        (𝒞.extended_monomial_eval inv v'
          (fun j => Units.map (witt_vector_algebra_map_kappa_filtration_witt p S s n t :
              WittVector p S →* WittVector p (truncated_mv_polynomial_ring p S s n t)) (u j)) f) =
      algebraMap S (truncated_mv_polynomial_ring p S s n t) ((𝒞.eval_powered_monomial_monomial_evaluation_computations b E v u f).coeff 0 ^ p ^ (n - 1)) *
        quotient_alg_hom_number_field_approximation_and_witt_vectors s t v (𝒞.extended_monomial_eval inv v u f) (ghost_component_def p s n 𝒞 inv b E ρ f R) := by
  set Ψ := quotient_alg_hom_number_field_approximation_and_witt_vectors s t v (𝒞.extended_monomial_eval inv v u f) with hΨ
  set w := witt_vector_exponential_map ρ (fun g => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g)) (truncated_witt_vector p S s n t) with h_w_def
  set u' := fun j =>
    Units.map (witt_vector_algebra_map_kappa_filtration_witt p S s n t : WittVector p S →* WittVector p (truncated_mv_polynomial_ring p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (add_one_map_Witt (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => witt_map_creata_commutes v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (mv_poly_Witt_three_index p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (truncated_mv_polynomial_ring p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.eval_powered_monomial_monomial_evaluation_computations b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.eval_powered_monomial_monomial_evaluation_computations b E v u f).coeff 0) *
        Ψ ((𝒞.eval_powered_monomial_monomial_evaluation_computations b E (add_one_map_Witt (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.eval_powered_monomial_monomial_evaluation_computations b E v' u' f).coeff 0 =
        (𝒞.eval_powered_monomial_monomial_evaluation_computations b E ((fun g => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← C_commutes_with_ring_hom_number_field_approximation_and_witt_vectors_2, ← C_commutes_with_ring_hom_number_field_approximation_and_witt_vectors_2]
      refine congrArg (fun x => 𝒞.eval_powered_monomial_monomial_evaluation_computations b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, C_multiplicative_split_number_field_approximation_and_witt_vectors_2, WittVector.mul_coeff_zero, hu', C_commutes_with_ring_hom_number_field_approximation_and_witt_vectors_2, witt_vector_algebra_map_kappa_filtration_witt, WittVector.map_coeff,
        ← hw, ← h1,
      C_commutes_with_ring_hom_number_field_approximation_and_witt_vectors_2, WittVector.map_coeff]
    rfl
  have he : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (𝒞.extended_monomial_eval inv v' u' f) R =
      Ψ (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (constant_C_map_Witt p Φ s n (ζ ⊕ Option Φ) * 𝒞.extended_monomial_eval inv
          (add_one_map_Witt (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [ev_map_commute]
    refine DFunLike.congr_fun (ev_congr_of_coeff_eq fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.extended_monomial_eval inv v' u' f i) =
        WittVector.truncate n (𝒞.extended_monomial_eval inv
            ((fun g => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g)) * w) u' f i) := by
      rw [← C_commutes_with_ring_hom_number_field_approximation_and_witt_vectors_3, ← C_commutes_with_ring_hom_number_field_approximation_and_witt_vectors_3]
      refine congrArg (fun x => 𝒞.extended_monomial_eval inv x _ f i) (funext fun g => ?_)
      exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 (hv' g)
    rw [e1, C_multiplicative_split_number_field_approximation_and_witt_vectors_3, map_mul, hu', C_commutes_with_ring_hom_number_field_approximation_and_witt_vectors_3]
    simp only [tree_lift_data.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_map_frobenius]
    congr 1
    all_goals first | rfl | rw [C_commutes_with_ring_hom_number_field_approximation_and_witt_vectors_3] | rw [← hw, ← h1, C_commutes_with_ring_hom_number_field_approximation_and_witt_vectors_3]
  rw [witt_vector_coefficient_evaluation, hg, he, ghost_component_def, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
private def sum_inr_alg_equiv (ζ : Type) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option Φ => n) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ fun o => teichm_ller_lift p (fun _ : ζ ⊕ Option Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inr o)

private theorem sum_inr_alg_equiv_ev {ζ S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (z : tree_lift_data p (ζ ⊕ Option Φ) S)
    (X : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Option Φ => n) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z (sum_inr_alg_equiv p n ζ X) = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z).comp (sum_inr_alg_equiv p n ζ) = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, sum_inr_alg_equiv, ev_coeff_at_X]
    rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, ev_coeff_at_X]
    rfl
  exact DFunLike.congr_fun h X

private theorem sum_inr_alg_equiv_coeff_bound {ζ : Type} (hn : 0 < n) {X : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c) : sum_inr_alg_equiv p n ζ X ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c := by
  have h : aeval (fun v : tree_node_tree_pullback_submodule (fun _ : Option Φ => n) =>
      (teichm_ller_lift p (fun _ : ζ ⊕ Option Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun v : tree_node_tree_pullback_submodule (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ (valuation_weight_filtration.weight_filtration_monotone _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ a)
      (fun v : tree_node_tree_pullback_submodule (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff v.2]
      exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ _
    · exact Int.le_floor.2 (by exact_mod_cast (valuation_le_iff_scaled_le p hn a c).1 (mem_closed_sublevel_iff.1 hX a ha))
  have e : sum_inr_alg_equiv p n ζ X = aeval (fun v : tree_node_tree_pullback_submodule (fun _ : Option Φ => n) =>
      (teichm_ller_lift p (fun _ : ζ ⊕ Option Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_closed_sublevel_iff]
  intro b hb
  rw [valuation_le_iff_scaled_le p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

private theorem exists_coefficient_bound_evaluation [Finite Φ] (clear : ramification_existence_statement) (hn : 0 < n) {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : computation_structure Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < witt_p_weight p a → H.coeff a = 0)) :
    ∃ R' : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (v : tree_lift_data p Φ S) (u : η → (WittVector p S)ˣ),
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (𝒞.extended_monomial_eval inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aeval_tower_from_v_y n v (𝒞.extended_monomial_eval inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) (hh : h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c) =>
      clear p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Φ n c h hn hh
  choose sign_order_encard_bounds h_sign_order_bounds h_sign_order_bound using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * sum_inr_alg_equiv p n ζ (sign_order_encard_bounds (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : degree_2 p 1 a ≤ k := by
      rw [valuation_le_iff_scaled_le p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ ⊕ Option Φ => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
      rw [mem_closed_sublevel_iff]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := sum_inr_alg_equiv_coeff_bound (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (mem_closed_sublevel_iff.2 fun b hb => le_of_eq (mem_valuation_set_iff_val_eq.1 (h_sign_order_bounds (H.coeff a) (hH a).1) b hb))
    simpa using mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : grid_index_type fun _ : ζ ⊕ Option Φ => n) (r : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n),
        aeval_tower_from_v_y n v (𝒞.extended_monomial_eval inv v u f) (monomial a r) =
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v r * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (𝒞.extended_monomial_eval inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Φ => n) v).toRingHom
          (fun x : tree_node_tree_pullback_submodule (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.extended_monomial_eval inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.extended_monomial_eval inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, sum_inr_alg_equiv_ev, e, h_sign_order_bound _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

private theorem sum_squared_bound {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, is_match_at⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (h_growth_axioms y))
  have fiber_product_construction : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le fiber_product_construction 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := is_match_at _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]

private theorem witt_vector_eval_as_aeval (T : tree_lift_data p (Fin s) S) (N : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ ((fun i => witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i)) + truncated_witt_vector p S s n t) N =
      Ideal.Quotient.mk _ (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (tree_lift_data.map C T + teichm_ller_lift p _ S) N) := by
  have e : (fun i => witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i)) + truncated_witt_vector p S s n t =
      tree_lift_data.map (Ideal.Quotient.mkₐ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (truncation_ideal_witt_vector_truncation_3 p S s n t) :
        (computable_with_exp_bound S fun _ : Fin s => n) →+* truncated_mv_polynomial_ring p S s n t) (tree_lift_data.map C T + teichm_ller_lift p _ S) := by
    rw [tree_lift_data.witt_map_add]
    congr 1
  rw [e, ← ev_map_commute, Ideal.Quotient.mkₐ_eq_mk]

private theorem ev_coeff_eq_deriv (T : tree_lift_data p (Fin s) S) (N : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)
    (J : grid_index_type fun _ : Fin s => n) :
    (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (tree_lift_data.map C T + teichm_ller_lift p _ S) N).coeff J = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (D p _ J N) := by
  classical
  rw [truncated_binomial_matrix (tree_lift_data.map C T) (teichm_ller_lift p _ S) N (s := insert J (frobenius_composition p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [eval_of_map_eq_algebra_map, map_monomial, map_one, ev_map_constant, coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [eval_of_map_eq_algebra_map, map_monomial, map_one, ev_map_constant, coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem derivation_implies_main_number_field_approximation_and_witt_vectors_2 : derivation_implies_main_number_field_approximation_and_witt_vectors_3 := by
  intro clear a G G' reduce_polynomial_identity_to_S witt_lift_plus_teichmuller γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨germ_weighted_count, hcomp, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hvalid
  obtain ⟨N, three_n_le_gn, hN⟩ := witt_lift_plus_teichmuller γ Φ Unit s 𝓜 I g germ_weighted_count hcomp homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  refine ⟨n * N * t, sum_squared_bound reduce_polynomial_identity_to_S three_n_le_gn, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, h_ih_result_2⟩ := hN p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (t + 1) c hn hc
  have h_one_le_rho : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((N : ℝ) * degree_2 p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have h_witt_vector_prop_2 : ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : tree_lift_data p (Fin s) S)
      (Θ : WittVector p S)
      (v : tree_lift_data p Φ S), witt_vector_map_condition 𝓜 p c T Θ v → ∃ (tiling_type : WittVector p (truncated_mv_polynomial_ring p S s n t))
        (v' : tree_lift_data p Φ (truncated_mv_polynomial_ring p S s n t)),
        witt_vector_map_condition 𝓜 p c ((fun i => witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i)) + truncated_witt_vector p S s n t) tiling_type v' ∧
        ∀ g, witt_vector_truncation_agreement_core_diophantine_approximation n (v' g) (witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g) *
          witt_vector_exponential_map ρ (fun g => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g)) (truncated_witt_vector p S s n t) g) := by
    intro S _ _ T Θ v existence_special_eigenvector
    have hc' : ∀ g, witt_vector_algebra_map_kappa_filtration_witt p S s n t (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) =
        WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (truncated_mv_polynomial_ring p S s n t)) (c g) := fun g => by
      ext j
      simp only [witt_vector_algebra_map_kappa_filtration_witt, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S (truncated_mv_polynomial_ring p S s n t) _).symm
    have frame_height_bound := solution_preserved_under_map 𝓜 (witt_vector_algebra_map_kappa_filtration_witt p S s n t) existence_special_eigenvector
    simp only [hc'] at frame_height_bound
    have pullback_submodule_prop : ∀ J' : grid_index_type fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ degree_2 p 1 J' →
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (truncated_witt_vector p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
      rw [eval_of_eq_quotient_mk, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact h_ih_result_2 (truncated_mv_polynomial_ring p S s n t) (fun i => witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i))
      (truncated_witt_vector p S s n t) (witt_vector_algebra_map_kappa_filtration_witt p S s n t Θ) (fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f)) frame_height_bound pullback_submodule_prop
  refine ⟨fun J P => iterated_eval_coeff p s n ρ J P, fun J left_kernel_of_one_minus_eps => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := iterated_coeff_bound hn h_one_le_rho J left_kernel_of_one_minus_eps hP
    refine mem_closed_sublevel_iff.2 fun b hb => ((mem_closed_sublevel_iff.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, h_mem_span⟩ := hP f
    have hY := ghost_component_coeff_bound_number_field_approximation_and_witt_vectors (s := s) hn h_one_le_rho 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((ghost_component_def p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < witt_p_weight p a →
          ((ghost_component_def p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨mem_closed_sublevel_iff.2 fun b hb => ((mem_closed_sublevel_iff.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', h_witt_eval, h_lift_2⟩ := exists_coefficient_bound_evaluation clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at h_witt_eval, ?_⟩
    intro S _ _ T Θ v u existence_special_eigenvector
    obtain ⟨tiling_type, v', h_witt_cond, hv'⟩ := h_witt_vector_prop_2 S T Θ v existence_special_eigenvector
    have group_convolution_form := h_mem_span (truncated_mv_polynomial_ring p S s n t) _ tiling_type v'
      (fun j => Units.map (witt_vector_algebra_map_kappa_filtration_witt p S s n t :
          WittVector p S →* WittVector p (truncated_mv_polynomial_ring p S s n t)) (u j)) h_witt_cond
    rw [ev_commute_with_truncation v hv', ghost_component_multiplicative_identity hn 𝒞 𝓜.inv b E v u hv' f R, map_truncate_eq_quotient,
      map_truncate_eq_quotient, ← quotient_mk_C_eq_algebra_map_witt_vector_truncation_2, ← map_mul] at group_convolution_form
    have hcoeff := coeff_agreement_under_quotient group_convolution_form left_kernel_of_one_minus_eps
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        ghost_map_eq_ev_composition] at hcoeff
    have hh := (germ_weighted_count (WittVector p S) _ T Θ v (ring_hom_preserves_ideal_condition _ hc) existence_special_eigenvector.1 existence_special_eigenvector.2.1 existence_special_eigenvector.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have house_pow_le_pow_house : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (aeval_tower_alg_hom p Φ n _) = _
    rw [hcoeff, witt_vector_coefficient_evaluation, h_lift_2 S v u, C_degree_additivity, WittVector.mul_coeff_zero, house_pow_le_pow_house]
    linear_combination (-((𝒞.eval_powered_monomial_monomial_evaluation_computations b E v u f).coeff 0 ^ p ^ (n - 1) *
      aeval_tower_from_v_y n v (𝒞.extended_monomial_eval 𝓜.inv v u f)
          ((ghost_component_def p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro ceiling_of_N P P' H_product_rule S _ _ T Θ v existence_special_eigenvector
    obtain ⟨tiling_type, v', h_witt_cond, hv'⟩ := h_witt_vector_prop_2 S T Θ v existence_special_eigenvector
    have h := H_product_rule _ _ tiling_type v' h_witt_cond
    rw [ev_commute_with_truncation v hv', ev_commute_with_truncation v hv', ← map_mul, witt_vector_eval_as_aeval, map_truncate_eq_quotient] at h
    have hcoeff := coeff_agreement_under_quotient h left_kernel_of_one_minus_eps
    rw [ev_coeff_eq_deriv, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, ghost_map_eq_ev_composition, ghost_map_eq_ev_composition]
    rfl

end bounded_height_framework.V.four_distinct_indices
