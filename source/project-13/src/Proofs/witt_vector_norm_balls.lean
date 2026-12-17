import Proofs.witt_vector_filtration_4
import Proofs.filtered_valuation_ring
import Proofs.iterated_map_product_bound
import Proofs.witt_poly_reindex_coeff

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V

section h_section_15
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {κ S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
variable (p K) in
private def filtered_submodule_witt_vector_valuation_filtration_3 (n : ℕ) (r : κ → WittVector p S) (w : ℝ) : Submodule K S :=
  (weight_eq_submodule p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

omit [CharP K p] in
private theorem filtered_submodule_product_bound_witt_vector_valuation_filtration_3 (n : ℕ) (r : κ → WittVector p S) (w w' : ℝ) :
    filtered_submodule_witt_vector_valuation_filtration_3 p K n r w * filtered_submodule_witt_vector_valuation_filtration_3 p K n r w' ≤ filtered_submodule_witt_vector_valuation_filtration_3 p K n r (w + w') := by
  rw [Submodule.mul_le]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  exact ⟨P * Q, mul_mem_valuation_set_graded_ideal_witt_constructions_4 hP hQ, by simp⟩

private theorem one_in_product_norm_ball (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S) :
    (1 : S) ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r 0 * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n (fun _ : Unit => u) 0 := by
  rw [← mul_one (1 : S)]
  refine Submodule.mul_mem_mul ⟨1, ?_, by simp⟩ (hL p K n Unit S fun _ => u).2.1
  rw [← MvPolynomial.C_1]
  exact bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.constant_in_valuation_module 1 1

private theorem product_of_norm_ball_elements (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w w' : ℝ} {s t : S} (hs : s ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r w * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n (fun _ : Unit => u) w)
    (ht : t ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r w' * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n (fun _ : Unit => u) w') :
    s * t ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r (w + w') * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n (fun _ : Unit => u) (w + w') := by
  have h := Submodule.mul_mem_mul hs ht
  rw [mul_mul_mul_comm] at h
  refine mul_le_mul' (filtered_submodule_product_bound_witt_vector_valuation_filtration_3 n r w w') ?_ h
  rw [Submodule.mul_le]
  intro y hy z hz
  exact (hL p K n Unit S fun _ => u).2.2.1 w w' y z hy hz

private theorem power_of_norm_ball_element (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w : ℝ} {s : S} (hs : s ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r w * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n (fun _ : Unit => u) w)
    (e : ℕ) :
    s ^ e ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r (e * w) * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n (fun _ : Unit => u) (e * w) := by
  induction e with
  | zero => simpa using one_in_product_norm_ball hL n r u
  | succ e ih =>
    rw [pow_succ]
    have h := product_of_norm_ball_elements hL n r u ih hs
    rwa [show (e : ℝ) * w + w = ((e + 1 : ℕ) : ℝ) * w by push_cast; ring] at h

omit [CharP K p] in
private theorem coeff_product_via_eval2hom (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {m j : ℕ}
    (hj : j ≤ m) :
    (r i * u).coeff j = MvPolynomial.eval₂Hom (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((teichm_ller_lift p (fun _ : κ => m + 1) (height_bound_implications.shift_invariance_bounds.witt_mv_polynomial K (m + 1) Unit) i *
        WittVector.map MvPolynomial.C (teichm_ller_lift p (fun _ : Unit => m + 1) K ())).coeff j) := by
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (teichm_ller_lift p (fun _ : κ => m + 1) (height_bound_implications.shift_invariance_bounds.witt_mv_polynomial K (m + 1) Unit) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    simp only [teichm_ller_lift, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.eval₂Hom_X' (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
          (⟨(i, k), hk'⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1)).symm
  have hU : ∀ k ≤ m, u.coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (WittVector.map MvPolynomial.C (teichm_ller_lift p (fun _ : Unit => m + 1) K ()))).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.eval₂Hom_C]
    simp only [teichm_ller_lift, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.aeval_X (R := K) (fun v : tree_node_tree_pullback_submodule (fun _ : Unit => m + 1) => u.coeff v.1.2)
      (⟨((), k), hk'⟩ : tree_node_tree_pullback_submodule fun _ : Unit => m + 1)).symm
  rw [← WittVector.map_coeff, map_mul]
  refine valuation_weight_filtration.witt_truncate_eq_iff.1 ?_ j hj
  rw [map_mul, map_mul, valuation_weight_filtration.witt_truncate_eq_iff.2 hY, valuation_weight_filtration.witt_truncate_eq_iff.2 hU]

omit [CharP K p] in
private theorem norm_ball_product_coeff {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {j : ℕ}
    (hj : j < n) :
    (r i * u).coeff j ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) *
      auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n (fun _ : Unit => u) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have morphism_evaluation_at_points : ∀ k < m + 1, (teichm_ller_lift p (fun _ : Unit => m + 1) K ()).coeff k ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (1 * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1))) := by
    intro k hk
    simp only [teichm_ller_lift, WittVector.coeff_mk, hk, ↓reduceDIte]
    refine mem_closed_sublevel_iff.2 fun a ha => le_of_eq ?_
    rw [mem_valuation_set_iff_val_eq.1 (bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.variable_in_valuation_module (p := p) (K := K) _) a ha]
    simp only [monomial_weight]
    ring
  have h1 := (bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.valuation_of_witt_polynomial_element (p := p) (K := K) (dep := fun _ : Unit => m + 1)
      (κ := κ) (m + 1) m 1
    (1 * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.valuation_of_mapped_witt_vector m (tree_node_tree_pullback_submodule fun _ : κ => m + 1) 1 1 _ morphism_evaluation_at_points) j hj'
  have h2 := (bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.valuation_of_witt_element_nontrivial (p := p) (K := height_bound_implications.shift_invariance_bounds.witt_mv_polynomial K (m + 1) Unit)
      (m + 1) m i).mul
    (bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.filtration_bound_witt_map (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1))
      (teichm_ller_lift p (fun _ : Unit => m + 1) K ())) j hj'
  have e1 : 1 * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.filtered_ring_witt_mem_iff_witt_vector_filtration_and_weighted_graded, e2] at h2
  have h_coeff_eq_4 := bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.coeffwise_valuation_membership_iff.1 h1
  rw [e1] at h_coeff_eq_4
  rw [coeff_product_via_eval2hom (K := K) r u i hj', MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine Submodule.mul_mem_mul_rev ⟨MvPolynomial.monomial a 1, mem_valuation_set_iff_val_eq.2 fun b hb => ?_, ?_⟩
      ⟨_, h_coeff_eq_4 a, rfl⟩
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_valuation_set_iff_val_eq.1 h2 a ha
  · change MvPolynomial.aeval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (MvPolynomial.monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem eval_monomial_in_filter (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {n : ℕ} (r : κ → WittVector p S)
    (u : WittVector p S)
    (a : grid_index_type fun _ : κ => n) :
    ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial a 1) ∈
      filtered_submodule_witt_vector_valuation_filtration_3 p K n r (degree_2 p 1 a) * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n (fun _ : Unit => u) (degree_2 p 1 a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simpa [degree_2] using one_in_product_norm_ball hL n r u
  | single_add v e f _ _ ih =>
    rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have boolean_component_weight : ev K (fun _ : κ => n) (fun i => r i * u)
        (MvPolynomial.monomial (Finsupp.single v e) 1) =
        (r v.1.1 * u).coeff v.1.2 ^ e := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
      change MvPolynomial.aeval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => (r v.1.1 * u).coeff v.1.2)
          (MvPolynomial.X v) ^ e = _
      rw [MvPolynomial.aeval_X]
    have h := product_of_norm_ball_elements hL n r u (power_of_norm_ball_element hL n r u (norm_ball_product_coeff r u v.1.1 v.2) e) ih
    rw [boolean_component_weight]
    have hd : degree_2 p 1 (Finsupp.single v e + f) =
        e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) + degree_2 p 1 f := by
      simp [degree_2, Finsupp.weight_single, monomial_weight]
    rwa [hd]

end h_section_15

theorem weight_bound_product (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η κ S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (r : κ → WittVector p S)
    (u : WittVector p S)
    {c : ℕ} (hu : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K n x c u) (k : ℕ) :
    eigenform_submodule_witt_vector_valuation_filtration_3 p K n k (fun i => r i * u) ≤
        eigenform_submodule_witt_vector_valuation_filtration_3 p K n k r * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n x ((c * k : ℕ) : ℝ) := by
  classical
  have hB : ∀ d : ℝ, d ≤ k →
      auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n (fun _ : Unit => u) d ≤ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n x ((c * k : ℕ) : ℝ) := by
    intro d hd
    refine ((hL p K n Unit S fun _ => u).1 hd).trans ?_
    have h := (hL p K n η S x).2.2.2.2.2.2.2 Unit (fun _ => u) c k fun _ => hu
    simpa [Nat.cast_mul] using h
  have hA : ∀ d : ℝ, 1 ≤ d → d ≤ k → filtered_submodule_witt_vector_valuation_filtration_3 p K n r d ≤ eigenform_submodule_witt_vector_valuation_filtration_3 p K n k r := by
    intro d h1 h2
    refine Submodule.map_mono fun P hP => ⟨mem_closed_superlevel_iff.2 fun a ha => ?_, mem_closed_sublevel_iff.2 fun a ha => ?_⟩
    · rw [mem_valuation_set_iff_val_eq.1 hP a ha]; exact h1
    · rw [mem_valuation_set_iff_val_eq.1 hP a ha]; exact h2
  rintro _ ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  have imaginary_part_inequality := mem_closed_superlevel_iff.1 hP.1 a ha
  have main_implication_one_holds_number_theoretic_transfer := mem_closed_sublevel_iff.1 hP.2 a ha
  exact Submodule.smul_mem _ _ (mul_le_mul' (hA _ imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer) (hB _ main_implication_one_holds_number_theoretic_transfer) (eval_monomial_in_filter hL r u a))

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V bounded_height_framework.height_bound_implications.shift_invariance_bounds
open bounded_height_framework.V.number_field_p_adic_transfer (specialize unit_criterion_prop independent_pair_structure non_indep_bounded_is_small)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open Fintype (card)
open bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_ghost_component_ball_bounds (witt_vector_coefficient_power eval_ghost_component ghost_component_in_weighted_ball ghost_component_in_filter
  poly_weight_monotone ball_weight_bound)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def witt_vector_zero_coeff_pow (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S :=
  w.coeff 0 ^ p ^ (n - 1)

private def encode_pair_option (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))

omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
private theorem encode_pair_injective (j : μ) (f : φ) (b : Bool) :
    Function.Injective (encode_pair_option (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [encode_pair_option]

private def matrix_step_sub (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Option ζ)) :
    witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ) :=
  ∑ f, witt_vector_coefficient_power p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (.inl (.inr (j, .inl (f, c)))) * pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
      (encode_pair_option j f b) (R' f)

theorem existence_of_P_Q_decomposition (option_ext_witt_vector : graded_valuation_witt_vectors.ramification_existence_statement) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ζ) (hR : ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧
        τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ),
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [CharP S p] (x : tree_lift_data p ((Option ι ⊕ μ ×
          (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
            x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P = witt_vector_zero_coeff_pow p n (x (.inl (.inr (j, .inr 1)))) * ∑ f,
            witt_vector_zero_coeff_pow p n (x (.inl (.inr (j, .inl (f, 2))))) *
            witt_vector_zero_coeff_pow p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Z f) (R f) ∧
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x Q = ∑ f, witt_vector_zero_coeff_pow p n (x (.inl (.inr (j, .inl (f, 3))))) *
            witt_vector_zero_coeff_pow p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Z f) (R f) +
          witt_vector_zero_coeff_pow p n (x (.inr (j, none))) * ∑ f, witt_vector_zero_coeff_pow p n (x (.inl (.inr (j, .inl (f, 2))))) *
            witt_vector_zero_coeff_pow p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Z f) (R f) := by
  have hpf : pullback_compatibility p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n := bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.main_theorem_statement_3 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
  choose R' hR' using fun f => option_ext_witt_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_weight_bound_6 : ∀ f b, pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (encode_pair_option (ι := ι) j f b) (R' f) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1
      ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (encode_pair_injective j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hR' f).1)
  have h_sum_bound_14 : ∀ c b, matrix_step_sub (ι := ι) p n j c b R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) :=
      fun c b =>
    Submodule.sum_mem _ fun f _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_filter hn _) (h_weight_bound_6 f b)
  have h_pull : ∀ f, pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (encode_pair_option (ι := ι) j f true) (R' f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (encode_pair_injective j f true)).1 τ _ _ (ball_weight_bound (fun o => by
      cases o with
      | none => simpa [encode_pair_option] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have complex_sign_to_zmod2 : ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [CharP S p]
      (x : tree_lift_data p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (encode_pair_option j f b) (R' f)) =
        witt_vector_zero_coeff_pow p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (encode_pair_injective j f b)).2.2.1 S x]
    have he : x ∘ encode_pair_option j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [encode_pair_option]
      | some i => simp only [Function.comp_apply, encode_pair_option, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have h_forall_alg : ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [CharP S p]
      (x : tree_lift_data p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (matrix_step_sub p n j c b R') = ∑ f,
          witt_vector_zero_coeff_pow p n (x (.inl (.inr (j, .inl (f, c))))) *
        witt_vector_zero_coeff_pow p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [matrix_step_sub, map_sum, map_mul, eval_ghost_component hn, complex_sign_to_zmod2 S x Z hx, mul_assoc]
    rfl
  refine ⟨witt_vector_coefficient_power p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (.inl (.inr (j, .inr 1))) * matrix_step_sub p n j 2 true R',
    matrix_step_sub p n j 3 false R' + witt_vector_coefficient_power p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (.inr (j, none)) * matrix_step_sub p n j 2 true R', ?_,
        ?_, ?_, ?_⟩
  · refine poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_weighted_ball hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_valuation_set_graded_ideal_witt_constructions_2 (poly_weight_monotone (ghost_component_in_weighted_ball hn τ _) (hτ.2 f).2.1) (h_pull f))) (le_of_eq ?_)
    ring
  · exact poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_filter hn _) (h_sum_bound_14 2 true)) (by push_cast; linarith)
  · exact add_mem (poly_weight_monotone (h_sum_bound_14 3 false) (by push_cast; linarith))
      (poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_filter hn _) (h_sum_bound_14 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := h_forall_alg S x Z hx 2 true
    have h0 := h_forall_alg S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, eval_ghost_component hn, h1]
      rfl
    · rw [map_add, map_mul, eval_ghost_component hn, h1, h0]
      rfl

end bounded_height_framework.witt_vector_valuation_filtration

end
